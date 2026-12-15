/- Reading edition
Constructs two logarithmic forms on the projective line marked at zero, one and infinity,
and bounds the specialized truncated count by the logarithmic radical.
-/

module
public import P.Vojta.L.LogFormChartsAndHeightApplications
public import P.Vojta.U.UniformHeightsOfRationalPolynomialRoots
public import P.Vojta.R.RationalFunctionDerivationBasis

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.importedCharts.ThreePointLine
open StatementData NumberField Height IsDedekindDomain Module
open scoped Polynomial

theorem aeval_three_point_cubic {L : Type} [CommRing L] (y : Fin 2 → L) :
    MvPolynomial.aeval y (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
      MvPolynomial (Fin 2) ℤ) = y 0 * y 1 * (y 1 - y 0) := by
  simp

theorem adjoin_one_rat_func_x_eq_top :
    IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) = ⊤ := by
  have hX : RatFunc.X ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) :=
    IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hp : ∀ p : ℚ[X],
      algebraMap ℚ[X] (RatFunc ℚ) p ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, algebra_map_C_eq_algebra_map]
      exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hX n)
  rw [eq_top_iff]
  intro f _
  rw [← RatFunc.num_div_denom f]
  exact div_mem (hp _) (hp _)

def threePointPair : Pair where
  K := RatFunc ℚ
  charZero := charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  auxProof := adjoin_one_rat_func_x_eq_top
  n := 1
  shiftDerivation := derivationBasis
  r := 1
  g _ := MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)
  deg _ := 3
  homogeneous _ := ((MvPolynomial.isHomogeneous_X ℤ 0).mul (MvPolynomial.isHomogeneous_X ℤ 1)).mul
    ((MvPolynomial.isHomogeneous_X ℤ 1).sub (MvPolynomial.isHomogeneous_X ℤ 0))
  proper := ⟨0, by
    rw [aeval_three_point_cubic]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact mul_ne_zero RatFunc.X_ne_zero X_sub_one_ne_zero⟩

def compat_step : threePointPair.K := RatFunc.X

theorem coordinate_ne_zero : compat_step ≠ 0 := RatFunc.X_ne_zero

theorem coordinate_sub_one_ne_zero : compat_step - 1 ≠ 0 := X_sub_one_ne_zero

theorem basis_zero_eq_deriv : threePointPair.shiftDerivation ⟨0, Nat.one_pos⟩ = ratFuncDerivation := derivation_basis_apply _

theorem basis_zero_coordinate : threePointPair.shiftDerivation ⟨0, Nat.one_pos⟩ compat_step = (1 : threePointPair.K) := by
  rw [basis_zero_eq_deriv]
  exact deriv_with_respect_to_X

theorem basis_zero_coordinate_sub_one :
    threePointPair.shiftDerivation ⟨0, Nat.one_pos⟩ (compat_step - 1) = (1 : threePointPair.K) := by
  rw [map_sub, basis_zero_coordinate, Derivation.map_one_eq_zero, sub_zero]

def logForms : Fin 2 → threePointPair.K := ![(compat_step - 1)⁻¹, (compat_step * (compat_step - 1))⁻¹]

theorem regular_at_of_mem_chart2 (P : Pair) {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.chart2 b)} {y : P.K}
    (hy : y ∈ P.chart2 b) : P.RegularAt2 b q y :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hy⟩

theorem aeval_normalized_three_point_equation (b : Fin (threePointPair.M + 1)) (j : Fin threePointPair.r) :
    MvPolynomial.aeval (fun i => threePointPair.x i / threePointPair.x b) (threePointPair.g j) =
      1 / threePointPair.x b * (compat_step / threePointPair.x b) *
        (compat_step / threePointPair.x b - 1 / threePointPair.x b) :=
  aeval_three_point_cubic _

theorem one_div_coord_mem_chart (b : Fin (threePointPair.M + 1)) :
    1 / threePointPair.x b ∈ threePointPair.chart2 b :=
  Algebra.subset_adjoin ⟨0, rfl⟩

theorem coordinate_div_coord_mem_chart (b : Fin (threePointPair.M + 1)) :
    compat_step / threePointPair.x b ∈ threePointPair.chart2 b :=
  Algebra.subset_adjoin ⟨1, rfl⟩

theorem coordinate_unit_off (b : Fin (threePointPair.M + 1)) (q : PrimeSpectrum (threePointPair.chart2 b)) :
    threePointPair.UnitOff2 b q compat_step := by
  have hb : threePointPair.x b ≠ 0 := threePointPair.x_ne b
  have hX : compat_step ≠ 0 := coordinate_ne_zero
  have h0 := one_div_coord_mem_chart b
  have h1 := coordinate_div_coord_mem_chart b
  refine ⟨hX, fun j => ⟨1, regular_at_of_mem_chart2 _ ?_, regular_at_of_mem_chart2 _ ?_⟩⟩ <;> rw [pow_one, aeval_normalized_three_point_equation]
  · convert mul_mem (mul_mem h1 h1) (sub_mem h1 h0) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) (sub_mem h1 h0) using 1
    field_simp

theorem coordinate_sub_one_unit_off (b : Fin (threePointPair.M + 1)) (q : PrimeSpectrum (threePointPair.chart2 b)) :
    threePointPair.UnitOff2 b q (compat_step - 1) := by
  have hb : threePointPair.x b ≠ 0 := threePointPair.x_ne b
  have hX : compat_step ≠ 0 := coordinate_ne_zero
  have hX1 : compat_step - 1 ≠ 0 := coordinate_sub_one_ne_zero
  have h0 := one_div_coord_mem_chart b
  have h1 := coordinate_div_coord_mem_chart b
  refine ⟨hX1, fun j => ⟨1, regular_at_of_mem_chart2 _ ?_, regular_at_of_mem_chart2 _ ?_⟩⟩ <;> rw [pow_one, aeval_normalized_three_point_equation]
  · convert mul_mem h1 (mul_mem (sub_mem h1 h0) (sub_mem h1 h0)) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) h1 using 1
    field_simp

theorem log_jacobian_eq_shift_div_self (v : Fin threePointPair.n → threePointPair.K) :
    threePointPair.logJacobian2 v =
      threePointPair.shiftDerivation ⟨0, Nat.one_pos⟩ (v ⟨0, Nat.one_pos⟩) / v ⟨0, Nat.one_pos⟩ :=
  Matrix.det_fin_one _

theorem is_log_form_log_forms (i : Fin 2) : threePointPair.IsLogForm2 1 0 (logForms i) := by
  intro b q
  refine ⟨2, ![1, if i = 0 then 0 else -1], fun a _ _ => ![compat_step - 1, compat_step] a, ?_, ?_, ?_⟩
  · intro a
    apply regular_at_of_mem_chart2
    fin_cases a <;> fin_cases i <;> simp
  · intro a e k
    fin_cases a
    exacts [coordinate_sub_one_unit_off b q, coordinate_unit_off b q]
  · have hX : compat_step ≠ 0 := coordinate_ne_zero
    have hX1 : compat_step - 1 ≠ 0 := coordinate_sub_one_ne_zero
    rw [pow_zero, div_one, Fin.sum_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, log_jacobian_eq_shift_div_self,
      log_jacobian_eq_shift_div_self]
    fin_cases i <;> simp [logForms, basis_zero_coordinate, basis_zero_coordinate_sub_one]
    field_simp
    ring

def regularAtSubalgebra {F : Type} [Field F] [Algebra ℚ F] (x : F) : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0}
  mul_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a * b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_mul_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  add_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a + b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_add_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  algebraMap_mem' r := by
    show Polynomial.eval₂ (algebraMap ℚ F) x (RatFunc.denom _) ≠ 0
    rw [← algebra_map_C_eq_algebra_map, RatFunc.denom_algebraMap, Polynomial.eval₂_one]
    exact one_ne_zero

def regularEvalHom {F : Type} [Field F] [Algebra ℚ F] (x : F) : regularAtSubalgebra x →ₐ[ℚ] F where
  toFun f := RatFunc.eval (algebraMap ℚ F) x f
  map_one' := by
    show RatFunc.eval (algebraMap ℚ F) x 1 = 1
    simp
  map_mul' f g := RatFunc.eval_mul _ _ f.2 g.2
  map_zero' := by
    show RatFunc.eval (algebraMap ℚ F) x 0 = 0
    simp
  map_add' f g := RatFunc.eval_add _ _ f.2 g.2
  commutes' r := by
    show RatFunc.eval (algebraMap ℚ F) x (algebraMap ℚ (RatFunc ℚ) r) = algebraMap ℚ F r
    rw [← algebra_map_C_eq_algebra_map, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.eval₂_C]

theorem exists_polynomial_for_specialization (U : threePointPair.SpecializationModel logForms) :
    ∃ h : ℚ[X], h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F), Polynomial.aeval x h ≠ 0 →
      ∃ φ : U.A →ₐ[ℚ] F, φ ⟨RatFunc.X, U.mapped_mem_singleton_field 1⟩ = x := by
  classical
  obtain ⟨s, hs⟩ := U.fg
  change Finset (RatFunc ℚ) at s
  refine ⟨∏ f ∈ s, f.denom, Finset.prod_ne_zero_iff.mpr fun f _ => RatFunc.denom_ne_zero f, ?_⟩
  intro F _ _ x hx
  have hle : U.A ≤ regularAtSubalgebra x := by
    rw [← hs]
    refine Algebra.adjoin_le fun f hf => ?_
    show Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_finsetProd] at hx
    exact Finset.prod_ne_zero_iff.mp hx f hf
  refine ⟨(regularEvalHom x).comp (Subalgebra.inclusion hle), ?_⟩
  show RatFunc.eval (algebraMap ℚ F) x RatFunc.X = x
  exact RatFunc.eval_X _ _

variable {F : Type} [Field F] [NumberField F]

theorem one_lt_valuation_inv_of_lt_one2 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

theorem finite_valuation_ne_one {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v hWitness
  simp only [Set.mem_ofPred_eq] at hWitness
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne hWitness with h | h
  · exact Or.inr (one_lt_valuation_inv_of_lt_one2 hx h)
  · exact Or.inl h

theorem finsum_le_of_predicate_imp {α : Type} {p q : α → Prop} {g : α → ℝ} (hq : {a | q a}.Finite)
    (hpq : ∀ a, p a → q a) (hg : ∀ a, 0 ≤ g a) : (∑ᶠ (a) (_ : p a), g a) ≤ ∑ᶠ (a) (_ : q a), g a := by
  have hp : {a | p a}.Finite := hq.subset hpq
  change (∑ᶠ a ∈ {a | p a}, g a) ≤ ∑ᶠ a ∈ {a | q a}, g a
  rw [finsum_mem_eq_finite_toFinset_sum _ hp, finsum_mem_eq_finite_toFinset_sum _ hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => by simpa using hpq a (by simpa using ha)) (fun a _ _ => hg a)

theorem trunc_count_le_logarithmic_radical {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (y : Fin (threePointPair.M + 1) → F)
    (hy0 : y 0 = 1) (hy1 : y 1 = x) : threePointPair.truncCount2 y ≤ logarithmicRadical2 x := by
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    ((finite_valuation_ne_one hx0).union (finite_valuation_ne_one (sub_ne_zero.mpr hx1))).subset
      (fun v hWitness => hWitness)
  have hg : MvPolynomial.aeval y (threePointPair.g ⟨0, Nat.one_pos⟩) = y 0 * y 1 * (y 1 - y 0) :=
    aeval_three_point_cubic _
  unfold Pair.truncCount2 logarithmicRadical2
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast Module.finrank_pos)]
  refine finsum_le_of_predicate_imp hS ?_ (fun v => Real.log_natCast_nonneg _)
  intro v hWitness
  by_contra hNonzero
  simp only [ne_eq, not_or, not_not] at hNonzero
  have hyb : ∀ b : Fin (threePointPair.M + 1), v.valuation F (y b) = 1 := by
    intro b
    have hM : threePointPair.M = 1 := rfl
    rcases b with ⟨_ | _ | k, hk⟩
    · have e : y ⟨0, hk⟩ = 1 := hy0
      rw [e, map_one]
    · have e : y ⟨1, hk⟩ = x := hy1
      rw [e, hNonzero.1]
    · omega
  obtain ⟨b, hb⟩ := hWitness ⟨0, Nat.one_pos⟩
  rw [hg, hy0, hy1, hyb b] at hb
  simp [hNonzero.1, hNonzero.2] at hb

end ArithmeticCore.V.importedCharts.ThreePointLine

namespace ArithmeticCore.V.importedCharts
open StatementData NumberField Height Module ThreePointLine

theorem exists_radical_height_reduction : RadicalInequalityPair := by
  refine ⟨threePointPair, logForms, is_log_form_log_forms, fun U => ?_⟩
  obtain ⟨h, hh, hφ⟩ := exists_polynomial_for_specialization U
  obtain ⟨B, hB⟩ := exists_height_bound_of_polynomial_root hh
  refine ⟨B, ?_⟩
  intro d ε err hU F _ _ hd x hx0 hx1
  by_cases hxh : Polynomial.aeval x h = 0
  · exact Or.inl (hB F x hxh)
  right
  obtain ⟨φ, hPhiSpec⟩ := hφ F x hxh
  have hXSubNe : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hX : compat_step ≠ 0 := coordinate_ne_zero
  have hX1 : compat_step - 1 ≠ 0 := coordinate_sub_one_ne_zero
  have hPhiOne : φ ⟨threePointPair.x 0, U.mapped_mem_singleton_field 0⟩ = 1 := by
    have e : (⟨threePointPair.x 0, U.mapped_mem_singleton_field 0⟩ : U.A) = 1 := Subtype.ext rfl
    rw [e, map_one]
  have hφ1 : φ ⟨threePointPair.x 1, U.mapped_mem_singleton_field 1⟩ = x := hPhiSpec
  have hPhiInv : φ ⟨logForms 0, U.adjoinMem 0⟩ = (x - 1)⁻¹ := by
    have e : (⟨logForms 0, U.adjoinMem 0⟩ : U.A) * (⟨threePointPair.x 1, U.mapped_mem_singleton_field 1⟩ - 1) = 1 :=
      Subtype.ext (show (compat_step - 1)⁻¹ * (compat_step - 1) = (1 : threePointPair.K) from inv_mul_cancel₀ hX1)
    have e' := congrArg φ e
    rw [map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have hf1 : φ ⟨logForms 1, U.adjoinMem 1⟩ = (x * (x - 1))⁻¹ := by
    have e : (⟨logForms 1, U.adjoinMem 1⟩ : U.A) *
        (⟨threePointPair.x 1, U.mapped_mem_singleton_field 1⟩ * (⟨threePointPair.x 1, U.mapped_mem_singleton_field 1⟩ - 1)) = 1 :=
      Subtype.ext (show (compat_step * (compat_step - 1))⁻¹ * (compat_step * (compat_step - 1)) = (1 : threePointPair.K) from
        inv_mul_cancel₀ (mul_ne_zero hX hX1))
    have e' := congrArg φ e
    rw [map_mul, map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have hPhiPair : (fun i => φ ⟨threePointPair.x i, U.mapped_mem_singleton_field i⟩) = (![1, x] : Fin 2 → F) := by
    funext i
    change Fin 2 at i
    fin_cases i
    exacts [hPhiOne, hφ1]
  have hPhiVec : (fun i => φ ⟨logForms i, U.adjoinMem i⟩) = (x * (x - 1))⁻¹ • ![x, 1] := by
    funext i
    fin_cases i
    · show φ ⟨logForms 0, U.adjoinMem 0⟩ = (x * (x - 1))⁻¹ * x
      rw [hPhiInv]
      field_simp
    · show φ ⟨logForms 1, U.adjoinMem 1⟩ = (x * (x - 1))⁻¹ * 1
      rw [hf1, mul_one]
  have hSmulVec : ![1, x] = x • ![x⁻¹, 1] := by
    funext i
    fin_cases i
    · show (1 : F) = x * x⁻¹
      rw [mul_inv_cancel₀ hx0]
    · show x = x * 1
      rw [mul_one]
  have hLogHeightEq : logHeight ((x * (x - 1))⁻¹ • ![x, 1]) = logHeight₁ x := by
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (mul_ne_zero hx0 hXSubNe)), logHeight₁_eq_logHeight]
  have hL2 : logHeight ![1, x] = logHeight₁ x := by
    rw [hSmulVec, logHeight_smul_eq_logHeight _ hx0, ← logHeight₁_eq_logHeight, logHeight₁_inv]
  have hLogHeightPhi : logHeight (fun i => φ ⟨threePointPair.x i, U.mapped_mem_singleton_field i⟩) = logHeight₁ x := by
    rw [hPhiPair]
    exact hL2
  have key := hU F hd φ
  rw [hPhiVec, hLogHeightEq, hLogHeightPhi] at key
  have hT := trunc_count_le_logarithmic_radical hx0 hx1 (fun i => φ ⟨threePointPair.x i, U.mapped_mem_singleton_field i⟩) hPhiOne hφ1
  have hHtEq : ht x = logHeight₁ x / d := by rw [ht, hd]
  rw [hHtEq]
  push_cast at key
  have e : (1 - ε) * (logHeight₁ x / d) = logHeight₁ x / d - ε * (logHeight₁ x / d) := by ring
  rw [e]
  linarith

end ArithmeticCore.V.importedCharts
