/- Reading edition
Embeds reduction variables into Witt coordinates, homogenizes polynomials in the generator
variables, and proves evaluation identities and weighted degree bounds for the resulting
polynomials.
-/

module
public import P.Arithmetic.V.ValuationModelReductionStatements
public import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core

section eval
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem map_specialized_eval2 (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evalParameters c x F) = evalParameters c (fun v => φ (x v)) F := by
  simp only [evalParameters, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem map_eval_constraint_expr (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalConstraintExpr c x Θ a) = evalConstraintExpr c (fun v => φ (x v)) (φ Θ) a := by
  simp only [evalConstraintExpr]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun F => map_specialized_eval2 φ c x F

variable {s : ℕ} {ν : Type}

theorem eval_rename_inl2 (c : γ → ℤ) (x : Fin s ⊕ ν → S) (F : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalParameters c x (rename (Sum.map id Sum.inl) F) = evalParameters c (fun i => x (.inl i)) F := by
  simp only [evalParameters, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem eval_constraint_map_rename (c : γ → ℤ) (x : Fin s ⊕ ν → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalConstraintExpr c x Θ (a.map (rename (Sum.map id Sum.inl) : MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ]
      MvPolynomial (γ ⊕ (Fin s ⊕ ν)) ℤ).toRingHom) = evalConstraintExpr c (fun i => x (.inl i)) Θ a := by
  simp only [evalConstraintExpr, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => eval_rename_inl2 c x F

end eval

section level
variable {p : ℕ} [Fact p.Prime] {γ ι S : Type} [CommRing S]

theorem coeff_zero_eval3 (c : γ → ℤ) (x : ι → WittVector p S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (evalParameters c x F).coeff 0 = evalParameters c (fun v => (x v).coeff 0) F :=
  map_specialized_eval2 WittVector.constantCoeff c x F

theorem coeff_zero_eval_constraint (c : γ → ℤ) (x : ι → WittVector p S) (Θ : WittVector p S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : (evalConstraintExpr c x Θ a).coeff 0 = evalConstraintExpr c (fun v =>
        (x v).coeff 0) (Θ.coeff 0) a :=
  map_eval_constraint_expr WittVector.constantCoeff c x Θ a

theorem coeff_out_truncate_of_lt {n j : ℕ} (y : WittVector p S) (hj : j < n) :
    (WittVector.truncate n y).out.coeff j = y.coeff j := by
  have h := TruncatedWittVector.coeff_out (WittVector.truncate n y) ⟨j, hj⟩
  rw [WittVector.coeff_truncate] at h
  exact h

end level

section Estimates7
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem truncate_eq_of_witt_congruence {n : ℕ} {a b : WittVector p S} (h : WittCoeffAgreement n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

theorem truncated_mul_coeff_zero {m : ℕ} (x y : TruncatedWittVector p (m + 1) S) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
  simp only [← map_mul, WittVector.coeff_truncate, Fin.val_zero]
  exact WittVector.mul_coeff_zero a b

theorem truncate_coeff_zero2 {m : ℕ} (a : WittVector p S) : (WittVector.truncate (m + 1) a).coeff 0 = a.coeff 0 := by
  simp only [WittVector.coeff_truncate, Fin.val_zero]

theorem is_unit_truncate_of_is_unit_coeff_zero {K : Type} [Field K] [CharP K p] [Algebra K S] (m : ℕ) {a : WittVector p S}
    (ha : IsUnit (a.coeff 0)) : IsUnit (WittVector.truncate (m + 1) a) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact IsUnit.of_mul_eq_one 1 (TruncatedWittVector.ext fun _ => Subsingleton.elim _ _)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : (WittVector.teichmuller p b * a).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hb]
  have h2 : IsUnit (WittVector.truncate (m + 1) (WittVector.teichmuller p b * a)) := by
    refine IsUnit.of_pow_eq_one (n := p ^ m) ?_ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [← map_pow]
    exact WittAuxiliary.truncate_pow_p_pow_eq_one h1
  have h3 : WittVector.teichmuller p (a.coeff 0) * WittVector.teichmuller p b = 1 := by
    rw [← map_mul, hb, map_one]
  have h4 : a = WittVector.teichmuller p (a.coeff 0) * (WittVector.teichmuller p b * a) := by
    rw [← mul_assoc, h3, one_mul]
  rw [h4, map_mul]
  exact ((IsUnit.of_mul_eq_one _ h3).map (WittVector.truncate (m + 1))).mul h2

omit [Fact p.Prime] in
theorem witt_eval_eq_of_agree_up_to {K : Type} [CommRing K] [Algebra K S] {ι : Type} {n : ℕ} {z z' : CoordinateFamily p ι S}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : CoordPolynomial K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  simp only [ev]
  exact congrArg (fun f => aeval f Q) (funext fun v => h _ _ v.2)

end Estimates7

section of_le_const_level
variable {Φ : Type} {s m : ℕ}

def reductionCoord : Φ ⊕ WittReductionVar s m → CoordIndex fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  Sum.elim (fun a => ⟨(.inl (.inl a), 0), Nat.succ_pos m⟩)
    (Sum.elim (fun v => ⟨(.inr v.1, (v.2 : ℕ)), v.2.isLt⟩) fun i => ⟨(.inl (.inr (.inr i)), 0), Nat.succ_pos m⟩)

def homogenizingCoord3 : CoordIndex fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ⟨(.inl (.inr (.inl ())), 0), Nat.succ_pos m⟩

theorem reduction_coord_generator (a : Φ) : (reductionCoord (s := s) (m := m) (.inl a)).1 = (.inl (.inl a), 0) := rfl

theorem reduction_coord_witt (v : Option (Fin s) × Fin (m + 1)) :
    (reductionCoord (Φ := Φ) (s := s) (m := m) (.inr (.inl v))).1 = (.inr v.1, (v.2 : ℕ)) := rfl

theorem reduction_coord_frame (i : Fin s) :
    (reductionCoord (Φ := Φ) (s := s) (m := m) (.inr (.inr i))).1 = (.inl (.inr (.inr i)), 0) := rfl

variable {K : Type} [Field K]

def homogenizeWittPolynomial (D : ℕ) (R : MvPolynomial (Φ ⊕ WittReductionVar s m) K) :
    CoordPolynomial K fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ∑ b ∈ R.support, monomial (Finsupp.single homogenizingCoord3 (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b) +
    Finsupp.mapDomain reductionCoord b) (R.coeff b)

theorem monomial_prod_scale_generators {A : Type} [CommRing A] (ϖ : A) (v : Φ → A) (L : WittReductionVar s m → A)
    (b : Φ ⊕ WittReductionVar s m →₀ ℕ) :
    (b.prod fun i k => Sum.elim (fun a => ϖ * v a) L i ^ k) =
      ϖ ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b * b.prod fun i k => Sum.elim v L i ^ k := by
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp [mul_pow]

theorem aeval_homogenize_witt_polynomial {A : Type} [CommRing A] [Algebra K A] (D : ℕ) (R : MvPolynomial (Φ ⊕ WittReductionVar s m) K)
    (hR : WittAuxiliary.WeightedDegeneration (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) D R)
    (g : CoordIndex (fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1) → A) (v : Φ → A) (L : WittReductionVar s m → A)
    (hg : ∀ i, g (reductionCoord i) = Sum.elim (fun a => g homogenizingCoord3 * v a) L i) :
    aeval g (homogenizeWittPolynomial D R) = g homogenizingCoord3 ^ D * aeval (Sum.elim v L) R := by
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  rw [homogenizeWittPolynomial, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun x k => g x ^ k) (pow_zero _),
    Finsupp.prod_mapDomain_index (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [hg]
  have hD : g homogenizingCoord3 ^ D = g homogenizingCoord3 ^ (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b) *
      g homogenizingCoord3 ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b := by
    rw [← pow_add, Nat.sub_add_cancel (hR b hb)]
  rw [monomial_prod_scale_generators, hD]
  ring

theorem coord_weight_const_depth (p : ℕ) [Fact p.Prime] {ι : Type} (v : CoordIndex fun _ : ι => m + 1) :
    coordWeight p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1) = _
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem reduction_coord_weight_le (p : ℕ) [Fact p.Prime] (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (hA7 : a ≤ 1)
    (hOmegaEval : ∀ y, ω (.inl y) = a) (hOmegaCoe : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) (i : Φ ⊕ WittReductionVar s m) :
    ω (reductionCoord i).1.1 * coordWeight p (reductionCoord i) ≤
      (a * ((Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) i : ℝ) + (Sum.elim 0 (wittReductionWeight p) i : ℕ)) / (p : ℝ) ^ m := by
  have hpPow : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [coord_weight_const_depth]
  rcases i with a' | v | i
  · rw [reduction_coord_generator]
    simp [hOmegaEval, div_eq_mul_inv]
  · rw [reduction_coord_witt]
    simp only [Sum.elim_inr, Sum.elim_inl, wittReductionWeight, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_pow]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg p) _) (hOmegaCoe _).2) hpPow.le
  · rw [reduction_coord_frame]
    simp only [Sum.elim_inr, hOmegaEval, wittReductionWeight, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_one, pow_zero]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right hA7 hpPow.le

theorem homogenize_mem_weight_at_most3 (p : ℕ) [Fact p.Prime] (D κ : ℕ) (R : MvPolynomial (Φ ⊕ WittReductionVar s m) K)
    (hD : WittAuxiliary.WeightedDegeneration (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) D R) (hκ :
        WittAuxiliary.WeightedDegeneration (Sum.elim 0 (wittReductionWeight p)) κ R)
    (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (hA7 : a ≤ 1) (hOmegaEval : ∀ y, ω (.inl y) = a)
    (hOmegaCoe : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) :
    homogenizeWittPolynomial D R ∈ weightAtMost p _ K ω ((a * D + κ) / (p : ℝ) ^ m) := by
  classical
  have hpPow : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine mem_weightAtMost_iff.2 fun e he => ?_
  rw [homogenizeWittPolynomial, mem_support_iff, coeff_sum] at he
  obtain ⟨b, hb, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have heBound2 := mem_support_iff.2 hNonzero
  rw [Finset.mem_singleton.1 (support_monomial_subset heBound2), multiIndexWeight_add]
  set W₁ := Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b
  set HasThreeStepBoxReduction := Finsupp.weight (Sum.elim 0 (wittReductionWeight p) : Φ ⊕ WittReductionVar s m → ℕ) b
  have hStarEq : indexWeight p ω (Finsupp.single (homogenizingCoord3 (Φ := Φ) (s := s) (m := m)) (D - W₁)) =
      ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) := by
    rw [indexWeight, Finsupp.weight_single, coord_weight_const_depth]
    show ((D - W₁ : ℕ) • (ω (.inl (.inr (.inl ()))) * ((p : ℝ) ^ 0 / (p : ℝ) ^ m))) = _
    rw [hOmegaEval, nsmul_eq_mul, pow_zero]
    ring
  have hMapEq12 : indexWeight p ω (Finsupp.mapDomain reductionCoord b) ≤ (a * W₁ + HasThreeStepBoxReduction) / (p : ℝ) ^ m := by
    simp only [indexWeight, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • (ω v.1.1 * coordWeight p v))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    have hW : (a * W₁ + HasThreeStepBoxReduction) / (p : ℝ) ^ m = ∑ i ∈ b.support, (b i : ℝ) *
        ((a * ((Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) i : ℝ) + (Sum.elim 0 (wittReductionWeight p) i : ℕ)) / (p : ℝ) ^ m) := by
      simp only [W₁, HasThreeStepBoxReduction, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hW, Finsupp.sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (reduction_coord_weight_le p ω a hA7 hOmegaEval hOmegaCoe i) (Nat.cast_nonneg _)
  rw [hStarEq]
  have hk : ((D - W₁ : ℕ) : ℝ) + W₁ = D := by rw [← Nat.cast_add, Nat.sub_add_cancel (hD b hb)]
  have hL : (HasThreeStepBoxReduction : ℝ) ≤ κ := Nat.cast_le.2 (hκ b hb)
  calc ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + indexWeight p ω (Finsupp.mapDomain reductionCoord b)
      ≤ ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + (a * W₁ + HasThreeStepBoxReduction) / (p : ℝ) ^ m := by linarith
    _ = (a * (((D - W₁ : ℕ) : ℝ) + W₁) + HasThreeStepBoxReduction) / (p : ℝ) ^ m := by ring
    _ ≤ (a * D + κ) / (p : ℝ) ^ m := by
      rw [hk]
      exact div_le_div_of_nonneg_right (by linarith) hpPow.le

end of_le_const_level

section algebra
variable {R : Type} [CommRing R]

theorem eval_constraint_zero2 {γ ι : Type} (c : γ → ℤ) (x : ι → R) (Θ : R) : evalConstraintExpr c x Θ 0 = 0 :=
  Polynomial.eval₂_zero _ _

theorem eq_of_unit_mul_eq {D Y y P : R} (hD : IsUnit D) (h : D * Y = y) (h' : y = D * P) : Y = P :=
  hD.mul_left_cancel (h.trans h')

theorem eq_mul_of_cleared_denominators {D dl Y y P el G : R} (hD : IsUnit D) (hdl : IsUnit dl) (hY : D * Y = y)
    (hy : dl * y = D * P * el) (hG : dl * G = el) : Y = P * G :=
  (hD.mul hdl).mul_left_cancel (by linear_combination dl * hY + hy - D * P * hG)

theorem scaled_inverse_pair_mul_eq_pow {D dl U t y Z z ParameterInputIndex IsSpecializationGraph hLinIndep4 rho11 :
    R} {a b f670928 en ε : ℕ} (hab : b + en = a + f670928 + ε)
    (hD : IsUnit D) (hdl : IsUnit dl) (hU : IsUnit U) (hy : D * t = y) (h3 : dl * U ^ a * y = D * U ^ b * hLinIndep4)
    (hz : D * Z = z) (h6 : dl * U ^ f670928 * z = D * U ^ en * rho11) (hIntegrable : dl * ParameterInputIndex =
        hLinIndep4) (hGf : dl * IsSpecializationGraph = rho11)
    (hinv : IsSpecializationGraph * ParameterInputIndex = 1) : t * Z = U ^ ε := by
  have e1 : U ^ a * t = U ^ b * ParameterInputIndex :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ a * hy + h3 - D * U ^ b * hIntegrable)
  have e2 : U ^ f670928 * Z = U ^ en * IsSpecializationGraph :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ f670928 * hz + h6 - D * U ^ en * hGf)
  refine (hU.pow (a + f670928)).mul_left_cancel ?_
  rw [← pow_add, ← hab]
  linear_combination (U ^ f670928 * Z) * e1 + U ^ b * ParameterInputIndex * e2 + U ^ b * U ^ en * hinv

theorem scaled_beta_eq_generator_pow {D dl P U β be G el : R} {l D₀ N : ℕ} (hD : IsUnit D) (hdl : IsUnit dl)
    (hβ : D * β = be) (h4 : dl ^ l * P ^ D₀ * U ^ N * be = D * el ^ l) (hG : dl * G = el) :
    P ^ D₀ * U ^ N * β = G ^ l := by
  rw [← hG] at h4
  exact (hD.mul (hdl.pow l)).mul_left_cancel (by linear_combination dl ^ l * P ^ D₀ * U ^ N * hβ + h4)

theorem scaled_coordinate_pow_identity {D dl U Z z Ξ hChiInj : R} {f670928 en : ℕ} (hD : IsUnit D) (hdl : IsUnit dl) (hz : D * Z = z)
    (h6 : dl * U ^ f670928 * z = D * U ^ en * Ξ) (hχ : dl * hChiInj = Ξ) : hChiInj * U ^ en = U ^ f670928 * Z :=
  (hD.mul hdl).mul_left_cancel (by linear_combination -(dl * U ^ f670928) * hz - h6 + D * U ^ en * hχ)

theorem factor_beta_pow_of_unit {U evalQ β P E G : R} {l D₀ N q : ℕ} (hU : IsUnit U) (hMainBound : U ^ (N * q) * evalQ = G ^ (l * q) * E)
    (hβ : P ^ D₀ * U ^ N * β = G ^ l) : evalQ = β ^ q * (P ^ (D₀ * q) * E) := by
  refine (hU.pow (N * q)).mul_left_cancel ?_
  rw [hMainBound, pow_mul G, ← hβ]
  ring

end algebra

end ArithmeticCore.UniformSelection.Approximation3
