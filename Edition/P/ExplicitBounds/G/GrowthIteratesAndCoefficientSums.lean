/- Reading edition
Proves monotonicity and closure bounds for iterates of a growth function, defines the
absolute coefficient sum of integer polynomials, and bounds it together with total degree
under sums, products and renaming.
-/

import P.Vojta.S.SpecializationOfAuxiliaryEquations
import P.ExplicitBounds.L.LogHouseAndIdealBounds
import P.Vojta.E.EffectiveGrowthAndPolynomialBounds
import P.ExplicitBounds.A.ArithmeticEncodingAndHeightEstimates

namespace ArithBounds.EffectiveChain.HomogeneousIndices

open ArithmeticCore ArithmeticCore.V
open MvPolynomial ArithmeticCore.V.QuotientAndDeterminantSizeBounds
    ArithmeticCore.V.QuotientAndDeterminantSizeBounds.AuxiliaryPolynomials2

section CoordinateBounds2

variable {G : ℕ → ℕ}

theorem lt_growth_function (hG : Vojta.Good G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem iterate_le_iterate_of_le (hG : Vojta.Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (lt_growth_function hG b).le) h b

theorem index_le_iterate (hG : Vojta.Good G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (lt_growth_function hG _))

theorem le_iterate_of_le_iterate_of_le (hG : Vojta.Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_le_iterate_of_le hG h b)

theorem add_mul_pow_le_iterate_succ (hG : Vojta.Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem add_le_iterate_max_succ (hG : Vojta.Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (add_mul_pow_le_iterate_succ hG (le_iterate_of_le_iterate_of_le hG hx (le_max_left i j))
    (le_iterate_of_le_iterate_of_le hG hy (le_max_right i j))).1

theorem mul_le_iterate_max_succ (hG : Vojta.Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (add_mul_pow_le_iterate_succ hG (le_iterate_of_le_iterate_of_le hG hx (le_max_left i j))
    (le_iterate_of_le_iterate_of_le hG hy (le_max_right i j))).2.1

theorem pow_le_iterate_max_succ (hG : Vojta.Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (add_mul_pow_le_iterate_succ hG (le_iterate_of_le_iterate_of_le hG hx (le_max_left i j))
    (le_iterate_of_le_iterate_of_le hG hy (le_max_right i j))).2.2

theorem factorial_le_iterate_succ (hG : Vojta.Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (add_mul_pow_le_iterate_succ hG hx hx).2.2

theorem apply_le_iterate_succ (hG : Vojta.Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem iterate_le_jump_of_le_ninety_nine (hG : Vojta.Good G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ Vojta.diagonal3 G b :=
  iterate_le_iterate_of_le hG (hi.trans (index_le_iterate hG 99 b)) b

end CoordinateBounds2

section Norms

variable {σ τ : Type*}

def coeffNorm2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_norm_eq_sum_of_support_subset3 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : coeffNorm2 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem coeff_norm_add_le2 (P Q : MvPolynomial σ ℤ) :
    coeffNorm2 (P + Q) ≤ coeffNorm2 P + coeffNorm2 Q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset3 support_add,
    coeff_norm_eq_sum_of_support_subset3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_norm_eq_sum_of_support_subset3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem coeff_norm_neg (P : MvPolynomial σ ℤ) : coeffNorm2 (-P) = coeffNorm2 P := by
  simp [coeffNorm2, support_neg]

theorem coeff_norm_sub_le (P Q : MvPolynomial σ ℤ) :
    coeffNorm2 (P - Q) ≤ coeffNorm2 P + coeffNorm2 Q := by
  rw [sub_eq_add_neg, ← coeff_norm_neg Q]
  exact coeff_norm_add_le2 P (-Q)

theorem coeff_norm_sum_le2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm2 (f i) :=
  Finset.le_sum_of_subadditive coeffNorm2 (by simp [coeffNorm2]) coeff_norm_add_le2 s f

theorem coeff_norm_monomial_le2 (a : σ →₀ ℕ) (c : ℤ) : coeffNorm2 (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset3 support_monomial_subset]
  simp [coeff_monomial]

theorem coeff_norm_monomial_mul_le (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    coeffNorm2 (monomial a c * Q) ≤ c.natAbs * coeffNorm2 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (coeff_norm_sum_le2 _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact coeff_norm_monomial_le2 _ _

theorem coeff_norm_mul_le (P Q : MvPolynomial σ ℤ) :
    coeffNorm2 (P * Q) ≤ coeffNorm2 P * coeffNorm2 Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (coeff_norm_sum_le2 _ _).trans ((Finset.sum_le_sum fun a _ =>
    coeff_norm_monomial_mul_le _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem coeff_norm_rename_le2 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    coeffNorm2 (rename f P) ≤ coeffNorm2 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_norm_sum_le2 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact coeff_norm_monomial_le2 _ _

theorem coeff_norm_X_pow_le_one (i : σ) (m : ℕ) : coeffNorm2 (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact coeff_norm_monomial_le2 _ _

theorem coeff_norm_X_le_one (i : σ) : coeffNorm2 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using coeff_norm_X_pow_le_one i 1

section SelectionBounds

variable {ν : Type*}

private theorem degree_coeff_mul_le {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ coeffNorm2 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ coeffNorm2 Q ≤ n) :
    (P * Q).totalDegree ≤ d + e ∧ coeffNorm2 (P * Q) ≤ m * n :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (coeff_norm_mul_le P Q).trans (Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem degree_coeff_add_le {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ coeffNorm2 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ coeffNorm2 Q ≤ n) :
    (P + Q).totalDegree ≤ max d e ∧ coeffNorm2 (P + Q) ≤ m + n :=
  ⟨(totalDegree_add P Q).trans (max_le_max hP.1 hQ.1),
    (coeff_norm_add_le2 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem degree_coeff_sub_le {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ coeffNorm2 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ coeffNorm2 Q ≤ n) :
    (P - Q).totalDegree ≤ max d e ∧ coeffNorm2 (P - Q) ≤ m + n :=
  ⟨(totalDegree_sub P Q).trans (max_le_max hP.1 hQ.1),
    (coeff_norm_sub_le P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem degree_coeff_X_pow_le (i : ν) (m : ℕ) :
    (X i ^ m : MvPolynomial ν ℤ).totalDegree ≤ m ∧ coeffNorm2 (X i ^ m : MvPolynomial ν ℤ) ≤ 1 :=
  ⟨(totalDegree_X_pow i m).le, coeff_norm_X_pow_le_one i m⟩

private theorem degree_coeff_X_le (i : ν) :
    (X i : MvPolynomial ν ℤ).totalDegree ≤ 1 ∧ coeffNorm2 (X i : MvPolynomial ν ℤ) ≤ 1 := by
  simpa using degree_coeff_X_pow_le i 1

private theorem degree_coeff_rename_le {P : MvPolynomial σ ℤ} {d m : ℕ} (f : σ → ν)
    (hP : P.totalDegree ≤ d ∧ coeffNorm2 P ≤ m) :
    (rename f P).totalDegree ≤ d ∧ coeffNorm2 (rename f P) ≤ m :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (coeff_norm_rename_le2 f P).trans hP.2⟩

end SelectionBounds

end Norms

section Relations

variable {γ α β σ μ : Type}

private theorem bounded_of_degree_coeff_le {ν : Type} {P : MvPolynomial ν ℤ} {d m g : ℕ}
    (hP : P.totalDegree ≤ d ∧ coeffNorm2 P ≤ m) (hd : d ≤ g) (hm : m ≤ 2 ^ g) : Vojta.Bounded2 g P :=
  ⟨hP.1.trans hd, hP.2.trans hm⟩

theorem bounded_auxiliary_polynomial (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hSumLe20 : a + E ≤ g)
    (hκ : κ ≤ g) (hDegEq4 : ∀ i, (mon i).degree = κ) (hden : Vojta.Bounded2 g den)
    (hnum : ∀ l, Vojta.Bounded2 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    Vojta.Bounded2 (g + 1) (parametricAuxiliaryEquation den num e u a E mon q) := by
  have h2 : 2 ≤ 2 ^ g := Nat.le_self_pow (by omega) 2
  have hTwoPowSucc : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hmo (i : μ) : (monomial (mon i) (1 : ℤ)).totalDegree ≤ κ ∧
      coeffNorm2 (monomial (mon i) (1 : ℤ)) ≤ 1 :=
    ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (hDegEq4 i).le, coeff_norm_monomial_le2 _ _⟩
  rcases q with l | b | ⟨b, i⟩
  · exact bounded_of_degree_coeff_le (degree_coeff_sub_le (degree_coeff_mul_le (degree_coeff_rename_le _ hden) (degree_coeff_X_le _))
      (degree_coeff_rename_le _ (hnum l))) (by omega) (by omega)
  · cases b
    · exact bounded_of_degree_coeff_le (degree_coeff_sub_le (degree_coeff_X_le _) (degree_coeff_mul_le (degree_coeff_X_le _)
        (degree_coeff_rename_le _ hden))) (by omega) (by omega)
    · exact bounded_of_degree_coeff_le (degree_coeff_sub_le (degree_coeff_X_le _) (degree_coeff_mul_le (degree_coeff_X_pow_le _ a)
        (degree_coeff_X_pow_le _ E))) (by omega) (by omega)
  · exact bounded_of_degree_coeff_le (degree_coeff_sub_le (degree_coeff_X_le _) (degree_coeff_add_le
      (degree_coeff_mul_le (degree_coeff_X_le _) (degree_coeff_rename_le _ (hmo i))) (degree_coeff_mul_le
          (degree_coeff_X_le _) (degree_coeff_X_le _))))
      (by omega) (by omega)

end Relations

abbrev ExponentsOfDegree (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem card_exponents_of_degree_le (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem weighted_geom_sum_le_quarter_mul_term (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have hWMulDLe : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have hGeomSumMul : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, hGeomSumMul]
        ring

section Balancing

open _root_.NumberField Module

theorem exists_mul_log_house_norm_height_bounds (hImported2 :
    PeriodBounds.QuotientAndDeterminantSizeBounds.IdealLogApproximationStatement) {F : Type} [Field F]
    [NumberField F] (D : 𝓞 F) (hD : D ≠ 0) :
    ∃ ζ : 𝓞 F, ζ ≠ 0 ∧
      HeightElimination.logHouse (ζ * D) ≤ HeightElimination.logHouse D + 2 * finrank ℚ F *
          HeightElimination.onePlusLogAbsDiscriminant F ∧
      finrank ℚ F * (HeightElimination.logHouse D - 2 * finrank ℚ F * HeightElimination.onePlusLogAbsDiscriminant F) ≤
        ArithmeticCore.integerLogHeight (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with hdDef
  have hSumMultEqD : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hdDef, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => HeightElimination.logHouse D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤
      ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hSumMultEqD,
      ← PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_norm_eq_sum_log D hD]
    have := PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_norm_le_finrank_mul_house D
    linarith
  obtain ⟨ζ, -, hZetaNeZero, hζ⟩ := hImported2 F ⊤ top_ne_bot t hsum
  have hOneLeLD : 1 ≤ HeightElimination.onePlusLogAbsDiscriminant F := one_le_onePlusLogAbsDiscriminant F
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hZetaNeZero
  have hLogZetaMulD : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) =
      Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F,
      HeightElimination.logHouse D - 2 * d * HeightElimination.onePlusLogAbsDiscriminant F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ HeightElimination.logHouse D + 2 * d * HeightElimination.onePlusLogAbsDiscriminant F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [hLogZetaMulD]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have hZetaMulDNeZero : ζ * D ≠ 0 := mul_ne_zero hZetaNeZero hD
  refine ⟨ζ, hZetaNeZero, ?_, ?_⟩
  · have hL : 0 ≤ HeightElimination.logHouse D + 2 * d * HeightElimination.onePlusLogAbsDiscriminant F := by
      have := logHouse_nonneg D
      positivity
    refine (PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_le_iff_forall_infinite_place_le _ hL).mpr fun w => ?_
    have hZetaDNeZero : ((ζ * D : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hZetaMulDNeZero
    rw [← Real.exp_log (InfinitePlace.pos_iff.mpr hZetaDNeZero)]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_norm_eq_sum_log _ hZetaMulDNeZero]
    calc d * (HeightElimination.logHouse D - 2 * d * HeightElimination.onePlusLogAbsDiscriminant F) =
          ∑ w : InfinitePlace F,
            (w.mult : ℝ) * (HeightElimination.logHouse D - 2 * d * HeightElimination.onePlusLogAbsDiscriminant F) := by
          rw [← Finset.sum_mul, hSumMultEqD]
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem exists_nat_log_between2 (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

end Balancing

end ArithBounds.EffectiveChain.HomogeneousIndices
