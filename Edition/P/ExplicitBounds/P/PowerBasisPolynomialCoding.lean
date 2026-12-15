/- Reading edition
Constructs integer coordinate polynomials for scaled substitutions in a number field,
preserving the degree bound and controlling coefficient heights through weighted
homogeneity.
-/

import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions

section

noncomputable section

namespace ArithBounds.IntegralCoordinateTransfer

open NumberField

open MvPolynomial

section Substitution

variable {F : Type} [Field F] {d : ℕ} {ι : Type}

private def powerBasisForm (θ : 𝓞 F) (d : ℕ) (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

private def coordinateWeight2 (ι : Type) (d : ℕ) (q : ι × Fin d) : ι →₀ ℕ := Finsupp.single q.1 1

private theorem power_basis_form_weighted_homogeneous (θ : 𝓞 F) (l : ι) :
    IsWeightedHomogeneous (coordinateWeight2 ι d) (powerBasisForm θ d l) (Finsupp.single l 1) :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ =>
    (isWeightedHomogeneous_X (𝓞 F) _ (l, a)).C_mul _

private theorem subst_monomial_weighted_homogeneous (θ : 𝓞 F) (m : ι →₀ ℕ) :
    IsWeightedHomogeneous (coordinateWeight2 ι d)
      (aeval (powerBasisForm θ d) (monomial m (1 : 𝓞 F))) m := by
  classical
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
  convert IsWeightedHomogeneous.prod m.support _ (fun l => m l • Finsupp.single l 1)
    fun l _ => (power_basis_form_weighted_homogeneous θ l).pow (m l)
  simp_rw [Finsupp.smul_single_one]
  exact (Finsupp.sum_single m).symm

private theorem scale_degree_succ (Δ : 𝓞 F) {k : ℕ} {P : MvPolynomial ι (𝓞 F)}
    (hP : P.totalDegree ≤ k) : homogenizeAt Δ (k + 1) P = C Δ * homogenizeAt Δ k P := by
  unfold homogenizeAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [C_mul_monomial, Nat.sub_add_comm ((le_totalDegree hm).trans hP), pow_succ]
  ring_nf

private theorem coeff_subst_scaled_polynomial (θ Δ : 𝓞 F) (e : ℕ) (P : MvPolynomial ι (𝓞 F))
    (n : ι × Fin d →₀ ℕ) :
    (aeval (powerBasisForm θ d) (homogenizeAt Δ e P)).coeff n =
      P.coeff (n.weight (coordinateWeight2 ι d)) *
        Δ ^ (e - (n.weight (coordinateWeight2 ι d)).degree) *
        (aeval (powerBasisForm θ d)
          (monomial (n.weight (coordinateWeight2 ι d)) (1 : 𝓞 F))).coeff n := by
  classical
  have hValLe7 (m : ι →₀ ℕ) (c : 𝓞 F) : aeval (powerBasisForm θ d) (monomial m c) =
      C c * aeval (powerBasisForm θ d) (monomial m (1 : 𝓞 F)) := by
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold homogenizeAt
  rw [map_sum, coeff_sum, Finset.sum_eq_single (n.weight (coordinateWeight2 ι d))]
  · rw [hValLe7, coeff_C_mul]
    rfl
  · intro m _ hm
    rw [hValLe7, coeff_C_mul]
    exact mul_eq_zero_of_right _
      ((subst_monomial_weighted_homogeneous θ m).coeff_eq_zero n (Ne.symm hm))
  · intro hm
    rw [hValLe7, coeff_C_mul, notMem_support_iff.1 hm, zero_mul, zero_mul]

private theorem coordinate_weight_degree (n : ι × Fin d →₀ ℕ) :
    (n.weight (coordinateWeight2 ι d)).degree = n.degree := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all
  | single => simp [Finsupp.weight_apply, coordinateWeight2]

variable [NumberField F]

private def powerBasisHouseFactor (θ : 𝓞 F) (d : ℕ) : ℝ := (d + 1) * max 1 (house (θ : F)) ^ d

private theorem one_le_power_basis_house_factor (θ : 𝓞 F) : 1 ≤ powerBasisHouseFactor θ d :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (le_max_left _ _))

private theorem house_coeff_mul_power_basis_form (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * powerBasisForm θ d l).coeff n : 𝓞 F) : F) ≤ powerBasisHouseFactor θ d * H := by
  classical
  have hH : 0 ≤ H := (house_nonneg _).trans (hP 0)
  have hValLe7 (a : Fin d) : house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤
      max 1 (house (θ : F)) ^ d * H := by
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X']
    split_ifs
    · push_cast
      refine (house_mul_le _ _).trans (mul_le_mul ?_ (hP _) (house_nonneg _) (by positivity))
      rw [house_pow]
      exact (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) a.isLt.le)
    · simpa [house] using by positivity
  unfold powerBasisForm powerBasisHouseFactor
  rw [Finset.mul_sum, coeff_sum]
  push_cast
  refine (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun a _ => hValLe7 a).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) ≤ max 1 (house (θ : F)) ^ d * H := by positivity
  nlinarith

private theorem house_coeff_power_basis_pow_mul (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (b : ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((powerBasisForm θ d l ^ b * P).coeff n : 𝓞 F) : F) ≤ powerBasisHouseFactor θ d ^ b * H := by
  induction b generalizing n with
  | zero => simpa using hP n
  | succ b ih =>
    rw [pow_succ, mul_right_comm, pow_succ', mul_assoc (powerBasisHouseFactor θ d)]
    exact house_coeff_mul_power_basis_form θ ih l n

private theorem house_coeff_subst_monomial (θ : 𝓞 F) (m : ι →₀ ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((aeval (powerBasisForm θ d) (monomial m (1 : 𝓞 F))).coeff n : 𝓞 F) : F) ≤
      powerBasisHouseFactor θ d ^ m.degree := by
  classical
  induction m using Finsupp.induction generalizing n with
  | zero => simpa [coeff_one, house] using by split_ifs <;> simp
  | single_add l b m _ _ ih =>
    rw [← one_mul (1 : 𝓞 F), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow,
      aeval_X, map_add, Finsupp.degree_single, pow_add]
    exact house_coeff_power_basis_pow_mul θ ih l b n

private theorem log_house_coeff_subst_scaled (θ : 𝓞 F) (Δ : ℤ) {k : ℕ}
    {P : MvPolynomial ι (𝓞 F)} {B : ℝ} (hIndexWeightEq : P.totalDegree ≤ k)
    (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B) (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house
        (((aeval (powerBasisForm θ d) (homogenizeAt (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) : F))) ≤
      B + k * (ArithmeticCore.integerLogHeight Δ + Real.log (powerBasisHouseFactor θ d)) := by
  obtain ⟨m, hm⟩ : ∃ m, n.weight (coordinateWeight2 ι d) = m := ⟨_, rfl⟩
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F))
  set D := max 1 |(Δ : ℝ)|
  have hA : 1 ≤ A := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hE : 1 ≤ powerBasisHouseFactor θ d := one_le_power_basis_house_factor θ
  have hbound : house (((aeval (powerBasisForm θ d) (homogenizeAt (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) :
      F) ≤ A * D ^ k * powerBasisHouseFactor θ d ^ k := by
    rw [coeff_subst_scaled_polynomial, hm]
    rcases eq_or_ne (P.coeff m) 0 with h | h
    · simp only [h, zero_mul]
      simpa [house] using by positivity
    have hmDegLe : m.degree ≤ k := (le_totalDegree (mem_support_iff.2 h)).trans hIndexWeightEq
    push_cast
    refine (house_mul_le _ _).trans (mul_le_mul ((house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) ?_ (house_nonneg _) (by positivity)))
      ((house_coeff_subst_monomial θ m n).trans (pow_le_pow_right₀ hE hmDegLe))
      (house_nonneg _) (by positivity))
    rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) (by simp [D]) _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le _ _))
  calc Real.log (max 1 _) ≤ Real.log (A * D ^ k * powerBasisHouseFactor θ d ^ k) :=
        Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hD)) (one_le_pow₀ hE)) hbound)
    _ = Real.log A + k * ArithmeticCore.integerLogHeight Δ + k * Real.log (powerBasisHouseFactor θ d) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow, Real.log_pow, ArithmeticCore.integerLogHeight]
    _ ≤ B + k * (ArithmeticCore.integerLogHeight Δ + Real.log (powerBasisHouseFactor θ d)) := by linarith [hB m]

end Substitution

theorem exists_integer_coordinate_polynomials {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} (hT : IntegralCoordinateData F d θ f Δ co)
    (k : ℕ) {ι κ : Type} (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ)
    (hIndexWeightEq : ∀ i, (ρ i).totalDegree ≤ k)
    (hcoeff : ∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) :
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, ArithmeticCore.integerLogHeight ((ρ' q).coeff a) ≤ B + relationHeightFactor d k *
          ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
          (homogenizeAt (Δ : 𝓞 F) (k + 1) (ρ i)) := by
  classical
  have hL : 1 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this, show ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F = 1 + Real.log |(discr F : ℝ)| from
        rfl]
  have hC : (k * coordinateHeightFactor d + k * d + k * d * coordinateHeightFactor d +
      coordinateHeightFactor d : ℝ) ≤ relationHeightFactor d k := by
    unfold coordinateHeightFactor relationHeightFactor
    exact_mod_cast (by ring_nf; omega)
  have hE : Real.log (powerBasisHouseFactor θ d) ≤ d + d * (coordinateHeightFactor d *
      ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) := by
    unfold powerBasisHouseFactor
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity),
      mul_le_mul_of_nonneg_left hT.hLogHouseLe3 (Nat.cast_nonneg d)]
  let T (i : κ) := aeval (powerBasisForm θ d) (homogenizeAt (Δ : 𝓞 F) k (ρ i))
  obtain ⟨ρ', hRho⟩ : ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ,
      ∀ q n, (ρ' q).coeff n = co ((T q.1).coeff n) q.2 :=
    ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), fun q n => by
      by_cases h : (T q.1).coeff n = 0 <;> simp [coeff_monomial, h]⟩
  refine ⟨ρ', fun q => ?_, fun q n => ?_, fun i => ?_⟩
  · refine Finset.sup_le fun n hn => ?_
    have hCoeffNeZero : (T q.1).coeff n ≠ 0 := fun h => mem_support_iff.1 hn (by simp [hRho, h])
    rw [coeff_subst_scaled_polynomial] at hCoeffNeZero
    change n.degree ≤ k
    rw [← coordinate_weight_degree]
    exact (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hCoeffNeZero)))).trans
      (hIndexWeightEq q.1)
  · rw [hRho]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc ArithmeticCore.integerLogHeight (co ((T q.1).coeff n) q.2)
        ≤ B + k * (ArithmeticCore.integerLogHeight Δ + Real.log (powerBasisHouseFactor θ d)) + coordinateHeightFactor d *
            ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
          by linarith [hT.power_basis_coordinate_height_le ((T q.1).coeff n) q.2,
            log_house_coeff_subst_scaled θ Δ (hIndexWeightEq q.1) (hcoeff q.1) n]
      _ ≤ B + (k * coordinateHeightFactor d + k * d + k * d * coordinateHeightFactor d +
          coordinateHeightFactor d) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hT.deltaHeight hE) hk,
            mul_le_mul_of_nonneg_left hL (mul_nonneg hk (Nat.cast_nonneg d))]
      _ ≤ B + relationHeightFactor d k * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by gcongr
  · change _ = aeval (powerBasisForm θ d) _
    rw [scale_degree_succ _ (hIndexWeightEq i), map_mul, aeval_C, algebraMap_eq]
    refine MvPolynomial.ext _ _ fun n => ?_
    rw [coeff_C_mul, hT.mul_eq_sum_proj_mul, coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_C_mul, coeff_map, hRho, eq_intCast, zsmul_eq_mul, mul_comm]

end ArithBounds.IntegralCoordinateTransfer
