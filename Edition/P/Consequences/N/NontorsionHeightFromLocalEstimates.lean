/- Reading edition
Combines local estimates for multiples of points, quadratic height scaling and a prime sum
bound to obtain an explicit height lower bound for nontorsion points.
-/

module
public import P.Consequences.H.HeightLowerBoundRoadmap

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

private lemma factorial_multiple_not_singular {A B : ℤ} (hD : shortDiscriminantFactor A B ≠ 0)
    (hR : IsFourthSixthPrimitive A B) (hLBound2 : FactorialMultipleNonsingular) (hL2 : TwelveMultipleNonsingular) {p : ℕ}
    (hp : p ∈ boundedValuationBadPrimes A B) (Q : ShortCurvePoint A B) :
    ¬ hasSingularReduction p ((58).factorial • Q) := by
  simp only [boundedValuationBadPrimes, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hpd, -⟩, h5, hn⟩ := hp
  have hpAux : (p : ℤ) ∣ shortDiscriminantFactor A B := Int.natCast_dvd.mpr hpd
  by_cases hA : (p : ℤ) ∣ A
  · obtain ⟨m, hm⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    rw [hm, mul_smul]
    exact hL2 A B hD p hpp h5 hpAux hA (hR p hpp) (m • Q)
  · obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial
      (show padicValInt p (shortDiscriminantFactor A B) + 2 ≤ 58 by omega)
    rw [hm, mul_smul]
    exact hLBound2 A B hD p hpp h5 hpAux hA (m • Q)

private lemma doubled_factorial_multiple_regular {A B : ℤ} (hD : shortDiscriminantFactor A B ≠ 0)
    (hR : IsFourthSixthPrimitive A B) (hLBound2 : FactorialMultipleNonsingular) (hL2 : TwelveMultipleNonsingular) {p : ℕ}
    (hp : p ∈ boundedValuationBadPrimes A B) (P : ShortCurvePoint A B) (c i : ℕ) :
    ¬ hasSingularReduction p ((2 ^ i) • ((c * (58).factorial) • P)) := by
  have h : (2 ^ i) • ((c * (58).factorial) • P) = (58).factorial • ((2 ^ i * c) • P) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    ring
  rw [h]
  exact factorial_multiple_not_singular hD hR hLBound2 hL2 hp _

private lemma positive_nsmul_nontorsion_ne_zero {A B : ℤ} {P : ShortCurvePoint A B}
    (hP : ¬ IsOfFinAddOrder P) {c : ℕ} (hc : 0 < c) : c • P ≠ 0 := fun h ↦
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c, hc, h⟩)

private lemma nontorsion_nsmul_xRep_injective {A B : ℤ} {P : ShortCurvePoint A B} (hP : ¬ IsOfFinAddOrder P)
    {ι : Type} (c : ι → ℕ) (hc : ∀ b, 0 < c b) (hinj : Function.Injective c) :
    Function.Injective fun b ↦ (c b • P).xRep := by
  intro b b' h
  have h' : (c b • P).xRep = (c b' • P).xRep := h
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep h' with h'' | h''
  · exact hinj (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP h'')
  · exfalso
    have hb := hc b
    refine hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c b + c b', by omega, ?_⟩)
    rw [add_nsmul, h'', neg_add_cancel]

private lemma four_pow_main_term_dominates_error (C : ℝ) (N : ℕ) (hN : 41 + 160 * |C| ≤ (N : ℝ)) :
    1 ≤ (4 : ℝ) ^ N * ((4 : ℝ) ^ N - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (N + 1) * ((N + 1 : ℕ) : ℝ)) := by
  have hc : 0 ≤ |C| := abs_nonneg C
  have hPowBound8 : N * (N + 1) ≤ 4 ^ N := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h4 : (4 : ℕ) ^ N = 2 ^ N * 2 ^ N := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    exact Nat.mul_le_mul h1.le h1
  have hn : (N : ℝ) * (N + 1) ≤ (4 : ℝ) ^ N := by exact_mod_cast hPowBound8
  have hNBound : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA : 40 + 160 * |C| * (N + 1) ≤ (4 : ℝ) ^ N - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ N + 1)]
  have hB : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
  have hProdBound := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 4 ^ N)
  push_cast
  rw [pow_succ]
  nlinarith

private lemma chosen_exponent_ge_error_threshold :
    41 + 160 * |((baseExponent2 : ℕ) : ℝ)| ≤ ((iterationDepth : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [iterationDepth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_refl]

private lemma scaled_mass_le_height {a s k S r h ComplexFunction hCLeMul J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
    (hkBound : 0 ≤ k * r) (hIndexJ : 0 ≤ J) (hRep : 1 ≤ a / 20 - |ComplexFunction| * (k * r))
    (hJNonneg : 2 * (a * |hCLeMul|) ≤ J) (hCfBound : a * s ≤ (k - 1) * (S * h) + ComplexFunction * k * r * J)
    (hMass : J / 20 - hCLeMul ≤ s) : 1 / (2 * ((k - 1) * S)) * J ≤ h := by
  have h1 : a * (J / 20 - hCLeMul) ≤ a * s := mul_le_mul_of_nonneg_left hMass ha
  have h2 : ComplexFunction * (k * r) * J ≤ |ComplexFunction| * (k * r) * J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self ComplexFunction) hkBound) hIndexJ
  have h3 : J ≤ (a / 20 - |ComplexFunction| * (k * r)) * J := le_mul_of_one_le_left hIndexJ hRep
  have h4 : a * hCLeMul ≤ a * |hCLeMul| := mul_le_mul_of_nonneg_left (le_abs_self hCLeMul) ha
  have h5 : J ≤ 2 * ((k - 1) * S * h) := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

private lemma four_pow_sub_one_mul_sum_squares_pos (m : ℕ) : 0 < ((4 : ℝ) ^ (m + 1) - 1) *
    (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ) := by
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  refine mul_pos (by linarith) (Nat.cast_pos.mpr (Finset.sum_pos (fun i _ ↦ by positivity) ?_))
  exact Finset.nonempty_range_iff.mpr (by positivity)

private lemma nontorsion_height_lower_bound_aux (K m : ℕ) (hQ : CanonicalHeightQuadraticity)
    (hF : BadPrimeSumBound baseExponent2) (hLBound2 : FactorialMultipleNonsingular) (hL2 : TwelveMultipleNonsingular)
    (hS : BadPrimeLogLowerBound (radicalScaledConstant K))
    (hm : 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |((baseExponent2 : ℕ) : ℝ)| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)))
    {A B : ℤ} (hD : shortDiscriminantFactor A B ≠ 0) (hR : IsFourthSixthPrimitive A B)
    (hJNonneg : 2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((radicalScaledConstant K : ℕ) : ℝ)|) ≤
      shortCurveHeight A B)
    (P : ShortCurvePoint A B) (hP : ¬ IsOfFinAddOrder P) :
    1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) *
      (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ))) *
        shortCurveHeight A B ≤ canonicalHeight4 P := by
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * Nat.factorial 58
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have hInjective19 : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * Nat.factorial 58 = ((e b' : ℕ) + 1) * Nat.factorial 58 := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with hS4
  have hcard : Fintype.card (Fin (m + 1) → Fin 4) = 4 ^ (m + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hw : ∑ b, c b ^ 2 =
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 := by
    rw [← hcard]
    exact (Equiv.sum_comp e (fun i ↦ (((i : ℕ) + 1) * Nat.factorial 58) ^ 2)).trans
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1) * Nat.factorial 58) ^ 2) _)
  have hUpperEstimate3 : S = (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 : ℕ))
      : ℝ) := by
    rw [hS4, ← hw, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (Nat.cast_pow _ _).symm
  rw [← hUpperEstimate3]
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := by
    rw [hUpperEstimate3]
    exact four_pow_sub_one_mul_sum_squares_pos m
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 with hA6
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have hT : ∀ p ∈ boundedValuationBadPrimes A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ shortDiscriminantFactor A B ∧
      ∀ b (i : ℕ), ¬ hasSingularReduction p ((2 ^ i) • (c b • P)) := by
    intro p hp
    have hp' := hp
    simp only [boundedValuationBadPrimes, Finset.mem_filter, Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ doubled_factorial_multiple_regular hD hR hLBound2 hL2 hp P _ i⟩
  have hCfBound := hF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ positive_nsmul_nontorsion_ne_zero hP (hcpos b))
    (nontorsion_nsmul_xRep_injective hP c hcpos hInjective19) (boundedValuationBadPrimes A B) hT
  have hsum : ∑ b, canonicalHeight4 (c b • P) = S * canonicalHeight4 P := by
    rw [hS4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at hCfBound
  have hIndexJ : 0 ≤ shortCurveHeight A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact scaled_mass_le_height ha hK (by positivity) hIndexJ hm hJNonneg hCfBound (hS A B hD hR)

private lemma height_bound_of_exponent_threshold (K m S a : ℕ) (hQ : CanonicalHeightQuadraticity)
    (hF : BadPrimeSumBound baseExponent2) (hLBound2 : FactorialMultipleNonsingular) (hL2 : TwelveMultipleNonsingular)
    (hS : BadPrimeLogLowerBound (radicalScaledConstant K))
    (hm : 41 + 160 * |((baseExponent2 : ℕ) : ℝ)| ≤ (m : ℝ))
    (hUpperEstimate3 : S = ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2)
    (ha : a = 4 ^ m * (4 ^ m - 1) / 2) :
    LargeHeightLowerBound (1 / ((2 * (4 ^ (m + 1) - 1) * S : ℕ) : ℝ))
      ((2 * a * radicalScaledConstant K : ℕ) : ℝ) := by
  subst hUpperEstimate3 ha
  have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hFirst : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hden : ((2 * (4 ^ (m + 1) - 1) *
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ) : ℝ) =
      2 * (((4 : ℝ) ^ (m + 1) - 1) *
        (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]
    push_cast
    ring
  have hNondeg : ((4 ^ m * (4 ^ m - 1) / 2 : ℕ) : ℝ) = (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub hFirst]
    push_cast
    ring
  have hsize : ((2 * (4 ^ m * (4 ^ m - 1) / 2) * radicalScaledConstant K : ℕ) : ℝ) =
      2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((radicalScaledConstant K : ℕ) : ℝ)|) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_mul, hNondeg]
    push_cast
    ring
  refine ⟨?_, fun A B hD hR hJNonneg P hP ↦ ?_⟩
  · rw [hden]
    exact one_div_pos.mpr (by linarith [four_pow_sub_one_mul_sum_squares_pos m])
  · rw [hsize] at hJNonneg
    rw [hden]
    exact nontorsion_height_lower_bound_aux K m hQ hF hLBound2 hL2 hS (four_pow_main_term_dominates_error _ _ hm) hD hR hJNonneg P hP

theorem height_bound_of_local_estimates : LargeHeightStep := by
  intro K hQ hF hLBound2 hL2 hS
  exact height_bound_of_exponent_threshold K iterationDepth ((fun _ : ℕ ↦ factorialSquareSum) K)
    ((fun _ : ℕ ↦ pairCount) K) hQ hF hLBound2 hL2 hS chosen_exponent_ge_error_threshold rfl rfl

end ArithmeticResults
