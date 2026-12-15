/- Reading edition
Shows multiples of non-torsion points have distinct x-coordinates and avoid bad reduction,
chooses a large power of four to dominate error terms, and combines linear estimates to
bound heights from below.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

public section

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

private lemma exists_exponent_making_gap_positive (C : ℝ) :
    ∃ m : ℕ, 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) := by
  set N : ℕ := ⌈41 + 160 * |C|⌉₊
  refine ⟨N, ?_⟩
  have hN : 41 + 160 * |C| ≤ (N : ℝ) := Nat.le_ceil _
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

private lemma height_lower_bound_of_linear_estimates {a s k S r h ComplexFunction hCLeMul J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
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

theorem mordell_height_lower_bound : LargeCurveHeightReduction := by
  intro hQ hF _ hLBound2 hL2 hS
  obtain ⟨ComplexFunction, hCF⟩ := hF
  obtain ⟨hCLeMul, hCS⟩ := hS
  obtain ⟨m, hm⟩ := exists_exponent_making_gap_positive ComplexFunction
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * (58).factorial
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have hInjective19 : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * (58).factorial = ((e b' : ℕ) + 1) * (58).factorial := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with hS4
  have hSPos : 0 < S := Finset.sum_pos (fun b _ ↦ by have := hcpos b; positivity)
    Finset.univ_nonempty
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := mul_pos (by linarith) hSPos
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  refine ⟨1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) * S)), 2 * (a * |hCLeMul|), by positivity, ?_⟩
  intro A B hD hR hJNonneg P hP
  have hT : ∀ p ∈ boundedValuationBadPrimes A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ shortDiscriminantFactor A B ∧
      ∀ b (i : ℕ), ¬ hasSingularReduction p ((2 ^ i) • (c b • P)) := fun p hp ↦ by
    have hp' := Finset.mem_filter.mp hp
    rw [Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ doubled_factorial_multiple_regular hD hR hLBound2 hL2 hp P _ i⟩
  have hCfBound := hCF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ positive_nsmul_nontorsion_ne_zero hP (hcpos b))
    (nontorsion_nsmul_xRep_injective hP c hcpos hInjective19) (boundedValuationBadPrimes A B) hT
  have hsum : ∑ b, canonicalHeight4 (c b • P) = S * canonicalHeight4 P := by
    rw [hS4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at hCfBound
  have hIndexJ : 0 ≤ shortCurveHeight A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact height_lower_bound_of_linear_estimates ha hK (by positivity) hIndexJ hm hJNonneg hCfBound (hCS A B hD hR)

end ArithmeticResults
