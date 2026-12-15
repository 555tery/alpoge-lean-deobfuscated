/- Reading edition
Uses normalized logarithmic height estimates for sums and polynomial products to prove
that degree-compatible function field elements are closed under addition and
multiplication with explicit arithmetic bounds.
-/

module
public import P.Consequences.C.CurveFunctionArithmeticBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

private lemma ht_nonneg5 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_zero2 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma ht_mul_le3 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma ht_add_le3 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hTotalWeight : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [hTotalWeight] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma ht_sum_le_card_mul2 {ι : Type*} (s : Finset ι) (f : ι → F) (c : ℝ)
    (hf : ∀ x ∈ s, ht (f x) ≤ c) : ht (∑ x ∈ s, f x) ≤ s.card * (c + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ht_zero2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := ht_add_le3 (f a) (∑ x ∈ s, f x)
    push_cast
    linarith

private lemma ht_coeff_mul_le {n : ℕ} {h h' : ℝ} (p q : F[X]) (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hph : ∀ j, ht (p.coeff j) ≤ h) (hSumLeHalf : ∀ j, ht (q.coeff j) ≤ h')
    (j : ℕ) : ht ((p * q).coeff j) ≤ (2 * n + 1) * (h + h' + 1) := by
  have h0 : 0 ≤ h := (ht_nonneg5 _).trans (hph 0)
  have hHNonneg : 0 ≤ h' := (ht_nonneg5 _).trans (hSumLeHalf 0)
  by_cases hj : j ≤ 2 * n
  · rw [coeff_mul]
    have hs := ht_sum_le_card_mul2 (Finset.HasAntidiagonal.antidiagonal j)
      (fun x => p.coeff x.1 * q.coeff x.2) (h + h')
      fun x _ => (ht_mul_le3 _ _).trans (add_le_add (hph _) (hSumLeHalf _))
    rw [Finset.Nat.card_antidiagonal] at hs
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact_mod_cast Nat.succ_le_succ hj
  · have hIndexWeightEq : (p * q).natDegree < j :=
      (natDegree_mul_le.trans (by omega)).trans_lt (by omega : 2 * n < j)
    rw [coeff_eq_zero_of_natDegree_lt hIndexWeightEq, ht_zero2]
    positivity

end EffectiveMixedShimuraModelForm

private lemma two_mul_le_arithmeticBound (g : ℕ) : 2 * g ≤ arithmeticBound g := by
  unfold arithmeticBound
  have h1 : 1 ≤ 4 * (g + 1) := by omega
  calc 2 * g ≤ 4 * (g + 1) := by omega
    _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)

private lemma height_factor_le_arithmeticBound (g : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    2 * ((2 * g + 1 : ℝ) * ((2 * g + 1) * (H + H + 1) + 1)) ≤ arithmeticBound g * (1 + H) := by
  unfold arithmeticBound
  push_cast
  have hk : (1 : ℝ) ≤ g + 1 := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  set k : ℝ := g + 1 with hkDef2
  have e : (2 * g + 1 : ℝ) = 2 * k - 1 := by rw [hkDef2]; ring
  rw [e, show (4 * ((g : ℝ) + 1)) = 4 * k by rw [hkDef2]]
  have hKLeSq : k ≤ k ^ 2 := by nlinarith
  have hSqLeFourth : k ^ 2 ≤ k ^ 4 := by nlinarith
  have hOnePlusHNonneg : 0 ≤ 1 + H := by linarith
  have step : 2 * ((2 * k - 1) * ((2 * k - 1) * (H + H + 1) + 1)) ≤ 20 * k ^ 2 * (1 + H) := by
    nlinarith
  calc 2 * ((2 * k - 1) * ((2 * k - 1) * (H + H + 1) + 1)) ≤ 20 * k ^ 2 * (1 + H) := step
    _ ≤ 256 * k ^ 4 * (1 + H) := by nlinarith
    _ = (4 * k) ^ 4 * (1 + H) := by ring

private lemma degreeLe_of_le2 {F : Type} [Field F] {A : F[X][X]} {m n : ℕ} (h : DegreeLe2 A m)
    (hmn : m ≤ n) :
    DegreeLe2 A n :=
  ⟨h.1.trans hmn, fun i => (h.2 i).trans hmn⟩

theorem degree_compatible_add_and_mul : SumProductBounds := by
  intro F K _ _ _ _ t y g H a b ha hb
  obtain ⟨A, B, hB, hA, hBDeg2, hADeg, hASq, hab⟩ := ha
  obtain ⟨A', B', hB', hA', hBDeg, hADeg2, hASq2, hAbPrime⟩ := hb
  simp only [AlgHom.toRingHom_eq_coe] at hab hAbPrime ⊢
  have hH : 0 ≤ H := (ht_nonneg5 _).trans (hASq 0)
  have h2g := two_mul_le_arithmeticBound g
  have hbound := height_factor_le_arithmeticBound g hH
  set E : ℝ := (2 * g + 1 : ℝ) * (H + H + 1) with hEEq
  have hENonneg : 0 ≤ E := by positivity
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hg1 : (1 : ℝ) ≤ 2 * g + 1 := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  have hEScale : E + 1 ≤ (2 * g + 1 : ℝ) * (E + 1) := by nlinarith
  have hcoeff : ∀ (p q : F[X]), p.natDegree ≤ g → q.natDegree ≤ g → (∀ j, ht (p.coeff j) ≤ H) →
      (∀ j, ht (q.coeff j) ≤ H) → ∀ j, ht ((p * q).coeff j) ≤ E :=
    fun p q hp hq hph hSumLeHalf j => ht_coeff_mul_le p q hp hq hph hSumLeHalf j
  have hden : ∀ j, ht ((B * B').coeff j) ≤ arithmeticBound g * (1 + H) := fun j =>
    (hcoeff B B' hBDeg2 hBDeg hASq hASq2 j).trans (by linarith)
  have hDegLe : (B * B').natDegree ≤ arithmeticBound g := natDegree_mul_le.trans (by omega)
  constructor
  · refine ⟨A * C B' + A' * C B, B * B', mul_ne_zero hB hB', ?_, hDegLe, ?_, hden, ?_⟩
    · refine degreeLe_of_le2 ⟨?_, fun i => ?_⟩ h2g
      · exact natDegree_add_le_of_degree_le
          ((natDegree_mul_C_le _ _).trans (by have := hA.1; omega))
          ((natDegree_mul_C_le _ _).trans (by have := hA'.1; omega))
      · rw [coeff_add, coeff_mul_C, coeff_mul_C]
        exact natDegree_add_le_of_degree_le
          (natDegree_mul_le.trans (by have := hA.2 i; omega))
          (natDegree_mul_le.trans (by have := hA'.2 i; omega))
    · intro i j
      rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
      have h1 := hcoeff _ _ (hA.2 i) hBDeg (hADeg i) hASq2 j
      have h2 := hcoeff _ _ (hA'.2 i) hBDeg2 (hADeg2 i) hASq j
      have := ht_add_le3 ((A.coeff i * B').coeff j) ((A'.coeff i * B).coeff j)
      nlinarith
    · rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, map_mul]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      linear_combination (aeval t B') * hab + (aeval t B) * hAbPrime
  · refine ⟨A * A', B * B', mul_ne_zero hB hB', ?_, hDegLe, ?_, hden, ?_⟩
    · refine degreeLe_of_le2 ⟨natDegree_mul_le.trans (by have := hA.1; have := hA'.1; omega),
        fun i => ?_⟩ h2g
      rw [coeff_mul]
      exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
        natDegree_mul_le.trans (by have := hA.2 x.1; have := hA'.2 x.2; omega)
    · intro i j
      by_cases hi : i ≤ 2 * g
      · rw [coeff_mul, finsetSum_coeff]
        have hs := ht_sum_le_card_mul2 (Finset.HasAntidiagonal.antidiagonal i)
          (fun x => (A.coeff x.1 * A'.coeff x.2).coeff j) E
          fun x _ => hcoeff _ _ (hA.2 x.1) (hA'.2 x.2) (hADeg x.1) (hADeg2 x.2) j
        rw [Finset.Nat.card_antidiagonal] at hs
        have hi' : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast Nat.succ_le_succ hi
        refine hs.trans ((mul_le_mul_of_nonneg_right hi' (by linarith)).trans ?_)
        linarith
      · have hIndexWeightEq : (A * A').natDegree < i :=
          (natDegree_mul_le.trans (by have := hA.1; have := hA'.1; omega)).trans_lt
            (by omega : 2 * g < i)
        rw [coeff_eq_zero_of_natDegree_lt hIndexWeightEq, coeff_zero, ht_zero2]
        positivity
    · rw [eval₂_mul, map_mul]
      simp only [AlgHom.toRingHom_eq_coe]
      linear_combination (aeval t B' * b) * hab +
        (A.eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y) * hAbPrime

end ArithmeticResults.Curves2
