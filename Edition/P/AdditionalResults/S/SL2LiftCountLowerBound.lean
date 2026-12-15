/- Reading edition
Proves that every determinant one matrix modulo a prime has at least about T² divided by
p³ log² T integer lifts with entries bounded by T, for sufficiently large T.
-/

module
public import P.AdditionalResults.R.RotationInvarianceOfLiftCount
public import P.AdditionalResults.I.InversePairsInjectIntoLifts
public import P.AdditionalResults.I.InversePairCountForLargePrimes
public import P.AdditionalResults.P.PrimeSumLowerBoundOnInterval
public import P.AdditionalResults.L.LargeRangeNumericalInequalities

@[expose] public section

namespace SL2LiftCounting

private theorem count_lower_bound_of_lower_left_ne_zero {p : ℕ} [hpf : Fact p.Prime]
    (G : Matrix (Fin 2) (Fin 2) (ZMod p)) (hG : G.det = 1) (hG₀ : G 1 0 ≠ 0) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤ boundedLiftCount2 p G T := by
  classical
  have hp := hpf.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hAux14, hpL⟩ := halfRange_bounds hp2 hT hT₀
  have hRpowLe : 2 * p * (T / (2 * p)) ≤ T := Nat.mul_div_le T (2 * p)
  have hTLe4 : T < 2 * p * (T / (2 * p) + 1) := by
    have h1 := Nat.div_add_mod T (2 * p)
    have h2 := Nat.mod_lt T (show 0 < 2 * p by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  set L := T / (2 * p) with hL
  set P := (Finset.Ioc (L / 8) L).filter Nat.Prime with hP
  have hPrimeMem : ∀ l ∈ P, l.Prime ∧ 2 * p < l ∧ L + 1 ≤ 8 * l ∧ l ≤ L := by
    intro l hl
    simp only [hP, Finset.mem_filter, Finset.mem_Ioc] at hl
    exact ⟨hl.2, by omega, by omega, hl.1.2⟩
  have hCastNe4 : ∀ l ∈ P, (l : ZMod p) ≠ 0 := by
    intro l hl
    obtain ⟨hLogHeight2, hLabelBound, -, -⟩ := hPrimeMem l hl
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq hp hLogHeight2).1 hdvd
    omega
  have hTControl : ∀ l ∈ P, liftedQuotient p (G 1 0) l * l ≤ T := by
    intro l hl
    obtain ⟨-, -, -, hlLeL⟩ := hPrimeMem l hl
    have h1 : liftedQuotient p (G 1 0) l * l ≤ 2 * p * l :=
      Nat.mul_le_mul_right _ (deflatedFiber_lt_two_mul (G 1 0) l).le
    have h2 : 2 * p * l ≤ 2 * p * L := Nat.mul_le_mul_left _ hlLeL
    omega
  have hRightAux : ∀ l ∈ P, T ≤ 17 * p * l := by
    intro l hl
    obtain ⟨-, -, hAuxBound, -⟩ := hPrimeMem l hl
    have h1 : 2 * p * (L + 1) ≤ 2 * p * (8 * l) := Nat.mul_le_mul_left _ hAuxBound
    have h2 : 2 * p * (8 * l) ≤ 17 * p * l := by
      have e1 : 2 * p * (8 * l) = 16 * (p * l) := by ring
      have e2 : 17 * p * l = 17 * (p * l) := by ring
      omega
    omega
  have hs : ∀ c ∈ P.image (fun l => liftedQuotient p (G 1 0) l * l),
      2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = G 1 0 := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hLogHeight2, -, -, -⟩ := hPrimeMem l hl
    refine ⟨?_, hTControl l hl, deflatedFiber_mul_cast_eq _ (hCastNe4 l hl)⟩
    have h1 := le_deflatedFiber p (G 1 0) l
    have h2 := hLogHeight2.two_le
    calc 2 ≤ 1 * 2 := by norm_num
      _ ≤ liftedQuotient p (G 1  0) l * l := Nat.mul_le_mul (by omega) h2
  have hCount := sum_inversePairCount_le_count G hG (isUnit_iff_ne_zero.2 hG₀) _ hs
  rw [Finset.sum_image fun l hl l' hl' h => deflatedFiber_mul_injOn (G 1 0)
    ⟨(hPrimeMem l hl).1, (hPrimeMem l hl).2.1.le⟩ ⟨(hPrimeMem l' hl').1, (hPrimeMem l' hl').2.1.le⟩ h] at hCount
  have hper : ∀ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) ≤
      inversePairCount p (liftedQuotient p (G 1 0) l * l) (G 0 0) (G 1 1) := by
    intro l hl
    obtain ⟨hLogHeight2, hLabelBound, -, -⟩ := hPrimeMem l hl
    exact inversePairCount_lower_bound_of_large_prime hp hLogHeight2 hLabelBound hG₀ (hTControl l hl)
      (poly_log_le_fourth_root hp2 hT hT₀ (hRightAux l hl)) _ _
  have hk : (0 : ℝ) < 3 * p * (Nat.log 2 p + 2) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  calc (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2)
      ≤ (L : ℝ) ^ 2 / (64 * Real.log L) / (3 * p * (Nat.log 2 p + 2)) :=
        main_lower_bound_comparison hp2 hT hT₀
    _ ≤ (∑ l ∈ P, (l : ℝ)) / (3 * p * (Nat.log 2 p + 2)) := by
        gcongr
        exact Nat.prime_sum_Ioc_eighth_lower_bound hAux14
    _ = ∑ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) := Finset.sum_div _ _ _
    _ ≤ ∑ l ∈ P, (inversePairCount p (liftedQuotient p (G 1 0) l * l) (G 0 0) (G 1 1) : ℝ) :=
        Finset.sum_le_sum hper
    _ ≤ boundedLiftCount2 p G T := by exact_mod_cast hCount

theorem lift_count_lower_bound {p : ℕ} [Fact p.Prime] (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤
      boundedLiftCount2 p (g : Matrix (Fin 2) (Fin 2) (ZMod p)) T := by
  have hDetAux4 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.det_coe
  by_cases h : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
  · rw [← count_mul_rotation_eq]
    refine count_lower_bound_of_lower_left_ne_zero _ ?_ ?_ hT hT₀
    · rw [Matrix.det_mul, hDetAux4, Matrix.det_fin_two_of]
      ring
    · have h2 := hDetAux4
      rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at h2
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, h,
        zero_mul, mul_one, zero_add]
      exact right_ne_zero_of_mul (h2 ▸ one_ne_zero)
  · exact count_lower_bound_of_lower_left_ne_zero _ hDetAux4 h hT hT₀

end SL2LiftCounting
