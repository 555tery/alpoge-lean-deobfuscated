/- Reading edition
Combines separate counting estimates for large and bounded nonzero right sides with growth
function iteration to obtain lifted bounds for primitive Thue solutions.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
public import P.Consequences.P.PrimitiveThueBoundsFromSmallSolutions
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds
    ArithmeticResults.Curves2

private lemma thue_encard_le_of_large_value {G : ℕ → ℕ} (hsum : smallThueSolutionBoundWith G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : IsSquarefreeBinaryForm n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H)
    (hm : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|) :
    {p : ℤ × ℤ | homogeneousEval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + 2 * n) := by
  by_contra hlt
  rw [not_le] at hlt
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hm
    exact (hm.trans_le' (by positivity)).false
  obtain ⟨p, hp, hUpper⟩ := hsum n hn (2 * n) φ H m _ hsq hH hm0 (fun p hp => hp) hlt
  obtain ⟨hWitness, -⟩ := hp
  have hbound := abs_homogeneous_eval_le_coeff_bound n φ H hH p.1 p.2
  rw [hWitness] at hbound
  have hpos : 0 < |m| := abs_pos.mpr hm0
  have hHNonneg : (0 : ℤ) ≤ H := by positivity
  have hMBound : 0 ≤ max |p.1| |p.2| := (abs_nonneg _).trans (le_max_left _ _)
  have h1 : |m| * |m| ≤ ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) :=
    mul_le_mul hbound hbound hpos.le (hpos.le.trans hbound)
  have h2 : ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) =
      (n + 1) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) := by
    rw [mul_comm 2 n, pow_mul]; ring
  have h3 : (n + 1 : ℤ) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) ≤
      (n + 1) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := by
    gcongr
  have hAux : |m| ≤ (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc |m| * |m| ≤ (n + 1 : ℤ) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := h1.trans (h2 ▸ h3)
      _ = (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) * |m| := by push_cast; ring
  exact absurd hm (not_lt.mpr hAux)

private lemma thue_encard_le_of_bounded_value {G : ℕ → ℕ} (hsum : smallThueSolutionBoundWith G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : IsSquarefreeBinaryForm n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) (hm : m ≠ 0)
    (K : ℕ) (hK : |m| ≤ K) :
    {p : ℤ × ℤ | homogeneousEval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤
      ((G (n + 1) + (2 * (G (n + 1) * H ^ G (n + 1) * K) + 1) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = G (n + 1) * H ^ G (n + 1) * K := ⟨_, rfl⟩
  rw [← hB]
  set S := {p : ℤ × ℤ | homogeneousEval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  set T := {p : ℤ × ℤ | (B : ℤ) < max |p.1| |p.2|}
  have hEstimate4 : (S ∩ T).encard ≤ G (n + 1) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp, hUpper⟩ := hsum n hn 1 φ H m _ hsq hH hm (fun p hp => hp.1) hlt
    rw [pow_one] at hUpper
    have hle : (G (n + 1) : ℤ) * H ^ G (n + 1) * |m| ≤ B := by
      rw [hB]
      push_cast
      gcongr
    exact absurd hp.2 (not_lt.mpr (hUpper.trans hle))
  have hsub : S \ T ⊆ ((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ ⟨-, hb⟩
    simp only [T, Set.mem_ofPred_eq, not_lt, max_le_iff, abs_le] at hb
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    exact hb
  have hcard : (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B).card = (2 * B + 1) ^ 2 := by
    have h : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [Finset.card_product, Int.card_Icc, h, Int.toNat_natCast, sq]
  have hdiff : (S \ T).encard ≤ ((2 * B + 1) ^ 2 : ℕ) := by
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
  rw [← Set.encard_sdiff_add_encard_inter S T, add_comm]
  push_cast at hdiff ⊢
  exact add_le_add hEstimate4 hdiff

private lemma growth_iterate_bounds_of_le {G : ℕ → ℕ} (hG : Good G) {n b : ℕ} (hn : n ≤ b) :
    2 * n + 2 ≤ G^[2] b ∧ G (n + 1) ≤ G^[2] b ∧ G (n + 2 * n) ≤ G^[3] b ∧
      (n + 1) ^ 2 * G (n + 2 * n) ≤ G^[4] b ∧ G (n + 2 * n) + 2 ≤ G^[4] b := by
  have h0 : n ≤ G^[0] b := hn
  have h2 : 2 ≤ G^[1] b := (Nat.le_add_left 2 b).trans (hG.add_two_le_growth b)
  have hn1 : n + 1 ≤ G^[1] b := (Nat.add_le_add_right hn 1).trans (hG.add_le_iterate 1 b)
  have h2n : 2 * n ≤ G^[1] b := (by omega : 2 * n ≤ n + n).trans (hG.val_add_le h0 h0)
  have hTriple5 : n + 2 * n ≤ G^[2] b := hG.val_add_le (hG.up h0 (by norm_num)) h2n
  have hsq : (n + 1) ^ 2 ≤ G^[2] b := hG.twice_pow_le hn1 h2
  have hN : G (n + 2 * n) ≤ G^[3] b := hG.growth_le_step hTriple5
  exact ⟨hG.val_add_le h2n h2, hG.growth_le_step hn1, hN, hG.val_prod_le_add (hG.up hsq (by norm_num)) hN,
    hG.val_add_le hN (hG.up h2 (by norm_num))⟩

theorem lifted_thue_bounds_of_small_solution : LiftedPrimitiveThueBounds := by
  intro G G' hGG' hsum n hn φ H m hsq hH
  have hG := hGG'.1
  constructor
  ·
    obtain ⟨h2n, hN1, hN, hSqrtComparison, hN2⟩ := growth_iterate_bounds_of_le hG (Nat.le_add_right n H)
    have hErrorBound : H ≤ G^[0] (n + H) := Nat.le_add_left H n
    have h2 : 2 ≤ G^[1] (n + H) := (Nat.le_add_left 2 _).trans (hG.add_two_le_growth _)
    have hPowIterateLe : H ^ G (n + 1) ≤ G^[3] (n + H) := hG.twice_pow_le (hG.up hErrorBound (by norm_num)) hN1
    have hHN : H ^ (G (n + 2 * n) + 2) ≤ G^[5] (n + H) := hG.twice_pow_le (hG.up hErrorBound (by norm_num)) hN2
    have hK : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G^[6] (n + H) :=
      hG.val_prod_le_add (hG.up hSqrtComparison (by norm_num)) hHN
    have hA : G (n + 1) * H ^ G (n + 1) ≤ G^[4] (n + H) := hG.val_prod_le_add (hG.up hN1 (by norm_num)) hPowIterateLe
    have hB : G (n + 1) * H ^ G (n + 1) * ((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2)) ≤
        G^[7] (n + H) := hG.val_prod_le_add (hG.up hA (by norm_num)) hK
    have h2B := hG.val_prod_le_add (hG.up h2 (by norm_num)) hB
    have hAddBound6 := hG.val_add_le h2B (hG.up ((by norm_num : 1 ≤ 2).trans h2) (by norm_num))
    have hPowBound27 := hG.twice_pow_le hAddBound6 (hG.up h2 (by norm_num))
    have hDegree := hG.val_add_le (hG.up hN1 (by norm_num)) hPowBound27
    rcases eq_or_ne m 0 with rfl | hm0
    · exact (primitive_zero_encard_le n φ hsq).trans (by exact_mod_cast hGG'.le h2n (by norm_num))
    by_cases hPowLe : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|
    · exact (thue_encard_le_of_large_value hsum hn hsq hH hPowLe).trans (by exact_mod_cast hGG'.le hN (by norm_num))
    · rw [not_lt] at hPowLe
      exact (thue_encard_le_of_bounded_value hsum hn hsq hH hm0 _ hPowLe).trans (by exact_mod_cast hGG'.le hDegree (by norm_num))
  ·
    intro hPowLe
    obtain ⟨-, -, hN, hSqrtComparison, hN2⟩ := growth_iterate_bounds_of_le hG (le_refl n)
    have hle : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G' n * H ^ G' n := by
      rcases Nat.eq_zero_or_pos H with rfl | hPositive
      · simp
      · exact Nat.mul_le_mul (hGG'.le hSqrtComparison (by norm_num)) (Nat.pow_le_pow_right hPositive (hGG'.le hN2 (by norm_num)))
    have hlt : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m| :=
      lt_of_le_of_lt (by exact_mod_cast hle) hPowLe
    exact (thue_encard_le_of_large_value hsum hn hsq hH hlt).trans (by exact_mod_cast hGG'.le hN (by norm_num))

end ArithmeticResults.Integral
