/- Reading edition
Combines an irrational sample point, auxiliary form hypotheses and explicit height
estimates to derive the stated bound for m² points when m ≥ 10200.
-/

module

public import P.Consequences.C.CrossRatioSmallHeightCover
public import P.Consequences.N.NormalizedNumberFieldHeights

@[expose] public section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Module Real StatementData ArithmeticResults.QuadraticModelGenusFormula ArithmeticResults.ConjugateSquareBounds

private lemma exists_irrational_sample {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}
    {S : Set K} {B M : ℕ} (hB : B < M) (hS : BoundedBilinearIntersections σ S B) {e : Fin M → K}
    (he : Function.Injective e) (hEraseSumLe : ∀ i, e i ∈ S) : ∃ i, ∀ q : ℚ, e i ≠ q := by
  by_contra! h
  have hmaps : Set.MapsTo e Set.univ
      {z ∈ S | 0 * z * σ z + 1 * z + (-1) * σ z + 0 = 0} := by
    intro i _
    obtain ⟨q, hq⟩ := h i
    refine ⟨hEraseSumLe i, ?_⟩
    rw [hq, map_ratCast]
    ring
  have hle := (Set.encard_le_encard_of_injOn hmaps he.injOn).trans
    (hS 0 1 (-1) 0 (by simp))
  simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_le] at hle
  omega

private lemma scaled_height_le_one_over_136 {h J M T r r' D : ℝ} (hh : 0 ≤ h) (hIndexJ : 1 ≤ J) (hr : r ≤ M * J)
    (hr' : r' ≤ M * J) (hD : D ≤ 10 * J) (hM : 0 ≤ M) (hT : 136 * (2 * M + 10) ≤ T) :
    1 / T * (h + r + r' + D) ≤ (h + J) / 136 := by
  have hTPos : 0 < T := by linarith
  rw [one_div_mul_eq_div, div_le_div_iff₀ hTPos (by norm_num)]
  nlinarith

private lemma normalized_error_le_height_add_one {m h J s : ℝ} (hm : 10200 ≤ m) (hh : 0 ≤ h) (hIndexJ : 0 ≤ J)
    (hs : s ≤ 12 * (2 * m) * (h + J) + (4 * (2 * m) + 1) + h) :
    3 * s / m ^ 2 ≤ (h + J) / 136 + 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (add_nonneg hh hIndexJ)]

theorem quadratic_sample_bound_of_auxiliary : SmallHeightCoverReduction := by
  intro hDomain hSimple hIntegralZero hDiscr B m t R C hB hm hInnerEq hSum K _ _ σ S e J hK hS hFew he hEraseSumLe
    hIndexJ heJBound
  obtain ⟨P, hP0, hPdeg, hPe, hPBound⟩ :=
    hDomain (2 * m) (m ^ 2) (by nlinarith) K σ e J hK (by linarith) heJBound
  refine ⟨P, hP0, hPdeg, ?_⟩
  by_contra hX
  rw [not_le] at hX
  have hSigmaE : DistinctNonzeroRoots (σ ∘ e) := ⟨σ.injective.comp he.1, fun a => by simpa using he.2 a⟩
  obtain ⟨x, ⟨hxS, hPx, hx⟩, hxe, hXBound⟩ := hSum K e (σ ∘ e) _ hK he hSigmaE hX
  refine hx ⟨hxe, ?_⟩
  obtain ⟨i, hi⟩ := exists_irrational_sample hB hFew he.1 hEraseSumLe
  have hRootSumLe : rootHeightSum e ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    calc rootHeightSum e ≤ ∑ _a : Fin (m ^ 2), J := Finset.sum_le_sum fun a _ => heJBound a
      _ = ((m ^ 2 : ℕ) : ℝ) * J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSigmaRootSumLe : rootHeightSum (σ ∘ e) ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    simpa [rootHeightSum, ht_algEquiv] using hRootSumLe
  have hsq (i : Fin (m ^ 2)) : IsSquare ((x - e i) * σ (x - e i)) := by
    obtain ⟨q, hq⟩ := hS x hxS (e i) (hEraseSumLe i)
    exact ⟨q, by rw [hq, sq]⟩
  obtain ⟨a, b, c, hab, hac, hbc, hABC⟩ :=
    hIntegralZero K (m ^ 2) e (σ ∘ e) x (by have := Nat.le_self_pow two_ne_zero m; omega) he hxe
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  have hhx := ht_nonneg x
  have hdisc : log |(discr K : ℝ)| ≤ 10 * J := by linarith [hDiscr K (e i) hK hi, heJBound i]
  have hT : 136 * (2 * ((m ^ 2 : ℕ) : ℝ) + 10) ≤ (t : ℝ) + 1 := by exact_mod_cast hInnerEq
  have hHeightBound := scaled_height_le_one_over_136 hhx hIndexJ hRootSumLe hSigmaRootSumLe hdisc (Nat.cast_nonneg _) hT
  have hPairBound : simpleDifferenceMass e (σ ∘ e) x ≤
      12 * (2 * (m : ℝ)) * (ht x + J) + (4 * (2 * m) + 1) + ht x := by
    have hP := hPBound x
    push_cast at hP
    linarith [hSimple K σ (m ^ 2) e x P hsq hPe hPx]
  have hEstimateAux13 := normalized_error_le_height_add_one (by exact_mod_cast hm) hhx (by linarith) hPairBound
  push_cast at hABC hHeightBound ⊢
  linarith [Real.log_two_lt_d9]

end ArithmeticResults.HyperellipticHeights
