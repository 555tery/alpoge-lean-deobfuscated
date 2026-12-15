/- Reading edition
Constructs nonzero auxiliary polynomials of controlled degenerate degree annihilating
split gadgets, and deduces that weight-bounded polynomials vanishing in translated
filtrations at all small integer points must be zero.
-/

import P.Arithmetic.W.WittGridExtensionAndRecursiveBounds
import Q.AdditionalResults.U.UniformVanishingPolynomialBound
import P.CoordinateModels.R.RenamingIntoFiltrationModel
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2

section FiltrationBounds2
open WittAuxiliary MvPolynomial
open scoped Polynomial

theorem exists_degeneration_annihilator (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, IsEigen w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → WeightedDegeneration w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ WeightedDegeneration w (recursiveBound l M) H ∧
        ∀ τ, IsSplitGadget rk τ → CompatibleOppositePairs T τ → WeightedOrderAtLeast w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [recursiveBound] using WeightedDegeneration.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H, U, P₁, r, hH, hSplitSpec2, hSplitU, hSplitP, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hSplitU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hSplitU; exact hP hSplitU
    have hN₁ := hN.of_dvd3 hP hd
    have hl₁ := supported_of_dvd hl hP hd
    obtain ⟨Q, hPQ, hQN, hQl, hQ⟩ := exists_rel_prime_companion (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, hRadius, hRatio, hs'', hMCast, hDet⟩ :=
      elim hT.weight_pos2 hT.rank_injective hP₁ hPQ hl₁ hQl hN₁ hQN hs' hM'
    obtain ⟨H', hHBound, hHSpec2, hHRest⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR hRadius hRatio hs'' hMCast
    refine ⟨H * H', mul_ne_zero hH hHBound, ?_, fun τ ht hc h => ?_⟩
    · show WeightedDegeneration w (2 * M + recursiveBound l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact hSplitSpec2.mul hHSpec2
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSplitP
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hSplitU, map_mul] at h
      have h₁ := h.of_const_mul_error hU
      rw [hHRest τ ht hc (hDet τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end FiltrationBounds2

section AuxiliaryTheoryLemmas
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

theorem eq_zero_of_vanishing_on_small_points (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], dimensionDepthBound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoordPolynomial K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weightAtMost p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ dimensionDepthBound d n M) → Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) → Q = 0 := by
  intro p _ hPLarge K _ _ _ N θ Q hθ hN hQ hω
  have hPGt : recursiveBound (n * d) M < p := hPLarge
  by_contra hNeZero15
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hFloorNLeMulFloorSucc : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hSplitSpec2, hHSpec⟩ := exists_degeneration_annihilator (n * d) M (WittAuxiliary.shift_isEigen (p := p) (n := d) (k := K)) (rename FiltrationTransfer.evalCoeffs Q) _ _
    (fun h => hNeZero15 (rename_injective FiltrationTransfer.evalCoeffs FiltrationTransfer.coordEmbed_injective (by simpa using h)))
    (FiltrationTransfer.rename_supported_low Q) (FiltrationTransfer.weightAtMost_rename_degeneration hQ) (Nat.succ_pos _) hFloorNLeMulFloorSucc
  obtain ⟨H₀, rfl, hIndexWeightEq⟩ := WittAuxiliary.ZeroSlotReduction.exists_zero_slot_poly_of_degree_lt hPGt hSplitSpec2
  refine hH ?_
  rw [FiltrationTransfer.eq_zero_of_eval_box_eq_zero hPGt hIndexWeightEq fun ω h => ?_, map_zero]
  have h2 := hHSpec (WittAuxiliary.trans (integerWittPoint p K ω)) (WittAuxiliary.trans_isSplitGadget _) (WittAuxiliary.trans_compatible_shift _) (by
    rw [FiltrationTransfer.translate_rename_comm]
    exact FiltrationTransfer.weightAbove_rename hθ (hω ω h))
  rw [WittAuxiliary.constantCoeff_trans, WittAuxiliary.ev, aeval_rename] at h2
  simpa [Function.comp_def, integerWittPoint_coeff_zero, aeval_eq_eval] using h2

theorem finiteness_statement_holds : hTwoLeC := by
  unfold hTwoLeC
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn hM2 hθ hN hQ hω z
  refine mem_vanishing_iff_ev_diff_eq_zero.2 fun I hI => ?_
  have hIndexWeightEq : D p K I Q ∈ weightAtMost p dep K 1 N := mem_weightAtMost_iff.2 fun a ha =>
    (mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hQ) a ha).trans (sub_le_self _ (indexWeight_nonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ dimensionDepthBound d n M) →
      D p K I Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => mem_weight_gt_iff.2 fun a ha => by
    have h1 := mem_weight_gt_iff.1 (diff_mem_vanishing_space I (hω ω h)) a ha
    have h2 : indexWeight p (indicatorWeight2 T) a ≤ indexWeight p 1 a := indexWeight_mono (fun l => by unfold indicatorWeight2; split_ifs <;> simp) a
    linarith
  have h0 := eq_zero_of_vanishing_on_small_points d n M p hp K _ θ _ hθ hN (FiltrationTransfer.substitution_weightAtMost hn hM2 hIndexWeightEq)
    fun ω h => FiltrationTransfer.substitution_translatedWeightAbove hn ω (hind ω h)
  rw [← FiltrationTransfer.ev_substitution_integer hn z, h0, map_zero]

end AuxiliaryTheoryLemmas

end ArithmeticCore.ConstantTuple2
