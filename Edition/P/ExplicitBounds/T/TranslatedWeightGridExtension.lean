/- Reading edition
Proves monotonicity under congruent changes of translation points and extends translated
weight bounds from a finite integer grid to arbitrary integer inputs with a threshold
loss.
-/

import P.ExplicitBounds.P.PrimeDefectBoundStatements
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import Q.AdditionalResults.U.UniformVanishingPolynomialBound
import P.CoordinateModels.R.RenamingIntoFiltrationModel
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds

section

noncomputable section
namespace ArithBounds.PrimeDefectBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Index
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

private theorem indicatorWeight_mono {T T' : Finset ι} (h : T ⊆ T') (l : ι) : indicatorWeight2 T l ≤ indicatorWeight2 T' l := by
  unfold indicatorWeight2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
private theorem translatedWeightAbove_mono_weights {dep : ι → ℕ} {y : CoordinateFamily p ι K} {ω ω' : ι → ℝ}
    (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} : translatedWeightAbove dep K y ω θ ≤ translatedWeightAbove dep K y ω' θ :=
  fun _ hQ => mem_weight_gt_iff.2 fun a ha => (mem_weight_gt_iff.1 hQ a ha).trans_le (indexWeight_mono h a)

end Index

theorem translated_weight_congruence : TranslatedWeightCongruence := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [vanishing_eq_of_truncate_eq fun l hl => truncate_integer_family_of_mod_eq (h l ?_)]
  · exact translatedWeightAbove_mono_weights (indicatorWeight_mono hT)
  · by_contra h'
    exact hl (by simp [indicatorWeight2, h'])

section Span
open WittAuxiliary
open scoped Polynomial

private theorem exists_bounded_vanishing_polynomial (l M : ℕ) {σ α k : Type} [Field k] [Infinite k]
    {w rk : σ → ℕ} {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]} (hT : IsEigen w rk T)
    (P : MvPolynomial σ k) (N s : ℕ) (hP : P ≠ 0) (hl : P ∈ supported k {v | rk v < l})
    (hN : WeightedDegeneration w N P) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ H : MvPolynomial σ k, H ≠ 0 ∧ WeightedDegeneration w (ArithmeticCore.ConstantTuple2.recursiveBound l M) H ∧
      ∀ τ, IsSplitGadget rk τ → CompatibleOppositePairs T τ → WeightedOrderAtLeast w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M P N s with
  | zero =>
    refine ⟨1, one_ne_zero, show WeightedDegeneration w 0 1 by simpa using WeightedDegeneration.C (w := w) 0 (1 : k), ?_⟩
    intro τ _ _ h
    rw [show ({v | rk v < 0} : Set σ) = ∅ by simp, supported_empty, Algebra.mem_bot] at hl
    obtain ⟨c, rfl⟩ := hl
    rw [AlgHom.commutes] at h
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    have := h 0 (by simp [mem_support_iff, hc])
    simp at this
    omega
  | succ l ih =>
    obtain ⟨H, U, P₁, r, hH, hSplitBound3, hSplitU, hSplitP, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hSplitU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; exact hP (by simpa using hSplitU)
    have hN₁ := hN.of_dvd3 hP hd
    have hl₁ := supported_of_dvd hl hP hd
    obtain ⟨Q, hPQ, hQN, hQl, hQ⟩ := exists_rel_prime_companion (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, hRadius, hRatio, hs'', hMCast, hDet3⟩ :=
      elim hT.weight_pos2 hT.rank_injective hP₁ hPQ hl₁ hQl hN₁ hQN (by omega) hM'
    obtain ⟨H', hReducedH, hReducedEigen, hReducedDet⟩ := ih _ R N' s' hR hRadius hRatio hs'' hMCast
    refine ⟨H * H', mul_ne_zero hH hReducedH, hSplitBound3.mul hReducedEigen, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSplitP
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hSplitU, map_mul] at h
      have h₁ := h.of_const_mul_error hU
      rw [hReducedDet τ ht hc (hDet3 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end Span

private theorem eq_zero_of_witt_box_weight_bounds (d n M p : ℕ) [Fact p.Prime] (hp :
    ArithmeticCore.ConstantTuple2.dimensionDepthBound d n M < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoordPolynomial K fun _ : Fin d => n)
    (hθ : 0 < θ) (hN : N ≤ M * θ) (hQ : Q ∈ weightAtMost p _ K 1 N)
    (hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ ArithmeticCore.ConstantTuple2.dimensionDepthBound d n M) →
      Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) : Q = 0 := by
  by_contra hNeZero15
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hFloorNLeMulFloorSucc : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    calc N * ((p : ℝ) ^ n / p) ≤ M * (θ * ((p : ℝ) ^ n / p)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN hq
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg M)
  obtain ⟨H, hH, hSplitBound3, hDet⟩ := exists_bounded_vanishing_polynomial (n * d) M (WittAuxiliary.shift_isEigen (p := p) (n := d)
    (k := K)) (rename FiltrationTransfer.evalCoeffs Q) _ _
    (fun h => hNeZero15 (rename_injective FiltrationTransfer.evalCoeffs FiltrationTransfer.coordEmbed_injective (by simpa using h)))
    (FiltrationTransfer.rename_supported_low Q) (FiltrationTransfer.weightAtMost_rename_degeneration hQ)
        (Nat.succ_pos _) hFloorNLeMulFloorSucc
  obtain ⟨H₀, rfl, hIndexWeightEq⟩ := WittAuxiliary.ZeroSlotReduction.exists_zero_slot_poly_of_degree_lt hp hSplitBound3
  refine hH ?_
  rw [FiltrationTransfer.eq_zero_of_eval_box_eq_zero hp hIndexWeightEq fun ω h => ?_, map_zero]
  have h2 := hDet (WittAuxiliary.trans (integerWittPoint p K ω)) (WittAuxiliary.trans_isSplitGadget _)
      (WittAuxiliary.trans_compatible_shift _) (by
    rw [FiltrationTransfer.translate_rename_comm]
    exact FiltrationTransfer.weightAbove_rename hθ (hω ω h))
  rw [WittAuxiliary.constantCoeff_trans, WittAuxiliary.ev, aeval_rename] at h2
  simpa [Function.comp_def, integerWittPoint_coeff_zero, aeval_eq_eval] using h2

theorem polynomial_evaluation_grid_extension : FiltrationTransfer := by
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn hM2 hθ hN hQ hω z
  refine mem_vanishing_iff_ev_diff_eq_zero.2 fun I hI => ?_
  have hIndexWeightEq : D p K I Q ∈ weightAtMost p dep K 1 N := mem_weightAtMost_iff.2 fun a ha =>
    (mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hQ) a ha).trans (sub_le_self _ (indexWeight_nonneg (fun _ => zero_le_one) I))
  have hind (ω : Fin d → ℤ) (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ ArithmeticCore.ConstantTuple2.dimensionDepthBound d n M) :
      D p K I Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) 1 θ := mem_weight_gt_iff.2 fun a ha => by
    have h1 := mem_weight_gt_iff.1 (diff_mem_vanishing_space I (hω ω h)) a ha
    have h2 : indexWeight p (indicatorWeight2 T) a ≤ indexWeight p 1 a :=
      indexWeight_mono (fun l => by unfold indicatorWeight2; split_ifs <;> simp) a
    linarith
  have h0 := eq_zero_of_witt_box_weight_bounds d n M p hp K _ θ _ hθ hN (FiltrationTransfer.substitution_weightAtMost
      hn hM2 hIndexWeightEq)
    fun ω h => FiltrationTransfer.substitution_translatedWeightAbove hn ω (hind ω h)
  rw [← FiltrationTransfer.ev_substitution_integer hn z, h0, map_zero]

end ArithBounds.PrimeDefectBounds
