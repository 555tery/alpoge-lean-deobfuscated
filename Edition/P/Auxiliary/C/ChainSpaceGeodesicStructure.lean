/- Reading edition
Shows the space of shift-stable chains is a complete CAT(0) space, identifies geodesic
midpoints as least upper bounds of shifted meets, and proves volume varies affinely along
geodesics.
-/

module

public import P.Auxiliary.I.ImportedChainMetricAndShiftIdentities
import P.Auxiliary.S.ShiftedMeetEnvelopeConvexity
import P.Auxiliary.S.ShiftLatticeMetricCompleteness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace ImportedChain
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]
theorem filtration_box_structure : CompleteCATZeroSpace (ImportedChain L) where
  toCompleteSpace := ShiftedMeetEnvelope.completeSpace
  exists_midpoint F G := by
    obtain ⟨M, -, cn⟩ := ShiftedMeetEnvelope.exists_envelope_dist_sq_le F G (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨M, fun H => by linarith [cn H]⟩
instance : CompleteCATZeroSpace (ImportedChain L) := filtration_box_structure
theorem isLUB_geodesic_pt (F G : ImportedChain L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ShiftValuedLattice.shift (τ * s) F.pt ⊓ ShiftValuedLattice.shift (-(1 - τ) * s) G.pt)
    (CompleteCATZeroSpace.interp F G τ).pt := by
  obtain ⟨M, lub, cn⟩ := ShiftedMeetEnvelope.exists_envelope_dist_sq_le F G h
  have h₁ := cn F
  have h₂ := cn G
  rw [dist_self] at h₁ h₂
  rw [dist_comm G M, dist_comm G F] at h₂
  rwa [← CompleteCATZeroSpace.eq_geodesic_of_dist_le h (p := M) (le_of_sq_le_sq (by linarith) (mul_nonneg h.1 dist_nonneg))
    (le_of_sq_le_sq (by linarith) (mul_nonneg (sub_nonneg.2 h.2) dist_nonneg))]
theorem volume_geodesic (F G : ImportedChain L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (CompleteCATZeroSpace.interp F G τ).volume3 = (1 - τ) * F.volume3 + τ * G.volume3 := by
  by_contra ne
  set M := CompleteCATZeroSpace.interp F G τ
  set e := (1 - τ) * F.volume3 + τ * G.volume3 - M.volume3 with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := CompleteCATZeroSpace.dist_sq_interp_le F G (F.shift s) h
    rw [dist_shift_sq, dist_shift_sq, dist_shift_sq, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
theorem zeroHeight_closed_convex {c : ℝ} (ne : ∃ F : ImportedChain L, F.volume3 =
    c) : CompleteCATZeroSpace.ClosedConvexSet {F : ImportedChain L | F.volume3 = c} where
  closed := isClosed_eq continuous_volume continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [volume_geodesic F G h, hF, hG]; ring
  ne := ne
end ImportedChain

end AuxiliaryTheory
