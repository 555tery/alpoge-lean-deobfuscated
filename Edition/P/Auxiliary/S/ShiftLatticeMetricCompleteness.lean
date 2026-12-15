/- Reading edition
Transfers eventual squared distance bounds to limits in the underlying lattice through
overlap integrals and uses these bounds to establish metric completeness.
-/

module

public import P.Auxiliary.C.ChainLatticeDistanceAndShiftLimits
import P.Auxiliary.I.IntegralTailsAndShiftedGridBounds

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.ShiftedMeetEnvelope
open ImportedChain ShiftValuedLattice ValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

theorem lattice_dist_shift_shift (s : ℝ) (a b : L) : dist2 (ShiftValuedLattice.shift s a) (ShiftValuedLattice.shift s b) = dist2 a b := by
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel, rel_shift_shift, rel_shift_shift]

theorem abs_rel_sub_rel_le (a a' b b' : L) : |rel a b - rel a' b'| ≤ dist2 a a' + dist2 b b' := by
  have h₁ := rel_triangle a a' b
  have h₂ := rel_triangle a' b' b
  have h₃ := rel_triangle a' a b'
  have h₄ := rel_triangle a b b'
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel, abs_le]
  constructor <;> linarith [rel_nonneg a a', rel_nonneg a' a, rel_nonneg b b', rel_nonneg b' b]

private theorem integrable_limit_overlap_and_bound {A : ℕ → ImportedChain L} {a : L} (lim : Tendsto (fun n =>
    dist2 (A n).pt a) atTop (𝓝 0))
    (H : ImportedChain L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (ShiftValuedLattice.shift r a) + rel a (ShiftValuedLattice.shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (ShiftValuedLattice.shift r a) + rel a (ShiftValuedLattice.shift r H.pt)) ≤ c / 2 := by
  refine integrable_limit_of_integral_le (f := fun n r => shiftOverlap H (A n) r + shiftOverlap (A n) H r)
    (fun n => (integrableOn_pair ..).add (integrableOn_pair ..))
    (fun n r => add_nonneg (shiftOverlap_nonneg ..) (shiftOverlap_nonneg ..)) (fun r => Tendsto.add ?_ ?_)
    (hc.mono fun n hn => by rw [dist_sq_eq_integral_shiftOverlap] at hn; linarith)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, shiftOverlap, valDist_self, zero_add, lattice_dist_shift_shift] using
      abs_rel_sub_rel_le H.pt H.pt (ShiftValuedLattice.shift r (A n).pt) (ShiftValuedLattice.shift r a)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, shiftOverlap, valDist_self, add_zero] using
      abs_rel_sub_rel_le (A n).pt a (ShiftValuedLattice.shift r H.pt) (ShiftValuedLattice.shift r H.pt)

theorem dist_sq_le_of_tendsto_pt {A : ℕ → ImportedChain L} {B : ImportedChain L} (lim : Tendsto (fun n =>
    dist2 (A n).pt B.pt) atTop (𝓝 0))
    (H : ImportedChain L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  have := (integrable_limit_overlap_and_bound lim H hc).2
  rw [dist_sq_eq_integral_shiftOverlap]
  simp only [shiftOverlap]
  linarith

theorem exists_pt_of_bounded_tendsto {A : ℕ → ImportedChain L} {a : L} (lim : Tendsto (fun n => dist2 (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : ImportedChain L, B.pt = a := by
  have chain : ∀ s, 0 ≤ s → a ≤ ShiftValuedLattice.shift s a := fun s hs =>
    le_of_tendsto_of_le (b := fun n => ShiftValuedLattice.shift s (A n).pt) lim (by simpa only [lattice_dist_shift_shift] using lim)
      (Eventually.of_forall fun n => (A n).chain s hs)
  have int := (integrable_limit_overlap_and_bound lim o hc).1
  exact ⟨⟨a, chain, integrableOn_rel_shift_of_le _ baseLeShift int fun r => le_add_of_nonneg_left (rel_nonneg ..),
    integrableOn_rel_shift_of_le _ chain int fun r => le_add_of_nonneg_right (rel_nonneg ..)⟩, rfl⟩

theorem completeSpace : CompleteSpace (ImportedChain L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  have hCauchy := Metric.cauchySeq_iff.1 hA
  obtain ⟨a, lim⟩ := exists_limit_of_cauchy (fun n => (A n).pt) fun ε hε => by
    have pos : 0 < √(rank L) + 1 := by positivity
    obtain ⟨k, hk⟩ := hCauchy (ε / (√(rank L) + 1)) (div_pos hε pos)
    refine ⟨k, fun m hm n hn => (dist_map_le ..).trans_lt ?_⟩
    have := (lt_div_iff₀ pos).1 (hk m hm n hn)
    linarith [dist_nonneg (x := A m) (y := A n)]
  obtain ⟨R, -, hR⟩ := hA.isBounded_range.subset_closedBall_lt 0 o
  obtain ⟨B, rfl⟩ := exists_pt_of_bounded_tendsto lim (c := R ^ 2) (Eventually.of_forall fun n =>
    pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.1 (hR (mem_range_self n))) 2)
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := hCauchy (ε / 2) (half_pos hε)
  refine ⟨k, fun n hn => ?_⟩
  have := dist_sq_le_of_tendsto_pt lim (A n) (c := (ε / 2) ^ 2) ((eventually_ge_atTop k).mono fun m hm =>
    pow_le_pow_left₀ dist_nonneg (hk n hn m hm).le 2)
  exact (le_of_sq_le_sq (by simpa using this) (half_pos hε).le).trans_lt (half_lt_self hε)

end AuxiliaryTheory.ShiftedMeetEnvelope
