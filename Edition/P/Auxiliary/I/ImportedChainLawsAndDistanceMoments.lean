/- Reading edition
Constructs a measure representing shift overlaps of two imported chains and uses its
moments to derive distance formulas, shift identities and bounds.
-/

module

public import P.Auxiliary.S.ShiftOverlapChainDistance
import P.Auxiliary.C.ConvexPositivePartRepresentation

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory
namespace ImportedChain
open ValuedLattice ShiftValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

structure IsLaw2 (F G : ImportedChain L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.volume3 - G.volume3
  pairing_eq_of_comparable : ∀ r, shiftOverlap F G r = ∫ a, max (a - r) 0 ∂μ

theorem exists_law (F G : ImportedChain L) : ∃ μ, IsLaw2 F G μ := by
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    PositivePartMoments.exists_measure_of_convex_asymptotics (convexOn_growth F G) (tendsto_shiftOverlap_atTop F G)
        (tendsto_shiftOverlap_atBot F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩

namespace IsLaw2
variable {F G : ImportedChain L} {μ : Measure ℝ} (h : IsLaw2 F G μ)
include h

theorem isFiniteMeasure2 : IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩

theorem real_univ_eq_rank : μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal rank_nonneg2]

theorem reverse_overlap_eq_integral (r : ℝ) : shiftOverlap G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.isFiniteMeasure2
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin : Integrable (fun a => a + r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (PositivePartMoments.integrable_pos_part_sub h.integrable _) lin, ← h.pairing_eq_of_comparable,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.real_univ_eq_rank, shiftOverlap_neg, smul_eq_mul]
  ring

theorem shift_sq_integrable_and_dist_eq (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ chainDist (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.isFiniteMeasure2
  have e₁ : ∀ r, shiftOverlap (F.shift s) G r = ∫ a, max (a + s - r) 0 ∂μ := fun r => by
    have : shiftOverlap (F.shift s) G r = shiftOverlap F G (r - s) := by
      rw [shiftOverlap, shiftOverlap, ← rel_shift_shift s F.pt, ← shift_add, add_sub_cancel, shift_pt]
    simp only [this, h.pairing_eq_of_comparable, sub_sub_eq_add_sub]
  have e₂ : ∀ r, shiftOverlap G (F.shift s) r = ∫ a, max (-(a + s) - r) 0 ∂μ := fun r => by
    have : shiftOverlap G (F.shift s) r = shiftOverlap G F (s + r) := by rw [shiftOverlap, shiftOverlap, shift_pt, ← shift_add, add_comm]
    simp only [this, h.reverse_overlap_eq_integral, neg_add', sub_sub]
  have key := PositivePartMoments.integral_sq_eq_twice_pos_parts (X := fun a => a + s) (by fun_prop)
      (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [chainDist_sq_eq_integral]
  exact (key ((integrableOn_shiftOverlap _ _).add (integrableOn_shiftOverlap _ _))).imp_right .symm

theorem integrable_sq2 : Integrable (fun a => a ^ 2) μ := by simpa only [add_zero] using (h.shift_sq_integrable_and_dist_eq 0).1

theorem chainDist_sq_eq_integral : chainDist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have zero : F.shift 0 = F := ImportedChain.ext (shift_zero2 _)
  simpa only [add_zero, zero] using (h.shift_sq_integrable_and_dist_eq 0).2

end IsLaw2

theorem chainDist_shift_sq (s : ℝ) (F G : ImportedChain L) :
    chainDist (F.shift s) G ^ 2 = chainDist F G ^ 2 + 2 * s * (F.volume3 - G.volume3) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := exists_law F G
  have := h.isFiniteMeasure2
  have e : (fun a : ℝ => (a + s) ^ 2) = fun a => a ^ 2 + 2 * s * a + s ^ 2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2 * s)
  have hIntegrable : Integrable (fun a => a ^ 2 + 2 * s * a) μ := h.integrable_sq2.add lin
  rw [(h.shift_sq_integrable_and_dist_eq s).2, e, integral_add hIntegrable (integrable_const _), integral_add h.integrable_sq2 lin,
    integral_const_mul, integral_const, h.mean, h.real_univ_eq_rank, h.chainDist_sq_eq_integral, smul_eq_mul, mul_comm (rank L)]

theorem dist_pt_le_sqrt_rank_mul_chainDist (F G : ImportedChain L) : dist2 F.pt G.pt ≤ √(rank L) * chainDist F G := by
  obtain ⟨μ, h⟩ := exists_law F G
  have := h.isFiniteMeasure2
  have e : dist2 F.pt G.pt = ∫ a, |a| ∂μ := by
    have : dist2 F.pt G.pt = shiftOverlap F G 0 + shiftOverlap G F 0 := by simp only [shiftOverlap, shift_zero2, valDist_eq_rel_add_rel]
    rw [this, h.pairing_eq_of_comparable, h.reverse_overlap_eq_integral,
        ← integral_add (PositivePartMoments.integrable_pos_part_sub h.integrable 0)
      (PositivePartMoments.integrable_pos_part_sub (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := PositivePartMoments.integral_abs_le_sqrt_mul_sqrt h.integrable h.integrable_sq2
  rwa [← e, h.real_univ_eq_rank, ← h.chainDist_sq_eq_integral, Real.sqrt_sq (chainDist_nonneg F G)] at cs

theorem chainDist_le_of_overlaps_zero {F G : ImportedChain L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : shiftOverlap F G δ =
    0) (h₂ : shiftOverlap G F δ = 0) :
    chainDist F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := exists_law F G
  have := h.isFiniteMeasure2
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (PositivePartMoments.integrable_pos_part_sub h.integrable δ)).1 ((h.pairing_eq_of_comparable δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (PositivePartMoments.integrable_pos_part_sub (X := fun a =>
        -a) h.integrable.neg δ)).1 ((h.reverse_overlap_eq_integral δ).symm.trans h₂)
  have bound : ∫ a, a ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ := by
    refine integral_mono_ae h.integrable_sq2 (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up : a - δ ≤ 0 := max_eq_right_iff.1 up
    have down : -a - δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.real_univ_eq_rank, ← h.chainDist_sq_eq_integral, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt rank_nonneg2, mul_comm]

end ImportedChain
end AuxiliaryTheory
