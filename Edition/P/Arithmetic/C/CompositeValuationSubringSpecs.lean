/- Reading edition
Characterizes membership, maximal ideals, lying-over behavior, and absence of residually
transcendental elements for both branch composite valuation subrings and place composite
valuation subrings above a base valuation subring.
-/

import P.Arithmetic.C.CompositeValuationsAndResidues

noncomputable section
namespace ArithmeticCore.Pipeline.ComponentValuations
open IsLocalRing Polynomial coordinateData.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem valuation_subring_of_set_eq {S : Set L} {U : ValuationSubring L} (h : (U : Set L) = S) : valuationSubringOfSet S = U := by
  have e : ∃ U : ValuationSubring L, (U : Set L) = S := ⟨U, h⟩
  rw [valuationSubringOfSet, dif_pos e]; exact SetLike.coe_injective (e.choose_spec.trans h.symm)

theorem exists_branch_valuation_subring (b : GoodReductionData L W) : ∃ U : ValuationSubring L, b.ring = U ∧ ∀ x,
    (x ∈ U ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) ≤ 1) ∧
      (U.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) < 1) := by
  obtain ⟨V, P⟩ := b
  obtain ⟨U, hU⟩ := exists_valuationSubring_comap V.V (residue V.V) (fun a ha => by
      rw [← V.reduce_coe4, V.reduce_eq_zero_iff2 a.2, val_lt_one_iff_inv_not_mem]; exact ⟨a.2, .inr ha⟩) P.1
  have hm : ∀ x, (x ∈ U ↔ x ∈ V.V ∧ P.1 (V.reduce2 x) ≤ 1) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.reduce_of_mem3 h]⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [V.reduce_of_mem3 h] at h'⟩⟩
  refine ⟨U, valuation_subring_of_set_eq (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.reduce_of_mem3 h]⟩,
    fun ⟨h, h'⟩ => ⟨h, by rwa [V.reduce_of_mem3 h] at h'⟩⟩

theorem branch_ring_above_and_spec [IsAlgClosed (ResidueField W)] (b : GoodReductionData L W) [hasGraphSizeBound (ResidueField W) b.1.residueField4] :
    LiesOver3 W b.ring ∧ ∀ x, ¬ HasTranscendentalResidue K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) < 1) := by
  obtain ⟨U, hb, hU⟩ := exists_branch_valuation_subring b
  rw [hb]
  refine ⟨fun a => ⟨fun h => (b.1.above a).1 ((hU _).1.1 h).1, fun h => ?_⟩,
    fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · lift a to W using h
    refine (hU _).1.2 ⟨(b.1.above a).2 a.2, ?_⟩
    rw [b.1.reduce_algebraMap3]; exact valuation_constant_le_one b.2 _
  · obtain ⟨hxV, hxP⟩ := (hU x).1.1 hx
    obtain ⟨a, ha⟩ := residue_surjective (b.2.ev (b.1.reduce2 x))
    have haMemV := (b.1.above a).2 a.2
    have hlt : U.valuation (x - algebraMap K L a) < 1 := by
      refine (hU _).2.2 ⟨sub_mem hxV haMemV, ?_⟩
      rw [b.1.reduce_sub5 hxV haMemV, b.1.reduce_algebraMap3, ha]; exact b.2.valuation_sub_ev_lt_one hxP
    exact absurd (hm a) (not_le.2 hlt)

theorem exists_place_composite_valuation [IsAlgClosed K] [hasGraphSizeBound K L] (Q : Place2 K L) : ∃ U : ValuationSubring L, compositeValuationSubring W Q = U ∧ ∀ x,
    (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
      (U.valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨φ, hφ⟩ := Q.exists_residue_ring_hom
  obtain ⟨U, hU⟩ := exists_valuationSubring_comap Q.1.valuationSubring φ (fun a ha => by
      rw [hφ, Q.ev_eq_zero_iff_lt_one ((Valuation.mem_valuationSubring_iff _ _).1 a.2)]
      have h1 : 1 < Q.1 (a : L)⁻¹ := not_le.1 fun h => ha ((Valuation.mem_valuationSubring_iff _ _).2 h)
      rw [map_inv₀] at h1
      rcases eq_or_ne (Q.1 a) 0 with h0 | h0
      · rw [h0]; exact zero_lt_one
      · exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 h1) W.valuation
  have hm : ∀ x, (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff] at h'⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff]⟩⟩
  refine ⟨U, valuation_subring_of_set_eq (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ] at h'⟩, fun ⟨h, h'⟩ => ⟨h, by rwa [hφ]⟩⟩

theorem place_composite_above_and_spec [IsAlgClosed K] [hasGraphSizeBound K L] (Q : Place2 K L) : LiesOver3 W (compositeValuationSubring W Q) ∧ ∀ x, ¬ HasTranscendentalResidue K (compositeValuationSubring W Q) x ∧
    (x ∈ compositeValuationSubring W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((compositeValuationSubring W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨U, hs, hU⟩ := exists_place_composite_valuation (W := W) Q
  rw [hs]
  refine ⟨fun a => ?_, fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · rw [(hU _).1, Q.ev_eq_of_residue (f := algebraMap K L a) (a := a) (by simp)]
    exact ⟨fun h => h.2, fun h => ⟨valuation_constant_le_one Q a, h⟩⟩
  · obtain ⟨hxQ, -⟩ := (hU x).1.1 hx
    have hlt : U.valuation (x - algebraMap K L (Q.ev x)) < 1 := by
      refine (hU _).2.2 ⟨(Q.valuation_sub_ev_lt_one hxQ).le, ?_⟩
      rw [(Q.ev_eq_zero_iff_lt_one (Q.valuation_sub_ev_lt_one hxQ).le).2 (Q.valuation_sub_ev_lt_one hxQ), map_zero]; exact zero_lt_one
    exact absurd (hm _) (not_le.2 hlt)

end ArithmeticCore.Pipeline.ComponentValuations
