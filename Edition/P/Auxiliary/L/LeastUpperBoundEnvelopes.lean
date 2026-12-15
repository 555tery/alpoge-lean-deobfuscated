/- Reading edition
Defines envelopes as least upper bounds of shifted lifts of a step function, proving
existence, volume as an integral, monotonicity, shift and join rules, and metric
comparisons with step functions.
-/

module

public import P.Auxiliary.A.AsymptoticHeightOfClosedSubsystems
public import P.Auxiliary.B.BoundedStepFiltrationsIntegrals

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace Filtration2
namespace Closed2

structure PureLift (T : Closed2) (𝔏 : Type) [CompleteValuedLattice 𝔏] where
  mass_eq_one : mass2 𝔏 = 1
  placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit
  pure : ∀ S, T.isIntegralSaturated (placeImage S)
  valFrobenius : ∀ S, T.growthRate (placeImage S) = val S

namespace PureLift
variable {T : Closed2}

theorem origin_mem_L : T.o ∈ T.L Unit := pow_unit T.o ▸ T.base_mem_closed Unit
theorem origin_mem_C : T.o ∈ T.C Unit := T.closure3 Unit origin_mem_L
theorem origin_point : (ImportedChain.o : T.toMeasuredLattice.X).pt.1 = T.o := pow_unit T.o
theorem shift_coe (r : ℝ) (A : T.L Unit) : (ShiftValuedLattice.shift r A).1 = T.scale2 (-r) A.1 := by
  rw [T.tensorPowEqShift, neg_neg]; rfl
theorem rank_one2 : ShiftValuedLattice.rank (T.L Unit) = 1 := by
  change ((Fintype.card Unit : ℕ) : ℝ) = 1
  simp
theorem point_ext {F G : T.toMeasuredLattice.X} (h : F.pt.1 = G.pt.1) : F = G := ImportedChain.ext (Subtype.ext h)
theorem volume_mono2 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toMeasuredLattice.volume3 A ≤ T.toMeasuredLattice.volume3 B :=
  (T.toMeasuredLattice.strictMono_volume ι).monotone (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) h
theorem shift_neg_shift {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.scale2 (-c) (T.scale2 c A) = A := by
  rw [← shift_add5 _ _ hA, neg_add_cancel, shift_zero hA]
theorem pairing_eq_inf (F G : T.toMeasuredLattice.X) (r : ℝ) :
    ImportedChain.shiftOverlap F G r = T.toMeasuredLattice.volume3 F.pt.1 - T.toMeasuredLattice.volume3 (F.pt.1 ⊓
        T.scale2 (-r) G.pt.1) := by
  rw [← shift_coe]; rfl
theorem pairing_eq_sup (F G : T.toMeasuredLattice.X) (r : ℝ) :
    ImportedChain.shiftOverlap F G r = T.toMeasuredLattice.volume3 (F.pt.1 ⊔ T.scale2 (-r) G.pt.1) -
        T.toMeasuredLattice.volume3 (T.scale2 (-r) G.pt.1) := by
  rw [← shift_coe, ImportedChain.shiftOverlap, ValuedLattice.rel_eq_val_sup_sub]; rfl

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (P : T.PureLift 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem lift_mem_C (S : 𝔏) : P.placeImage S ∈ T.C Unit := (P.pure S).1
theorem lift_le_origin (S : 𝔏) : P.placeImage S ≤ T.o := pow_unit T.o ▸ (P.pure S).2.1
theorem lift_top2 : P.placeImage ⊤ = T.o := by
  rw [← pow_unit T.o]
  refine (P.pure ⊤).eq_of_le_of_growth_rate_ge saturated_origin_pow_growth_rate.1 (P.pure ⊤).2.1 ?_
  rw [saturated_origin_pow_growth_rate.2, P.valFrobenius, ← mass2, P.mass_eq_one]
  simp
theorem lift_bot : P.placeImage ⊥ = ⊥ :=
  (saturated_bot_growth_rate.1.eq_of_le_of_growth_rate_ge (P.pure ⊥) bot_le (by rw [saturated_bot_growth_rate.2,
      P.valFrobenius, CompleteValuedLattice.val_bot])).symm

def IsEnvelope (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.scale2 (-β) (P.placeImage (s β))) n

theorem exists_envelope (hs : IsBoundedStep s) : ∃ n ∈ T.L Unit, P.IsEnvelope s n ∧ T.toMeasuredLattice.volume3 n = ∫ β, level2 s β := by
  have e : (fun β => T.growthRate (P.placeImage (s β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) = level2 s := by
    funext β
    simp [level2, P.valFrobenius, P.mass_eq_one]
  have anti : Antitone fun β => P.placeImage (s β) := P.placeImage.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, sup, volume3⟩ := exists_lub_volume_eq_integral (fun β => P.pure (s β)) anti (e ▸ hs.integrable_profile)
  obtain ⟨a, ha⟩ := hs.low
  exact ⟨n, hn, isLUB_of_tensor_lub_of_top (fun β => P.pure (s β)) anti ⟨a, by rw [ha, P.lift_top2, pow_unit]⟩ sup hn, e ▸ volume3⟩

variable {P}
theorem IsEnvelope.le (h : P.IsEnvelope s n) (β : ℝ) : T.scale2 (-β) (P.placeImage (s β)) ≤ n := h.1 (mem_range_self β)
theorem IsEnvelope.le_of_upper_bound (h : P.IsEnvelope s n) {U : T.Sub Unit} (hU : ∀ β, T.scale2 (-β) (P.placeImage (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem IsEnvelope.mem_L (h : P.IsEnvelope s n) (hs : IsBoundedStep s) : n ∈ T.L Unit :=
  let ⟨_, hm, h', _⟩ := P.exists_envelope hs
  h'.unique h ▸ hm
theorem IsEnvelope.mem_C (h : P.IsEnvelope s n) (hs : IsBoundedStep s) : n ∈ T.C Unit := T.closure3 Unit (h.mem_L hs)
theorem IsEnvelope.volume3 (h : P.IsEnvelope s n) (hs : IsBoundedStep s) : T.toMeasuredLattice.volume3 n = ∫ β, level2 s β :=
  let ⟨_, _, h', hWitness⟩ := P.exists_envelope hs
  h'.unique h ▸ hWitness
theorem IsEnvelope.mono (h : P.IsEnvelope s n) (h' : P.IsEnvelope s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.le_of_upper_bound fun β => ((shift_le_shift_iff _ (P.lift_mem_C _) (P.lift_mem_C _)).2 (P.placeImage.monotone (le β))).trans (h'.le β)

private theorem IsEnvelope.le_shift_of_shifted_envelope {c : ℝ} (h : P.IsEnvelope (fun β => s (β - c)) n') (h' : P.IsEnvelope s n)
    (hn : n ∈ T.C Unit) : n' ≤ T.scale2 (-c) n :=
  h.le_of_upper_bound fun β => by
    rw [show -β = -c + -(β - c) by ring, shift_add5 _ _ (P.lift_mem_C _)]
    exact (shift_le_shift_iff _ (T.tensorPow_mem _ _ (P.lift_mem_C _)) hn).2 (h'.le _)

theorem IsEnvelope.scale2 (h : P.IsEnvelope s n) (hs : IsBoundedStep s) (c : ℝ) : P.IsEnvelope (fun β =>
    s (β - c)) (T.scale2 (-c) n) := by
  obtain ⟨m, hm, h', -⟩ := P.exists_envelope (hs.sub2 c)
  have hUnitBound := T.closure3 Unit hm
  have back : n ≤ T.scale2 (- -c) m := IsEnvelope.le_shift_of_shifted_envelope (s := fun β => s (β - c)) (by simpa using h) h' hUnitBound
  have := (shift_le_shift_iff (-c) (h.mem_C hs) (T.tensorPow_mem _ _ hUnitBound)).2 back
  rw [neg_neg, shift_neg_shift hUnitBound] at this
  rwa [le_antisymm this (h'.le_shift_of_shifted_envelope h (h.mem_C hs))]

theorem IsEnvelope.sup2 (h : P.IsEnvelope s n) (h' : P.IsEnvelope s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.IsEnvelope (fun β => s β ⊔ s' β) (n ⊔ n') := by
  have e : ∀ β, T.scale2 (-β) (P.placeImage (s β ⊔ s' β)) = T.scale2 (-β) (P.placeImage (s β)) ⊔ T.scale2 (-β)
      (P.placeImage (s' β)) := fun β => by
    rw [← shift_sup _ (P.lift_mem_C _) (P.lift_mem_C _)]
    rcases cmp β with le | le
    · rw [sup_eq_right.2 le, sup_eq_right.2 (P.placeImage.monotone le)]
    · rw [sup_eq_left.2 le, sup_eq_left.2 (P.placeImage.monotone le)]
  refine ⟨forall_mem_range.2 fun β => (e β).trans_le (sup_le_sup (h.le β) (h'.le β)), fun U hU => ?_⟩
  have hU' := fun β => (e β).ge.trans (hU (mem_range_self β))
  exact sup_le (h.le_of_upper_bound fun β => le_sup_left.trans (hU' β)) (h'.le_of_upper_bound fun β => le_sup_right.trans (hU' β))

theorem IsEnvelope.exists_point_of_bounded (h : P.IsEnvelope s n) (hs : IsBoundedStep s) : ∃ F : T.toMeasuredLattice.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.exists_radius
  refine Closed2.exists_point_of_bounded (h.mem_L hs) (φ := R) ⟨?_, h.le_of_upper_bound fun β => ?_⟩
  · simpa only [low _ le_rfl, P.lift_top2, neg_neg] using h.le (-R)
  · rcases le_total β R with hβ | hβ
    · exact ((shift_le_shift_iff _ (P.lift_mem_C _) origin_mem_C).2 (P.lift_le_origin _)).trans (shift_antitone
        (neg_le_neg hβ) origin_mem_C)
    · rw [high β hβ, P.lift_bot, shift_bot]
      exact bot_le

theorem envelope_zero : P.IsEnvelope (0 : Filtration2 𝔏).step T.o := by
  refine ⟨forall_mem_range.2 fun β => ?_, fun U hU => ?_⟩
  · rw [zero_step]
    split_ifs with h
    · rw [P.lift_top2]
      exact T.pow_le_pow_of_le _ (neg_nonneg.2 h) _ origin_mem_C
    · rw [P.lift_bot, shift_bot]
      exact bot_le
  · simpa only [zero_step, le_refl, ite_true, P.lift_top2, neg_zero, shift_zero origin_mem_C] using hU (mem_range_self 0)

variable {y y' : Filtration2 𝔏} {F G : T.toMeasuredLattice.X}

theorem IsEnvelope.pairing_le (h : P.IsEnvelope y.step F.pt.1) (h' : P.IsEnvelope y'.step G.pt.1) (hy : IsBoundedStep y.step)
    (hy' : IsBoundedStep y'.step) (r : ℝ) : ImportedChain.shiftOverlap F G r ≤ Filtration2.shiftOverlap y y' r := by
  obtain ⟨m, hm, hj, volume3⟩ := P.exists_envelope (hy.inf2 (hy'.sub2 r))
  have le : m ≤ F.pt.1 ⊓ T.scale2 (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.scale2 hy' r) fun _ => inf_le_right)
  rw [pairing_eq_inf, Filtration2.shiftOverlap, hy.integral_rel_inf (hy'.sub2 r), ← volume3, h.volume3 hy]
  exact sub_le_sub_left (volume_mono2 hm ((T.L Unit).inf_mem F.pt.2 (shift_mem_lattice _ G.pt.2)) le) _

theorem IsEnvelope.pairing_eq_of_comparable (h : P.IsEnvelope y.step F.pt.1) (h' : P.IsEnvelope y'.step G.pt.1)
    (hy : IsBoundedStep y.step)
    (hy' : IsBoundedStep y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    ImportedChain.shiftOverlap F G r = Filtration2.shiftOverlap y y' r := by
  rw [pairing_eq_sup, Filtration2.shiftOverlap, hy.integral_rel_sup (hy'.sub2 r), (h'.scale2 hy' r).volume3 (hy'.sub2 r),
    (h.sup2 (h'.scale2 hy' r) fun _ => cmp _ _).volume3 (hy.sup2 (hy'.sub2 r))]

theorem IsEnvelope.dist_le2 (h : P.IsEnvelope y.step F.pt.1) (h' : P.IsEnvelope y'.step G.pt.1) (hy : IsBoundedStep y.step)
    (hy' : IsBoundedStep y'.step) : dist F G ≤ dist y y' := by
  rw [ImportedChain.dist_eq_sqrt_shiftOverlap, Filtration2.dist_eq_sqrt_shiftOverlap]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
    ((ImportedChain.integrableOn_pair F G).add (ImportedChain.integrableOn_pair G F))
    ((hy.integrableOn_pair hy').add (hy'.integrableOn_pair hy)) fun r => ?_) zero_le_two)
  exact add_le_add (h.pairing_le h' hy hy' r) (h'.pairing_le h hy' hy r)

theorem IsEnvelope.dist_eq2 (h : P.IsEnvelope y.step F.pt.1) (h' : P.IsEnvelope y'.step G.pt.1) (hy : IsBoundedStep y.step)
    (hy' : IsBoundedStep y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  simp only [ImportedChain.dist_eq_sqrt_shiftOverlap, Filtration2.dist_eq_sqrt_shiftOverlap,
      h.pairing_eq_of_comparable h' hy hy' cmp, h'.pairing_eq_of_comparable h hy' hy fun a b => (cmp b a).symm]

theorem IsEnvelope.dist_origin (h : P.IsEnvelope y.step F.pt.1) (hy : IsBoundedStep y.step) : dist F ImportedChain.o = norm2 y := by
  refine h.dist_eq2 (origin_point (T := T) ▸ envelope_zero) hy zero_bounded.toBoundedStep fun a b => ?_
  rw [zero_step]
  split_ifs
  exacts [.inl le_top, .inr bot_le]

variable (P) in
theorem exists_continuous_lub_map : ∃ lubMap : Filtration2 𝔏 → T.toMeasuredLattice.X, Continuous lubMap ∧
    ∀ y : Filtration2 𝔏, (range y.step).Finite → P.IsEnvelope y.step (lubMap y).pt.1 := by
  have ex : ∀ y : {y : Filtration2 𝔏 | (range y.step).Finite}, ∃ F : T.toMeasuredLattice.X, P.IsEnvelope y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.exists_envelope (boundedStep_of_finite_range y.2)
    obtain ⟨F, rfl⟩ := hn.exists_point_of_bounded (boundedStep_of_finite_range y.2)
    exact ⟨F, hn⟩
  choose f hf using ex
  have hLipschitz : LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).dist_le2 (hf y') (boundedStep_of_finite_range y.2) (boundedStep_of_finite_range y'.2)
  refine ⟨dense_finite_range.extend f,
    (dense_finite_range.uniformContinuous_extend hLipschitz.uniformContinuous).continuous, fun y hy => ?_⟩
  rw [dense_finite_range.extend_eq hLipschitz.continuous ⟨y, hy⟩]
  exact hf ⟨y, hy⟩

end PureLift
end Closed2
end AuxiliaryTheory
