/- Reading edition
Shows the line law is invariant under compatible representatives, preserved by generators
fixing the zeroth coordinate and its hyperplane, and by torus moves, and that coordinate
swaps fix suitable lines and commute with stabilizing generators.
-/

import P.NumberFields.O.OrbitLinesFromOrbitPointsPart3
import P.CoordinateModels.F.FourPointTorusCancellation

section

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace OrbitPointCompatInvariance

theorem compatible_order_trans {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : WittCoordinates3 p} (huv : u.CompatibleOrder n v)
    (hvw : v.CompatibleOrder n w) : u.CompatibleOrder n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end OrbitPointCompatInvariance

theorem orbitPoint_eq_of_compatible : OrbitPointCompatInvariance := by
  intro baseParam hExistence p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := hExistence p m w hw
  exact (baseParam p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (OrbitPointCompatInvariance.compatible_order_trans huw hc))

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace OrbitLineBaseCase
variable {p m : ℕ}

theorem eq_zero_of_smul_primitive {a : LevelVector p m} (ha : IsPrimitive2 a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) :
    c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • basisVector 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem basisLine_inf_linePoint_eq_bot {a : LevelVector p m} (h0 : a 0 = 0) (j : ℕ) : toFamily2 (basisVector 0) ⊓ linearCombo a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem shifted_line_inf_basisLine {a : LevelVector p m} (h0 : a 0 = 0) (ha : IsPrimitive2 a) {j : ℕ} (hj : j ≤ m + 1) :
    toFamily2 (basisVector 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ toFamily2 (basisVector 0) = linearCombo (basisVector 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, CoordinateBoxes.prime_pow_eq_zero_of_le_exponent le_rfl, zero_smul]
  rw [linearCombo, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ toFamily2 (basisVector 0) ⊓ linearCombo a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self (basisVector 0 : LevelVector p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [basisLine_inf_linePoint_eq_bot h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := eq_zero_of_smul_primitive ha hcb
    rw [mul_comm, ← CoordinateBoxes.modulus_pow_dvd_iff_zero, CoordinateBoxes.prime_pow_dvd_pow_mul_iff le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (toFamily2 (basisVector 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j)
        (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem liftLevelVector_pow_smul_compat (a : LevelVector p m) (k : ℕ) :
    (liftLevelVector ((p : ZMod (p ^ (m + 1))) ^ k • a)).CompatibleOrder (m + 1) ((p : ResidueClosureWittVectors p) ^ k • liftLevelVector a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : ResidueClosureWittVectors p) = ((p ^ (m + 1) : ℕ) : ResidueClosureWittVectors p) * (n / p ^ (m + 1) : ℕ) +
      (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : ResidueClosureWittVectors p) ^ k * ((a l).val : ResidueClosureWittVectors p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : ResidueClosureWittVectors p), ?_⟩
  simp only [liftLevelVector, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast,
      ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

theorem tensorPow_single_inverseWord {b : LevelVector p m} (hb : b 0 = 0) (D : ℕ) :
    X.scale2 D (inverseFrobeniusWord D [(b, 1)]) = X.ζ (toFamily2 (basisVector 0 + b)) := by
  have h1 : Units.mk0 (1 : PrimeFieldClosure p) one_ne_zero = 1 := Units.ext rfl
  have hr : inverseIterateFrobenius (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).symm
  simp only [inverseFrobeniusWord, List.map_cons, List.map_nil, hr, TorusOrbits.scale2, TorusOrbits.levelProduct, List.prod_cons,
      List.prod_nil, mul_one]
  rw [TorusOrbits.indicatorWeight, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.action_smul_zeta _ (Or.inl (Submodule.fg_span_singleton _)), modularAction_span_singleton, transvectionElem_apply, Finsupp.single_eq_same,
        one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem pt_prime_pow_smul_lift_level_vector (hL : FiltrationApproximationLaws) (O : WittOrbitPoints X) {a : LevelVector p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : ResidueClosureWittVectors p) ^ k • liftLevelVector a) = X.ζ (toFamily2 (basisVector 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with hbDef4
  have hb : b 0 = 0 := by simp [hbDef4, h0]
  have hw : (teichmullerWordSum [(b, (1 : PrimeFieldClosure p))]).CompatibleOrder (m + 1) ((p : ResidueClosureWittVectors p) ^ k • liftLevelVector a) := by
    simpa [teichmullerWordSum] using liftLevelVector_pow_smul_compat a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : HasGeometricApproximation p (fun D => X.scale2 D (inverseFrobeniusWord D [(b, 1)])) (X.ζ (toFamily2 (basisVector 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [tensorPow_single_inverseWord hb]; exact ControlledApprox.refl2 _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end OrbitLineBaseCase

open OrbitLineBaseCase in
theorem orbit_line_base_case : OrbitLineBaseCase := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hbDef4
  have fg : ∀ v : LevelVector p m, isTame (toFamily2 v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j) ≤ toFamily2 (basisVector 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hDisjoint7 := basisLine_inf_linePoint_eq_bot h0 j
  refine ⟨TorusOrbits.Over.zeta (X := X) (show compatibleAt 1 0 (linearCombo a j) from Or.inl
      ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff.2 (by simp [h0]))
  have hLE : linearCombo a j ⊓ linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (hDisjoint7 ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : linearCombo a j ⊔ linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j) ⊔ toFamily2 (basisVector 0) = toFamily2 (basisVector 0 + b) ⊔ toFamily2 (basisVector 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self (basisVector 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (basisVector 0 : LevelVector p m)) :
          (basisVector 0 : LevelVector p m) ∈ toFamily2 (basisVector 0 + b) ⊔ toFamily2 (basisVector 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (linearCombo a j ⊔ linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j)) ⊓ toFamily2 (basisVector 0) =
      linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, hDisjoint7, sup_bot_eq]
  rw [X.additionLawsExistIff.mod (linearCombo a j) (linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j)) (fg _) (fg _), hLE, X.additionLawsExistIff.bot, box_zero,
    X.additionLawsExistIff.mod (linearCombo a j ⊔ linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j)) (toFamily2 (basisVector 0 : LevelVector p m))
        (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    pt_prime_pow_smul_lift_level_vector hL O h0, X.additionLawsExistIff.mod (toFamily2 (basisVector 0 + b)) (toFamily2 (basisVector 0 : LevelVector p m)) (fg _) (fg _), hsup, hinf,
        shifted_line_inf_basisLine h0 ha hj]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace LineLawGeneratorMove

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem lifted_generator_action_smul (g : LinearGroup p m) (c : ResidueClosureWittVectors p) (v : WittCoordinates3 p) : liftedGeneratorAction g (c • v) =
    c • liftedGeneratorAction g v := by
  unfold liftedGeneratorAction
  rw [Finsupp.sum_smul_index (h := fun l x => x • liftLevelVector (g.1 (basisVector l))) fun _ => zero_smul _ _,
      Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem modularAction_basisLine_of_fix (g : LinearGroup p m) (hg : g.1 (basisVector 0) = basisVector 0) (k : ℕ) : modularAction g (linearCombo (basisVector 0) k) =
    linearCombo (basisVector 0) k := by
  rw [act_linePoint, hg]

theorem modularAction_basisLineFull_of_fix (g : LinearGroup p m) (hg : g.1 (basisVector 0) = basisVector 0) : modularAction g (toFamily2 (basisVector 0 : LevelVector p m)) = toFamily2 (basisVector 0) := by
  rw [toFamily2, act_span, Set.image_singleton, hg]

theorem compatibleAt_modularAction {g : LinearGroup p m} (hg : g.1 (basisVector 0) = basisVector 0) (hh : modularAction g (hyp 1 0) = hyp 1 0) {N : Condition p m}
    (h : compatibleAt 1 0 N) : compatibleAt 1 0 (modularAction g N) := by
  have normalizedSpecialization := h.modularAction g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← act_hyp, hh]
  unfold compatibleAt at normalizedSpecialization ⊢
  rw [hyp_eq] at normalizedSpecialization
  simp only [PrimeCoordinates.survives, mul_one, hg] at normalizedSpecialization
  exact normalizedSpecialization

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

theorem map_filt_generator_smul (g : LinearGroup p m) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ)
    (x : Ω.F) :
    mapFilt h (X.a g • x) = mapFilt ((X.act.hom_preserves_rank g).comp h) x :=
  Filtration2.ext (funext fun _ => rfl)

theorem over_compatible_smul {g : LinearGroup p m} (hg : g.1 (basisVector 0) = basisVector 0) (hh : modularAction g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | compatibleAt 1 0 N} y) : X.Over {N | compatibleAt 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [map_filt_generator_smul]
  refine hy M _ _ n fun N hN => ?_
  rw [← map_filt_generator_smul, X.action_smul_zeta g (compatibleAt.is_tame hN)]
  exact hn _ (compatibleAt_modularAction hg hh hN)

end LineLawGeneratorMove

open LineLawGeneratorMove in
theorem line_law_generator_move : LineLawGeneratorMove := by
  intro p _ m Ω κ X O g v j y hyProp hg hh hy
  obtain ⟨hyMem, law⟩ := hy
  refine ⟨over_compatible_smul hg hh hyMem, ?_⟩
  have off : ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) 0 = 0 := by
    rw [Finsupp.smul_apply, hyProp, _root_.smul_zero]
  have hXInl := X.action_smul_zeta g (.inl (linePoint_fg (basisVector 0) (m + 1 - j)))
  have hXSpan := X.action_smul_zeta g (.inl (Submodule.fg_span_singleton (basisVector 0 : LevelVector p m)))
  rw [modularAction_basisLine_of_fix g hg] at hXInl
  rw [modularAction_basisLineFull_of_fix g hg] at hXSpan
  rw [← lifted_generator_action_smul, ← O.move g _ off hg hh, ← hXInl, ← hXSpan, ← ValPreservingAut.smul_box, ← ValPreservingAut.smul_box,
      ← ValPreservingAut.smul_box, law]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

section

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

private theorem update_smul_comm (c s : ResidueClosureWittVectors p) (v : WittCoordinates3 p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem coordGrading_cancels_zeta {a : ℕ} (ha : a ≠ 0) {N : Condition p m} (hN : N.FG) (h : N ≤ toFamily2 (basisVector 0)) :
    (X.coordGrading a).CancelsOnSteps (X.ζ N) := by
  have hBotSpecialization := CoordinateSplitting.homogeneous_single_of_split (N := N) (N' := ⊥) (a := a)
    (h.trans (CoordinateSplitting.basisLine_le_hyp_of_ne 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at hBotSpecialization
  exact X.gradingOf_cancels_zeta (.inl hN) hBotSpecialization

private theorem over_compatible_tor_smul {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (PrimeFieldClosure p)ˣ) {y : Ω.F}
    (hy : X.Over {N | compatibleAt 1 0 N} y) :
    X.Over {N | compatibleAt 1 0 N} (unitAction2 ((X.coordGrading a).tor p D r) • y) := by
  refine TorusOrbits.Over.scaleParameter ?_ hy
  rw [GradingRep.tor_val]
  refine TorusOrbits.CommutesOver.subst_computed_inputs ?_ ?_ _
  · rw [X.coordGrading_up]
    exact TorusOrbits.Over.zeta (CoordinateSplitting.other_basisLine_hyp_compatible ha).1
  · rw [X.coordGrading_down]
    exact TorusOrbits.Over.zeta (CoordinateSplitting.other_basisLine_hyp_compatible ha).2

theorem line_law_torus_move : LineLawTorusMove := by
  intro lim cancel hAuxCondition p _ m Ω κ X O a t v j y ha hNz hj ⟨hy, hYAux⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have hActionLinearCombo : ∀ D, unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • X.ζ (linearCombo (basisVector 0) (m + 1 - j)) =
      X.ζ (linearCombo (basisVector 0) (m + 1 - j)) := fun D =>
    PairedCoordinateShears.tor_smul_eq_of_cancels (coordGrading_cancels_zeta ha (linePoint_fg _ _) (CoordinateSplitting.linePoint_le_span _ _)) D _
  have eq_of_trace_bound : ∀ D, unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • X.ζ (toFamily2 (basisVector 0)) = X.ζ (toFamily2 (basisVector 0)) :=
      fun D =>
    PairedCoordinateShears.tor_smul_eq_of_cancels (coordGrading_cancels_zeta ha (Submodule.fg_span_singleton _) le_rfl) D _
  have normalizedSpecialization : ∀ D, (unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y ⊞₂ X.ζ (linearCombo (basisVector 0) (m + 1 - j))) ⊞₂
      X.ζ (toFamily2 (basisVector 0)) =
      unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • O.pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) ⊞₂ X.ζ
          (toFamily2 (basisVector 0)) := by
    intro D
    calc _ = unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) •
          ((y ⊞₂ X.ζ (linearCombo (basisVector 0) (m + 1 - j))) ⊞₂ X.ζ (toFamily2 (basisVector 0))) := by
          rw [ValPreservingAut.smul_box, ValPreservingAut.smul_box, hActionLinearCombo, eq_of_trace_bound]
      _ = _ := by rw [hYAux, ValPreservingAut.smul_box, eq_of_trace_bound]
  have h0 : ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) 0 = 0 := by simp [hNz]
  obtain ⟨c, hc⟩ := O.torusElement a t _ ha h0
  rw [update_smul_comm] at hc
  have exists_base_field : ∀ᶠ D in atTop, ControlledApprox ((unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y ⊞₂ X.ζ
      (linearCombo (basisVector 0) (m + 1 - j))) ⊞₂
      X.ζ (toFamily2 (basisVector 0))) (O.pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v.update a
          (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) ⊞₂
      X.ζ (toFamily2 (basisVector 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [normalizedSpecialization]
    refine (hD.box (ControlledApprox.refl2 _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, hDAux⟩ := eventually_atTop.1 exists_base_field
  have hExistsControlledTail : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
      ControlledApprox (unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y)
      (unitAction2 ((X.coordGrading a).tor p D' (inverseFrobeniusUnit D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (over_compatible_tor_smul ha D _ hy) (over_compatible_tor_smul ha D' _ hy) ?_
    refine ((hDAux D hD).trans (hDAux D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 hExistsControlledTail
  refine ⟨y', ⟨hAuxCondition p m Ω κ X _ _ y' (fun D => over_compatible_tor_smul ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, exists_base_field⟩
  simpa using (hD.box (ControlledApprox.refl2 (X.ζ (linearCombo (basisVector 0) (m + 1 - j))) le_rfl)).box
      (ControlledApprox.refl2 (X.ζ (toFamily2 (basisVector 0))) le_rfl)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace SwapFixesLineZeta

variable {p m : ℕ}

theorem swap_fix_of_coords_zero2 {g : LinearGroup p m} {i : ℕ} {a : LevelVector p m} (h0 : a 0 = 0) (hi : a i = 0)
    (hg : IsSwapGenerator g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hLNeZero : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • basisVector (p := p) (j := m) l := by simp [basisVector]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hLNeZero hli]

theorem act_linePoint {g : LinearGroup p m} {i : ℕ} {a : LevelVector p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : IsSwapGenerator g i)
    (j : ℕ) :
    modularAction g (linearCombo a j) = linearCombo a j := by
  rw [modularAction, linearCombo, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      swap_fix_of_coords_zero2 h0 hi hg]

end SwapFixesLineZeta

theorem swap_fixes_line_zeta : SwapFixesLineZeta := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.action_smul_zeta g (Or.inl (linePoint_fg a j)), SwapFixesLineZeta.act_linePoint h0 hi hg]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (LevelVector LinearGroup basisVector)

variable {p m : ℕ}

private lemma basisVector_mem_hyp_one {k l : ℕ} (hkLeLam : k ≠ l) : (basisVector k : LevelVector p m) ∈ hyp (1 : LinearGroup p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 hkLeLam, rfl⟩

private lemma apply_eq_zero_of_mem_hyp_one {l : ℕ} {x : LevelVector p m} (hx : x ∈ hyp (1 : LinearGroup p m) l) :
    x l = 0 := by
  have hle : hyp (1 : LinearGroup p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have hkLeLam : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [AuxiliaryTheory.PrimeCoordinates.survives, basisVector, hkLeLam]
  simpa using hle hx

private lemma swap_apply_single {s : LinearGroup p m} {i : ℕ} (hs : IsSwapGenerator s i) (k : ℕ)
    (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : LevelVector p m) = c • basisVector k := by simp [basisVector]
  rw [hk, map_smul, hs k]
  simp [basisVector]

private lemma swap_fix_vector {s : LinearGroup p m} {i : ℕ} (hs : IsSwapGenerator s i) {x : LevelVector p m}
    (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkReal : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [swap_apply_single hs, Equiv.swap_apply_of_ne_of_ne hkReal hki]

private lemma swap_commutes_on_basis {g s : LinearGroup p m} {i : ℕ} (hs : IsSwapGenerator s i) (hg0 : g.1 (basisVector 0) = basisVector 0)
    (hgi : g.1 (basisVector i) = basisVector i) (hhNonneg2 : modularAction g (hyp 1 0) = hyp 1 0) (hhi : modularAction g (hyp 1 i) = hyp 1 i)
    (k : ℕ) :
    s.1 (g.1 (basisVector k)) = g.1 (s.1 (basisVector k)) := by
  by_cases hkReal : k = 0
  · subst hkReal
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have hImageMemHypZero : g.1 (basisVector k) ∈ hyp (1 : LinearGroup p m) 0 := by
    rw [← hhNonneg2]; exact Submodule.mem_map_of_mem (basisVector_mem_hyp_one hkReal)
  have hImageMemHypI : g.1 (basisVector k) ∈ hyp (1 : LinearGroup p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (basisVector_mem_hyp_one hki)
  rw [swap_fix_vector hs (apply_eq_zero_of_mem_hyp_one hImageMemHypZero)
      (apply_eq_zero_of_mem_hyp_one hImageMemHypI), hs k,
    Equiv.swap_apply_of_ne_of_ne hkReal hki]

theorem swap_commutes_of_fixes : SwapCommutation := by
  intro p _ m g s i hs hg0 hgi hhNonneg2 hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : LevelVector p m) = c • basisVector k := by simp [basisVector]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [swap_commutes_on_basis hs hg0 hgi hhNonneg2 hhi k]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end
