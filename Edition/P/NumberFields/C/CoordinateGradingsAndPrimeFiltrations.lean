/- Reading edition
Uses disjoint coordinate supports to establish grading compatibility and derives prime
filtration estimates for vectors whose zeroth coordinate equals one.
-/

import P.NumberFields.T.TwoCoordinateLevelCompatibility
import P.NumberFields.W.WittFrameGradingsFromOrbitLines
import P.NumberFields.R.RenamingSupportAndCancellation
import P.NumberFields.O.OrbitLineRenamingAssembly
import P.NumberFields.W.WittFrameComponentAssembly

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace CrossLevelOppositeCompatibility
open PrimeCoordinates

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem basis_line_fixed_polar_and_support (ok : withinBounds p (indicatorWeight U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    InFixedPolar (S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector l : LevelVector p m))) ∧
      SupportedOn {pairIndex p m ι l} (S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector l : LevelVector p m))) := by
  have e : toFamily2 (basisVector l : LevelVector p m) = CoordinateModels.linearCombo (basisVector l) (m + 1) := by simp [toFamily2, CoordinateModels.linearCombo]
  have hStepEq := S.up_symmetric ok.pf (le_refl (m + 1))
  rw [e, S.extendedRep_of_fg (linePoint_fg _ _), S.finiteBlockFiltration_linePoint ok.pf basisVector_is_basis_image le_rfl]
  exact ⟨hStepEq.outputNode _ nondegenerate_basis,
    (hStepEq.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_basis (ι := ι) (l := l))).supported_on_of_depends_on
        (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))⟩

theorem hyp_fixed_polar_and_support (hU : IsOpen U) (hI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : InFixedPolar (S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) l)) ∧
      SupportedOn {pairIndex p m ι l} (S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) l)) :=
  ⟨(S.extendedRep_polar_supported ok (.inr (cofinite_hyp 1 l))).1, (coordinate_filtration_renaming p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem cancels_on_steps_of_disjoint_support {I I' : Finset CoordSlot} (hd : Disjoint I I') (N : GradingRep W.M)
    (hu : SupportedOn I N.up)
    (hd' : SupportedOn I N.down2) {z : W.M.F} (hz : InFixedPolar z) (on : SupportedOn I' z) :
        Filtration2.CancelsOnSteps N.up N.down2 z := by
  rw [N.of_equiv2.compatible_iff_inner_add_eq_zero, gram_eq_zero_of_disjoint_support hd.symm hz on hu, gram_eq_zero_of_disjoint_support hd.symm hz on hd', add_zero]

end CrossLevelOppositeCompatibility

open PrimeCoordinates CrossLevelOppositeCompatibility in
theorem coordinate_gradings_commute : CrossLevelOppositeCompatibility := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({pairIndex p m ι 1} : Finset CoordSlot) {pairIndex p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := basis_line_fixed_polar_and_support S ok m ι 1
  have hFixedPolarM := hyp_fixed_polar_and_support S hU hI ok m ι 1
  have hAuxO := basis_line_fixed_polar_and_support S ok o ι 0
  have hFixedPolarO := hyp_fixed_polar_and_support S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.of_equiv2, N.of_equiv2]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.of_equiv2.compatible_left, N'.of_equiv2.compatible_right⟩
    · exact ⟨cancels_on_steps_of_disjoint_support ne.symm N' hAuxO.2 hFixedPolarO.2 bu.1 bu.2,
          cancels_on_steps_of_disjoint_support ne.symm N' hAuxO.2 hFixedPolarO.2 hFixedPolarM.1 hFixedPolarM.2⟩
    · exact ⟨cancels_on_steps_of_disjoint_support ne N bu.2 hFixedPolarM.2 hAuxO.1 hAuxO.2,
          cancels_on_steps_of_disjoint_support ne N bu.2 hFixedPolarM.2 hFixedPolarO.1 hFixedPolarO.2⟩
    · exact ⟨N.of_equiv2.compatible_left, N.of_equiv2.compatible_right⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

open PrimeCoordinates LowBlockEstimates MixedLift in
theorem sheared_coordinate_cancellation : CrossLevelSumCancellation := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c family10 N N' _ hDistLe17 hunif hNSpec hNBound hDivMulLe2 hNPrimeAux2
  have hγ := ok.pf
  have hγ' : isWindowWeight p (lam • windowOne p - indicatorWeight U) := (isWindowWeight_windowOne.smul lam).sub2 hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := coordForm ι (basisVector 0 : LevelVector p o)
  set E := coordForm ι (basisVector 1 : LevelVector p m)
  set I₀ := pairIndexImage (p ^ (o + 1)) ι {0}
  set I₁ := pairIndexImage (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, digitIndex, digitIndex] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have hVDepends : DependsOn V (I₀ : Set CoordSlot) := tripleForm_dependsOn_image ι Finsupp.support_single_subset
  have hEDepends : DependsOn E (I₁ : Set CoordSlot) := tripleForm_dependsOn_image ι Finsupp.support_single_subset
  have hV : Uniform2 V := nondegenerate_basis 0
  have hE : Uniform2 E := nondegenerate_basis 1
  have hIndepVE : Indep V E := indep_of_disjoint_supports hVDepends hEDepends hd
  have hNPrimeUp : N'.up = S.G (indicatorWeight U) (o + 1) (o + 1) V := by
    rw [hDivMulLe2, S.extendedRep_of_fg (Submodule.fg_span_singleton _), ← linePoint_full,
      S.finiteBlockFiltration_linePoint hγ (show IsPrimitive2 (basisVector 0 : LevelVector p o) from basis_isPrimitive 1 0) le_rfl]
  have hNUp : N.up = S.G (indicatorWeight U) (m + 1) (m + 1) E := by
    rw [hNSpec, S.extendedRep_of_fg (Submodule.fg_span_singleton _), ← linePoint_full,
      S.finiteBlockFiltration_linePoint hγ (show IsPrimitive2 (basisVector 1 : LevelVector p m) from basis_isPrimitive 1 1) le_rfl]
  have hNPrimeDown : N'.down2 = S.co (indicatorWeight U) lam (o + 1) V ⊞₂ lam • indexElement W I₀ :=
    hNPrimeAux2.trans (coordinate_filtration_renaming p W Dg S U lam o ι 0 hU hI ok).1
  have hNDown : N.down2 = S.co (indicatorWeight U) lam (m + 1) E ⊞₂ lam • indexElement W I₁ :=
    hNBound.trans (coordinate_filtration_renaming p W Dg S U lam m ι 1 hU hI ok).1
  have hCoeffV := co_mem S hγ hV lam
  have hCoeffE := co_mem S hγ hE lam
  have hGenConeV := cone_generators_stepLevel S hγ hV
  have hGenConeE := cone_generators_stepLevel S hγ hE
  have down2 : N'.down2 ⊞₂ N.down2 =
      (S.co (indicatorWeight U) lam (o + 1) V ⊞₂ S.co (indicatorWeight U) lam (m + 1) E) ⊞₂ lam • indexElement W (I₀ ∪ I₁) := by
    rw [hNPrimeDown, hNDown, SupportedStabilizerProjections.box_index_shift_disjoint_union hd (hCoeffV.2.supported_on_of_depends_on hVDepends) (hCoeffE.2.supported_on_of_depends_on hEDepends)]
  have top : (S.G (indicatorWeight U) (o + 1) (o + 1) V ⊞₂ S.G (indicatorWeight U) (m + 1) (m + 1) E) ⊞₂
      (S.co (indicatorWeight U) lam (o + 1) V ⊞₂ S.co (indicatorWeight U) lam (m + 1) E) = lam • partitionValue W (restrictTo (I₀ ∪ I₁)) := by
    have hBoxV := polar_fixed_pair_generator_complement S hγ ok.le hV
    rw [(indep_product_formulas hIndepVE hGenConeV.1 hCoeffV.1 hBoxV.box hGenConeV.2 hCoeffV.2 hGenConeE.2 hCoeffE.2).2.2, S.generator_box_co_eq_smul_partition hγ ok.le hV,
      S.generator_box_co_eq_smul_partition hγ ok.le hE, ← smul_box, partition_basis_eq_pair, partition_basis_eq_pair, ← partitionElement_disjoint_union hd]
  have hCombinedProp : Uniform2 (pair2 family10 E) := by
    have e : shearedPair family10 E 0 false = family10 := funext fun ω => by simp [shearedPair]
    have := MixedLift.nondegenerate_fin_two_iff_pair hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : SampleDomain → ZMod (p ^ (m + 1)) := fun ω => family10 ω + κ * E ω
  set reducedY : SampleDomain → ZMod (p ^ (o + 1)) := fun ω => reduce2 p (o + 1) (Y ω)
  have hYE : Uniform2 (pair2 Y E) := DigitCombination.nondegenerate_shear2 hCombinedProp κ
  have hY : Uniform2 Y := (nondegenerate_pair_iff.1 hYE).1
  have hReducedYProp : Uniform2 reducedY := RowInterpolation.nondegenerate_reduce hj hY
  have split : ∀ ω, reducedY ω = V ω + reduce2 p (o + 1) κ * reduce2 p (o + 1) (E ω) := fun ω => by
    simp only [reducedY, Y]
    rw [reduce_add hj, reduce_mul hj, ← congrFun hDistLe17 ω]
  have hIndepReducedE : Indep reducedY E :=
    (nondegenerate_pair_iff.1 hYE).2.2.mono (fun ω ω' e => congrArg (reduce2 p (o + 1)) e) fun _ _ e => e
  have hGReducedEq : S.G (indicatorWeight U) (o + 1) (o + 1) reducedY = S.G (indicatorWeight U) (m + 1) (o + 1) Y := by
    rw [S.generator_full_eq_scheme]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) family10 = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.generator_up le_rfl hj]
    exact congrArg _ hDistLe17
  have hSumEq : ∀ γ, isWindowWeight p γ → S.G γ (o + 1) (o + 1) V ⊞₂ S.G γ (m + 1) (m + 1) E =
      S.G γ (m + 1) (o + 1) Y ⊞₂ S.G γ (m + 1) (m + 1) E := fun γ hGammaAdm => by
    have sh := S.generator_digit_relation_pow_mul hGammaAdm hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 family10 E hCombinedProp
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have hCoExpand : ∀ n (Z : SampleDomain → ZMod (p ^ n)),
      S.co (indicatorWeight U) lam n Z = S.G (lam • windowOne p - indicatorWeight U) n n Z ⊞₂ lam • combined_hypotheses Dg n Z := fun n Z => by
    rw [S.generator_full_eq_scheme]
    rfl
  have hDgV : InFixedPolar (lam • combined_hypotheses Dg (o + 1) V) ∧ Invariant2 V (lam • combined_hypotheses Dg (o + 1) V) :=
    ⟨((Scheme2.complement_digit_sum_symmetric2 (D := Dg) _).outputNode _ hV).smul lam,
        (stabilizer_fixed_closed_subcone _).1.smul lam _ ((Scheme2.complement_digit_sum_symmetric2 (D := Dg) _).eqv.perm_apply_eq_of_fixes_torsion hV)⟩
  have hDgE : InFixedPolar (lam • combined_hypotheses Dg (m + 1) E) ∧ Invariant2 E (lam • combined_hypotheses Dg (m + 1) E) :=
    ⟨((Scheme2.complement_digit_sum_symmetric2 (D := Dg) _).outputNode _ hE).smul lam,
        (stabilizer_fixed_closed_subcone _).1.smul lam _ ((Scheme2.complement_digit_sum_symmetric2 (D := Dg) _).eqv.perm_apply_eq_of_fixes_torsion hE)⟩
  have hGenConePrimeV := cone_generators_stepLevel S hγ' hV
  have hGenConePrimeE := cone_generators_stepLevel S hγ' hE
  have hCoSum : S.co (indicatorWeight U) lam (o + 1) V ⊞₂ S.co (indicatorWeight U) lam (m + 1) E =
      (S.G (lam • windowOne p - indicatorWeight U) (o + 1) (o + 1) V ⊞₂ S.G (lam • windowOne p - indicatorWeight U) (m + 1)
          (m + 1) E) ⊞₂
        (lam • combined_hypotheses Dg (o + 1) V ⊞₂ lam • combined_hypotheses Dg (m + 1) E) := by
    rw [hCoExpand, hCoExpand, (indep_product_formulas hIndepVE hGenConePrimeV.1 hDgV.1 (hCoExpand _ V ▸ hCoeffV.1) hGenConePrimeV.2 hDgV.2 hGenConePrimeE.2 hDgE.2).2.2]
  have hLeftSubsetUnion : (I₀ : Set CoordSlot) ⊆ (I₀ ∪ I₁ : Finset CoordSlot) :=
      Finset.coe_subset.2 Finset.subset_union_left
  have hRightSubsetUnion : (I₁ : Set CoordSlot) ⊆ (I₀ ∪ I₁ : Finset CoordSlot) :=
      Finset.coe_subset.2 Finset.subset_union_right
  have hx : SupportedOn (I₀ ∪ I₁) (S.G (indicatorWeight U) (o + 1) (o + 1) V ⊞₂ S.G (indicatorWeight U) (m + 1) (m + 1) E) :=
    (supported_on_closed_subcone _).1.box _ (hGenConeV.2.supported_on_of_depends_on (hVDepends.mono hLeftSubsetUnion)) _ (hGenConeE.2.supported_on_of_depends_on (hEDepends.mono hRightSubsetUnion))
  have hxc : InFixedPolar (S.co (indicatorWeight U) lam (o + 1) V ⊞₂ S.co (indicatorWeight U) lam (m + 1) E) ∧
      SupportedOn (I₀ ∪ I₁) (S.co (indicatorWeight U) lam (o + 1) V ⊞₂ S.co (indicatorWeight U) lam (m + 1) E) :=
    ⟨LevelFunctionOrder.inFixedPolar_box_of_nondegenerate (S.co_symmetric hγ lam (o + 1)) (S.co_symmetric hγ lam (m + 1))
        (nondegenerate_pair_iff.2 ⟨hV, hE, hIndepVE⟩),
      (supported_on_closed_subcone _).1.box _ (hCoeffV.2.supported_on_of_depends_on (hVDepends.mono hLeftSubsetUnion)) _ (hCoeffE.2.supported_on_of_depends_on (hEDepends.mono hRightSubsetUnion))⟩
  obtain ⟨-, -, -, eval_pairing_cancels⟩ := opposite_of_add_eq_smul_top (B := SignedDigitExpansion.copySupport (I₀ ∪ I₁)) ⟨hxc.1, copySupport_on_iff2.2 hxc.2⟩
      (copySupport_on_iff2.2 hx)
    (by rw [copySupport_top]; exact top)
  rw [hNPrimeUp, hNUp, down2, ← copySupport_neg2]
  have hConeMem := (cone_generators_stepLevel S hγ hReducedYProp).2
  refine eval_pairing_cancels _ (copySupport_on_iff2.2 (hConeMem.supported_on_of_depends_on fun ω ω' h => ?_)) ?_
  · rw [split, split, hVDepends fun n hn => h n (hLeftSubsetUnion hn), hEDepends fun n hn => h n (hRightSubsetUnion hn)]
  have mass : MetricCone.pairing2 (S.G (indicatorWeight U) (o + 1) (o + 1) reducedY) (partitionValue W (restrictTo (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * logIntegral p (indicatorWeight U) := by
    have hPartV : partitionValue W V = partitionValue W (restrictTo I₀) := partition_basis_eq_pair 0
    have hPartE : partitionValue W E = partitionValue W (restrictTo I₁) := partition_basis_eq_pair 1
    have e : partitionValue W (restrictTo (I₀ ∪ I₁)) = partitionValue W (pair2 reducedY E) := by
      rw [partitionElement_disjoint_union hd, ← hPartV, ← hPartE, ← (partitionElement_pair_of_indep hIndepVE).1]
      refine partitionElement_eq_of_refines (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show reducedY ω = reducedY ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show reducedY ω = reducedY ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (gram_pair_of_indep_fixed hIndepReducedE hConeMem).1, inner_comm, S.gram_partition_generator hγ le_rfl hReducedYProp]
  rw [copySupport_top, mass, hGReducedEq, hSumEq _ hγ, hCoSum, hSumEq _ hγ']
  have pos : ∀ u, FixedByFiniteCoordStabilizer u → 0 ≤ MetricCone.pairing2 (S.G (indicatorWeight U) (m + 1) (o + 1) Y) u := fun u hu =>
    gram_nonneg_of_le_self (S.up_symmetric hγ hj) (S.generator_mono hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, hGenConeE.2.mono (pair_index_mutual_dependence hEDepends)⟩
  have n₂ := pos _ ⟨I₁, hGenConePrimeE.2.mono (pair_index_mutual_dependence hEDepends)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (stabilizer_fixed_closed_subcone _).1.box _ (hDgV.2.mono (pair_index_mutual_dependence (hVDepends.mono hLeftSubsetUnion))) _
    (hDgE.2.mono (pair_index_mutual_dependence (hEDepends.mono hRightSubsetUnion)))⟩
  have b₁ := inner_box_left_of_compatible (S.G (indicatorWeight U) (m + 1) (o + 1) Y) (S.G (indicatorWeight U) (m + 1) (o + 1) Y)
    (S.G (indicatorWeight U) (m + 1) (m + 1) E)
  have b₂ := inner_box_left_of_compatible (S.G (indicatorWeight U) (m + 1) (o + 1) Y)
    (S.G (lam • windowOne p - indicatorWeight U) (m + 1) (o + 1) Y ⊞₂ S.G (lam • windowOne p - indicatorWeight U) (m + 1) (m + 1) E)
    (lam • combined_hypotheses Dg (o + 1) V ⊞₂ lam • combined_hypotheses Dg (m + 1) E)
  have b₃ := inner_box_left_of_compatible (S.G (indicatorWeight U) (m + 1) (o + 1) Y) (S.G (lam • windowOne p - indicatorWeight U) (m + 1) (o + 1) Y)
    (S.G (lam • windowOne p - indicatorWeight U) (m + 1) (m + 1) E)
  have g₁ := S.gram (indicatorWeight U) (indicatorWeight U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (indicatorWeight U) (lam • windowOne p - indicatorWeight U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * logIntegral p (indicatorWeight U)) =
      ((o + 1 : ℕ) : ℝ) * logInner p (indicatorWeight U) (indicatorWeight U) + ((o + 1 : ℕ) : ℝ) * logInner p (indicatorWeight U)
          (lam • windowOne p - indicatorWeight U) := by
    rw [← mul_add, integral_self_add_complement hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * logIntegral p (indicatorWeight U)) ≤ _
  linarith

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace LowerGradingFiltrationBound
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem smul_extended_rep_linear_combo3 (ok : withinBounds p (indicatorWeight U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeCoordinates.RenamingGroup) {a : LevelVector p m}
    (ha : IsPrimitive2 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.extendedRep (indicatorWeight U) lam ι (linearCombo a i) = S.G (indicatorWeight U) (m + 1) i (PrimeCoordinates.rename2 g (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a i), S.finiteBlockFiltration_linePoint ok.pf ha hi, (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive ha)]

theorem prime_filtration_of_coord_zero_eq_one (hU : IsOpen U) (hI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) {o : ℕ} (ι : ℕ ↪ ℕ)
    {a : LevelVector p o}
    (ha : a 0 = 1) (N' : GradingRep W.M) (hu : N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)))
    (hd : N'.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.PrimeFiltrationFamily p D c (S.extendedRep (indicatorWeight U) lam ι (toFamily2 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.exists_equivariant_realization hU hI ok o ι
  have hN : N' = (X.coordGrading 0).map hφ := GradingRep.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.coordGrading_up]; rfl)
    (by rw [hd, ← e _ (.inr (cofinite_hyp _ _)), ← X.coordGrading_down]; rfl)
  obtain ⟨c, hc⟩ := X.single_weight_line_of_coord_eq_one ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (GradingRep.PrimeFiltrationFamily.map_iff2 hφ).2 (hD ())

end LowerGradingFiltrationBound

open LowerGradingFiltrationBound in
theorem sheared_coordinate_prime_filtration : LowerGradingFiltrationBound := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c family10 N' _ hDistLe17 _ hDivMulLe2 hNPrimeAux2
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({pairIndex p o ι 1, pairIndex p m ι 1} : Finset _)
  have hCoordFormSpec : PrimeCoordinates.Uniform2 fun ω => PrimeCoordinates.reduce2 p (o + 1) (coordForm ι (basisVector 1 : LevelVector p m) ω) := by
    have := (nondegenerate_basis (ι := ι) (l := 1) (m := m)).comp
      (PrimeCoordinates.uniform_fibers_surjective_add_hom (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [PrimeCoordinates.reduce_eq_castHom hle]
    exact this
  obtain ⟨g, hg, hConjEq⟩ := PrimeCoordinates.conj (Z := coordForm ι (basisVector 1 : LevelVector p o))
    (Z' := fun ω => PrimeCoordinates.reduce2 p (o + 1) (coordForm ι (basisVector 1 : LevelVector p m) ω)) (I := I)
    (basis_form_dependsOn_of_mem (by simp [I]))
    (fun _ _ h => congrArg (PrimeCoordinates.reduce2 p (o + 1)) (basis_form_dependsOn_of_mem (by simp [I]) h))
    (PrimeCoordinates.Locality.same_law_of_nondegenerate nondegenerate_basis hCoordFormSpec)
  have hd : Disjoint {pairIndex p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have hFixesZeroCoord : PrimeCoordinates.rename2 g (coordForm ι (basisVector 0 : LevelVector p o)) = coordForm ι (basisVector 0) :=
    ProjectiveLineIndex.FreshCoordinateFixedByRenaming.rename_eq_self_of_disjoint hg hd (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))
  set a : LevelVector p o := basisVector 0 + (p : ZMod (p ^ (o + 1))) ^ c • basisVector 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (indicatorWeight U) (o + 1) (o + 1) (fun ω =>
      PrimeCoordinates.reduce2 p (o + 1) (family10 ω + (p : ZMod (p ^ (m + 1))) ^ c *
      coordForm ι (basisVector 1 : LevelVector p m) ω)) = g • S.extendedRep (indicatorWeight U) lam ι (toFamily2 a) := by
    rw [show toFamily2 a = linearCombo a (o + 1) from (linePoint_full a).symm,
        smul_extended_rep_linear_combo3 S ok ι g (basis_image_of_coord_eq_one ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun hFixesZeroCoord ω
    have e1 := congrFun hConjEq ω
    have hReductionAtOmega := congrFun hDistLe17 ω
    simp only [PrimeCoordinates.rename2, Function.comp_apply] at e0 e1 hReductionAtOmega ⊢
    simp only [a, coordForm, PrimeCoordinates.linear_form_add, PrimeCoordinates.linear_form_smul] at e0 e1 ⊢
    have hp : PrimeCoordinates.reduce2 p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) =
        (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [PrimeCoordinates.reduce_eq_castHom hle, map_pow, map_natCast]
    rw [PrimeCoordinates.reduce_add hle, PrimeCoordinates.reduce_mul hle, hReductionAtOmega, e0, e1, hp]
  have up := (ProjectiveLineIndex.basis_lines_supported p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have down2 := (coordinate_filtration_renaming p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.hActDim g) = N' := GradingRep.ext (by show g • N'.up = N'.up; rw [hDivMulLe2]; exact up)
    (by show g • N'.down2 = N'.down2; rw [hNPrimeAux2]; exact down2)
  obtain ⟨c', hc'⟩ := prime_filtration_of_coord_zero_eq_one S hU hI ok ι ha N' hDivMulLe2 hNPrimeAux2
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (GradingRep.PrimeFiltrationFamily.map_iff2 (W.hActDim g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace ResidueBasisFrames
variable {p : ℕ} [Fact p.Prime]

theorem is_frame_pair_row3 [NeZero p] (y : ResidueClosureWittVectors p) : IsFrame2 (pairRow y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [pairRow] at this

end ResidueBasisFrames

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end
