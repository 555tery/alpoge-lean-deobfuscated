/- Reading edition
Combines independence of the last digit, a weighted sum decomposition and cancellation
against an opposite filtration to bound the norm of the prefix stabilizer projection.
-/

module
public import P.PrimeCoordinates.D.DigitFiltrationsAndGrowthFunctions
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts
import P.PrimeCoordinates.I.IndependentDigitPartitionDecomposition
import P.PrimeCoordinates.B.BoxSumsAndControlledApproximation
import P.PrimeCoordinates.B.BarycenterLimitsAndIndependentLabels
import P.PrimeCoordinates.R.RenamingOrbitsAndStabilizerProjections

@[expose] public section
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.DigitShearGeometry
open MetricCone PrimeCoordinates

section DisjointCopySystem
variable {Γ Δ : Type}

private theorem indep_initial_copies {Z : SampleDomain → Γ} {weightedWittMinor : ℕ → SampleDomain → Δ} {g : ℕ → RenamingGroup} (h : IndependentCopiesOver Z weightedWittMinor g) (N : ℕ) :
    Indep (fun ω (l : Fin (N + 1)) => weightedWittMinor l ω) Z := by
  induction N with
  | zero => exact (EquivariantIndependence.indep_fst_of_indep_pair (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last : Indep (weightedWittMinor (N + 1)) (pair2 (fun ω (l : Fin (N + 1)) => weightedWittMinor l ω) Z) :=
      (h.ind (N + 1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.box_assoc2 ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] [Fintype Δ]

theorem norm_projection_le_of_controlled_approx {Z : SampleDomain → Γ} {e : SampleDomain → Δ} (he : Uniform2 e) (ind : Indep e Z) {Ξ x a b : W.M.F} (hFiltrationRelation : Invariant2 Z Ξ)
    (hx : Invariant2 (pair2 Z e) x) (hN : InFixedPolar a) (ha : Invariant2 e a) (hb : Invariant2 Z b) (controlled_approx_of_same_point : ControlledApprox Ξ x (a ⊞₂ b))
    (of_equiv2 : ∀ {Θ : Type} (V : SampleDomain → Θ), Indep V Z →
      ∃ targetFiltration, Filtration2.IsOpposite Ξ targetFiltration ∧ Filtration2.CancelsOnSteps Ξ targetFiltration b ∧ ∀ y, Invariant2 V y → Filtration2.CancelsOnSteps Ξ targetFiltration y) : norm2 (stabilizerProj Z x) ≤ norm2 b := by
  obtain ⟨weightedWittMinor, g, rfl, hFactorSpec⟩ := EventMeasure.exists_shift_sequence_of_indep he ind
  have hFirstPart := (independent_copy_average_limits hFactorSpec hx).2
  have hSecondPart := (independent_copy_average_limits hFactorSpec (EventMeasure.fixed_box (ha.mono (EquivariantIndependence.snd_factors_through_pair Z _)) (hb.mono (EquivariantIndependence.fst_factors_through_pair Z _)))).2
  rw [proj_box_eq_of_indep ind (EquivariantIndependence.factors_through_self Z) hN ha hb, EventMeasure.stabilizer_proj_eq_of_fixed2 hb] at hSecondPart
  have d3 := WeightedDigitApproximation.norm_sq_add_asymptoticDist_sq_le (Ξ := Ξ) hFirstPart hSecondPart fun N => by
    obtain ⟨targetFiltration, renameEquiv, hEquiv4, keep⟩ := of_equiv2 _ (indep_initial_copies hFactorSpec N)
    refine ⟨Ξ, targetFiltration, renameEquiv, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [smul_box2, hb _ (hFactorSpec.keep i)]
      refine (DigitPartitions.flat_cancels_on_steps renameEquiv).box _ (keep _ ?_) _ hEquiv4
      exact (hFactorSpec.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [ControlledApprox, ← hFiltrationRelation _ (hFactorSpec.keep i), WeightedDigitApproximation.asymptoticDist_rename]
      exact controlled_approx_of_same_point
  exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end DisjointCopySystem

section Top
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))}

theorem indep_last_digit_prefix (hL : Uniform2 L) : Indep (slotCompression p j ∘ L) (reduce2 p j ∘ L) :=
  (DigitPartitionGeometry.indep_digits_of_disjoint hL (s := {j}) (t := Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (DigitPartitionGeometry.digit_determinedBy_of_mem (by simp))
    (DigitPartitionGeometry.determinedBy_digits_of_eq fun _ _ e => (DigitPartitionGeometry.reduce_eq_iff_low_digits_eq j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))

theorem determinedBy_prefix_last_digit (L : SampleDomain → ZMod (p ^ (j + 1))) : determinedBy L (pair2 (reduce2 p j ∘ L) (slotCompression p j ∘ L)) :=
  fun _ _ e => DigitPartitionGeometry.eq_of_digits_eq fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (DigitPartitionGeometry.reduce_eq_iff_low_digits_eq j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e

theorem prefixPartitionSum_fixedByPrefix (hL : Uniform2 L) : Invariant2 (reduce2 p j ∘ L) (prefixPartitionSum W (j + 1) L) :=
  (stabilizer_fixed_closed_subcone _).1.coneSum fun i hi => (partitionElement_fixedByStabilizer (hL.1.comp _)).mono fun ω ω' e => by
    have le := Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply, Function.comp_apply, ← reduce_reduce le j.le_succ, ← reduce_reduce le j.le_succ (L ω')]
    exact congrArg _ e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem weightedDigitSum_succ (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hL : Uniform2 L) :
    weightedDigitConeSum D (j + 1) γ L = D.fibre_interp_indicator_eq_box_add (γ j) (slotCompression p j ∘ L) ⊞₂ weightedDigitConeSum D j γ (reduce2 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (DigitPartitionGeometry.nondegenerate_digit_family hL)
  rw [weightedDigitConeSum, DigitPartitionGeometry.box_sum_range_succ flat fun i hi => mem _ ⟨i, hi⟩ (hγ i), box_comm]
  refine congrArg _ (DigitPartitions.finsetBoxSum_congr fun i hi => congrArg _ (funext fun ω => ?_))
  exact (digit_reduce (Finset.mem_range.1 hi) j.le_succ _).symm

theorem exists_opposite_orthogonal_on (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hL : Uniform2 L) {Θ : Type} (V : SampleDomain → Θ)
    (hV : Indep V (reduce2 p j ∘ L)) : ∃ targetFiltration, Filtration2.IsOpposite (prefixPartitionSum W (j + 1) L) targetFiltration ∧
      Filtration2.CancelsOnSteps (prefixPartitionSum W (j + 1) L) targetFiltration (weightedDigitConeSum D j γ (reduce2 p j ∘ L)) ∧ ∀ y, Invariant2 V y → Filtration2.CancelsOnSteps (prefixPartitionSum W (j + 1) L) targetFiltration y := by
  obtain ⟨e, he, ind⟩ := exists_nondegenerate_indep (ZMod p) (hV.2.1.pair2 hV.1)
  obtain ⟨g, move, keep⟩ := EquivariantIndependence.exists_renaming_of_fiberCount_eq (DigitPartitionGeometry.nondegenerate_slot_pair hL j.lt_succ_self) he (indep_last_digit_prefix hL) (EquivariantIndependence.indep_fst_of_indep_pair ind)
  have hL' := hL.rename2 g
  have low : reduce2 p j ∘ rename2 g L = reduce2 p j ∘ L := keep
  have top : slotCompression p j ∘ rename2 g L = e := move
  have hRenamedIndep : Indep (rename2 g L) V := (ind.box_assoc2 hV.symm).1.mono
    (fun _ _ e => determinedBy_prefix_last_digit (rename2 g L) _ _ (by rw [low, top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B, hB, off⟩ := hL'.exists_representative_of_blocks hRenamedIndep
  obtain ⟨of_equiv2, -, -, hOpposite, hCancel⟩ := digit_sums_opposite_and_cancel (D := D) hL' hB
  have hPrefixSumInvariant : prefixPartitionSum W (j + 1) (rename2 g L) = prefixPartitionSum W (j + 1) L := by
    rw [← prefix_partition_sum_equivariant _ g L hL, prefixPartitionSum_fixedByPrefix hL g keep]
  rw [hPrefixSumInvariant] at of_equiv2 hOpposite hCancel
  refine ⟨_, of_equiv2, ?_, fun y hy => hCancel y (hy.agreeOff off)⟩
  have up : weightedDigitConeSum D j γ (reduce2 p j ∘ rename2 g L) = _ := weighted_digit_sum_up j.le_succ hγ hL'
  rw [← low, up]
  refine hOpposite _ fun i => ?_
  split_ifs
  exacts [hγ i, isAdmissibleWeight.const 0]

theorem norm_prefix_stabilizerProj_le (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hL : Uniform2 L) {x : W.M.F} (hx : Invariant2 L x)
    (controlled_approx_of_same_point : ControlledApprox (prefixPartitionSum W (j + 1) L) x (weightedDigitConeSum D (j + 1) γ L)) :
    norm2 (stabilizerProj (reduce2 p j ∘ L) x) ≤ norm2 (weightedDigitConeSum D j γ (reduce2 p j ∘ L)) := by
  have top := DigitPartitionGeometry.nondegenerate_slot_pair hL j.lt_succ_self
  rw [weightedDigitSum_succ hγ hL] at controlled_approx_of_same_point
  exact norm_projection_le_of_controlled_approx top (indep_last_digit_prefix hL) (prefixPartitionSum_fixedByPrefix hL) (hx.mono (determinedBy_prefix_last_digit L)) ((D.symmetric2 (hγ j)).outputNode _ top)
    ((D.eqv _ (hγ j)).perm_apply_eq_of_fixes_torsion top) ((weighted_digit_sum_symmetric hγ).eqv.perm_apply_eq_of_fixes_torsion (hL.comp (balanced_reduce j.le_succ))) controlled_approx_of_same_point
    (exists_opposite_orthogonal_on hγ hL)
end Top

end AuxiliaryTheory.CoordinateModels.DigitShearGeometry
