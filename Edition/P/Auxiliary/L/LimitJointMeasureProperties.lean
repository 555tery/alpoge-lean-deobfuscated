/- Reading edition
Establishes joint measures of limit filtrations are probability measures and track
scaling, zero, symmetry moves, copied rescalings and disjoint sums via pushforwards of
product measures.
-/

module

public import P.Auxiliary.F.FullLimitConstructionConditions
import P.Auxiliary.G.GaussianPairQuadrantMeasures

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem isProbability_jointMeasure (hm : mass2 L = 1) (x y : Filtration2 L) : IsProbabilityMeasure (jointMeasure x y) :=
  isProbabilityMeasure_iff_real.2 (by rw [jointMeasure_univ, hm])

theorem jointMeasure_smul {t : ℝ≥0} (ht : t ≠ 0) (x y : Filtration2 L) :
    jointMeasure (t • x) (t • y) = (jointMeasure x y).map fun z => (t : ℝ) • z :=
  jointMeasure_unique _ _ fun a b => by
    have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), smul_step_of_ne_zero ht, smul_step_of_ne_zero ht,
      ← jointMeasure_Ici_prod_Ici]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]

theorem jointMeasure_zero (hm : mass2 L = 1) : jointMeasure (0 : Filtration2 L) 0 = Measure.dirac 0 :=
  jointMeasure_unique _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), zero_step, zero_step]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [indicator, ha, hb, CompleteValuedLattice.val_bot, Prod.le_def, ← hm, mass2]
end Filtration2

namespace LimitConstruction
variable (P : LimitConstruction) {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot}

instance (x x' : PartitionPath CoordSlot) : IsProbabilityMeasure (Filtration2.jointMeasure (P.F x) (P.F x')) :=
  Filtration2.isProbability_jointMeasure (L := P.M.Sub Unit) P.rep.mass _ _

theorem jointMeasure_move (hx : x.IsAdapted2) (hx' : x'.IsAdapted2) (g : finiteRenamingGroup CoordSlot) :
    Filtration2.jointMeasure (P.F (x.move g.1)) (P.F (x'.move g.1)) = Filtration2.jointMeasure (P.F x) (P.F x') := by
  obtain ⟨act, size2, step⟩ := P.rep.exists_lifted_group_action finite_support_chain_closure P.model P.gen
  refine Filtration2.jointMeasure_unique _ _ fun a b => ?_
  rw [Filtration2.jointMeasure_Ici_prod_Ici, ← step g x a hx, ← step g x' b hx']
  exact (size2 g Unit _).symm.trans (congrArg FiniteRankModel.size2 ((act.hom g).app_inf _ _))

theorem jointMeasure_copy_scale (hx : x.Adapted2 I) (hx' : x'.Adapted2 I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    Filtration2.jointMeasure (P.F ((x.copyFiltration c).scale_transfer_props w)) (P.F ((x'.copyFiltration c).scale_transfer_props w)) =
      (Filtration2.jointMeasure (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne : w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := exists_renaming_realizing_copy c I
  rw [P.rep.scale_eq_smul finite_support_chain_closure P.model ⟨_, hx.copyFiltration c⟩ ne,
      P.rep.scale_eq_smul finite_support_chain_closure P.model ⟨_, hx'.copyFiltration c⟩ ne,
    Filtration2.jointMeasure_smul ne, hg x hx, hg x' hx', P.jointMeasure_move ⟨I, hx⟩ ⟨I, hx'⟩]

theorem jointMeasure_add_disjoint {I' : Finset CoordSlot} {y y' : PartitionPath CoordSlot} (hx : x.Adapted2 I)
    (hx' : x'.Adapted2 I) (hy : y.Adapted2 I')
    (hy' : y'.Adapted2 I') (hd : Disjoint I I') : Filtration2.jointMeasure (P.F (x.add y)) (P.F (x'.add y')) =
      ((Filtration2.jointMeasure (P.F x) (P.F x')).prod (Filtration2.jointMeasure (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have step : ∀ {A : Finset CoordSlot} {z : PartitionPath CoordSlot}, z.Adapted2 A → ∀ a,
      SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 P.F A) Unit ((P.F z).step a) :=
          fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact FiniteRankModel.Indep.distribution_sum_eq_convolution (P.prod.linear_independent_of_cover hd)
      (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _) P.rep.mass (step hx) (step hy)
    (step hx') (step hy')

theorem jointMeasure_sum_right (hx : x.Adapted2 I) (hx' : x'.Adapted2 I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    Filtration2.jointMeasure (P.F (PartitionPath.sum2 s fun k => (x.copyFiltration (c k)).scale_transfer_props (w k)))
        (P.F (PartitionPath.sum2 s fun k => (x'.copyFiltration (c k)).scale_transfer_props (w k))) =
      (Measure.pi fun _ : J => Filtration2.jointMeasure (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have hImagesDisjoint : ∀ {k k'}, k ≠ k' → Disjoint (I.image (CoordSlot.copyIndex (c k)))
      (I.image (CoordSlot.copyIndex (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (CoordSlot.copyIndex_inj e).1).symm
  have on : ∀ {z : PartitionPath CoordSlot}, z.Adapted2 I → ∀ s : Finset J, (PartitionPath.sum2 s fun k =>
      (z.copyFiltration (c k)).scale_transfer_props (w k)).Adapted2
      (s.biUnion fun k => I.image (CoordSlot.copyIndex (c k))) := fun hz s =>
    PartitionPath.supported_sum_of_pairwise_disjoint s _ _ (fun k _ => (hz.copyFiltration _).scale_transfer_props
        (hw k)) fun _ _ _ _ ne => hImagesDisjoint ne
  induction s using Finset.induction_on with
  | empty =>
    rw [PartitionPath.sum_empty2, PartitionPath.sum_empty2, P.rep.zero,
      Filtration2.jointMeasure_zero (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [PartitionPath.sum_insert2, PartitionPath.sum_insert2, map_pi_weighted_sum_insert _ w hk, ← ih,
        ← P.jointMeasure_copy_scale hx hx' (c k) (hw k)]
    exact P.jointMeasure_add_disjoint ((hx.copyFiltration _).scale_transfer_props (hw k))
        ((hx'.copyFiltration _).scale_transfer_props (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => hImagesDisjoint fun e => hk (e ▸ hk'))
end LimitConstruction

theorem SystemTransform.weightedCopies_eq_sum (W : SystemTransform) (x : PartitionPath CoordSlot) :
    W.weightedCopies x = PartitionPath.sum2 Finset.univ fun c : W.s => (x.copyFiltration c).scale_transfer_props (W.w c) := by
  funext t
  simp only [SystemTransform.weightedCopies, PartitionPath.sum2, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.copyFiltration c).scale_transfer_props (W.w c) t,
    Finset.inf_attach W.s fun c => (x.copyFiltration c).scale_transfer_props (W.w c) t]

end AuxiliaryTheory
