/- Reading edition
Studies projections onto fixed points of finite renaming subgroups and bounds distances to
these sets using coordinate intersections and uniform displacement estimates.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
public import P.Auxiliary.F.FiniteRenamingsAndCoordinateCopies
import P.Auxiliary.D.DisjointRenamingsAndConjugation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace PairRenamingStabilizers
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [CompleteCATZeroSpace X] [MulAction (finiteRenamingGroup CoordSlot) X]
    [IsIsometricSMul (finiteRenamingGroup CoordSlot) X]

abbrev renamingFixedPoints (X : Type) [MulAction (finiteRenamingGroup CoordSlot) X] (Z : CoordIndex CoordSlot) : Set X :=
    MulAction.fixedPoints (diagonal_equalizer_stable Z) X

omit [MetricSpace X] [CompleteCATZeroSpace X] [IsIsometricSMul (finiteRenamingGroup CoordSlot) X] in
private theorem mem_subgroup_fixedPoints_iff {H : Subgroup (finiteRenamingGroup CoordSlot)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

omit [MetricSpace X] [CompleteCATZeroSpace X] [IsIsometricSMul (finiteRenamingGroup CoordSlot) X] in
private theorem subgroup_fixedPoints_antitone {H H' : Subgroup (finiteRenamingGroup CoordSlot)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mem_subgroup_fixedPoints_iff.2 fun g hg => mem_subgroup_fixedPoints_iff.1 hp g (h hg)

private theorem subgroup_fixedPoints_closed_convex (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot)
    X).Nonempty) (H : Subgroup (finiteRenamingGroup CoordSlot)) :
    ClosedConvexSet (MulAction.fixedPoints H X) :=
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  closedConvex_fixedPoints (h.imp fun _ hp g => hp g.1)

private theorem proj_smul_of_mem_iff {K K' : Set X} (hK : ClosedConvexSet K) (g : finiteRenamingGroup CoordSlot) (e : ∀ y,
    g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  have image : (g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (isometry_proj (isometry_smul X g) hK p).symm

private theorem smul_proj_fixedPoints_of_commute (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty)
    {H : Subgroup (finiteRenamingGroup CoordSlot)}
    {s : finiteRenamingGroup CoordSlot} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← proj_smul_of_mem_iff (K' := MulAction.fixedPoints H X) (subgroup_fixedPoints_closed_convex h H) s, hp]
  intro y
  refine mem_subgroup_fixedPoints_iff.trans (.trans (forall₂_congr fun g hg => ?_) mem_subgroup_fixedPoints_iff.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]

omit [CompleteCATZeroSpace X] in
private theorem dist_smul_le_of_conjugate_fixed {g s : finiteRenamingGroup CoordSlot} {q q'' : X} (hq :
    (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have hSmulDistLeTwice : dist (s • q) q ≤ 2 * dist q'' q := by
    have degree_blockSum_ge := dist_triangle (s • q) (s • q'') q
    rw [_root_.dist_smul, dist_comm q q'', hs] at degree_blockSum_ge
    linarith
  have first : dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := _root_.dist_smul _ _ _
  have degree_blockSum_ge := dist_triangle (s • g • q) q (s • q)
  rw [_root_.dist_smul, first, dist_comm q] at degree_blockSum_ge
  linarith

private theorem proj_iInter_mem_fixedPoints_inter (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty)
    {I I' : Finset CoordSlot} {p : X}
    (hp : p ∈ renamingFixedPoints X (agreeOn I')) :
    proj (⋂ S, MulAction.fixedPoints (restrictedStabilizer I I' S) X) p ∈ renamingFixedPoints X (agreeOn (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (restrictedStabilizer I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => subgroup_fixedPoints_closed_convex h (restrictedStabilizer I I' S)
  have lim := tendsto_proj_iInter cc (fun _ _ le => subgroup_fixedPoints_antitone (restricted_stabilizer_mono le)) ne p
  have mem := Set.mem_iInter.1 (proj_mem (ClosedConvexSet.iInter2 cc ne) p)
  refine mem_subgroup_fixedPoints_iff.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, hsMem, comm, S', conj⟩ := exists_centralizing_conjugator S hg
  exact dist_smul_le_of_conjugate_fixed (mem_subgroup_fixedPoints_iff.1 (mem S') _ conj)
      (smul_proj_fixedPoints_of_commute h comm (mem_subgroup_fixedPoints_iff.1 hp s hsMem))

theorem proj_fixedPoints_eq_proj_inter (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty)
    (I I' : Finset CoordSlot) (p : X) (hp : p ∈ MulAction.fixedPoints (diagonal_equalizer_stable (agreeOn I')) X) :
    proj (MulAction.fixedPoints (diagonal_equalizer_stable (agreeOn I)) X) p =
      proj (MulAction.fixedPoints (diagonal_equalizer_stable (agreeOn (I ∩ I'))) X) p := by
  have small : renamingFixedPoints X (agreeOn (I ∩ I')) ⊆ renamingFixedPoints X (agreeOn I) :=
    subgroup_fixedPoints_antitone (stabilizer_mono (agree_on_antitone Finset.inter_subset_left))
  have hSubsetFixedPoints : renamingFixedPoints X (agreeOn I) ⊆ ⋂ S, MulAction.fixedPoints (restrictedStabilizer I I' S) X :=
    Set.subset_iInter fun S => subgroup_fixedPoints_antitone (restricted_stabilizer_le_stabilizer S)
  have cc := ClosedConvexSet.iInter2 (fun S => subgroup_fixedPoints_closed_convex h (restrictedStabilizer I I' S))
      ((subgroup_fixedPoints_closed_convex h _).ne.mono hSubsetFixedPoints)
  have mem := proj_iInter_mem_fixedPoints_inter (I := I) h hp
  rw [proj_eq_of_subset_of_proj_mem (subgroup_fixedPoints_closed_convex h _) cc hSubsetFixedPoints (small mem),
    proj_eq_of_subset_of_proj_mem (subgroup_fixedPoints_closed_convex h _) cc (small.trans hSubsetFixedPoints) mem]
theorem renamingFixedPoints_closed_convex (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty)
    (Z : CoordIndex CoordSlot) : ClosedConvexSet (renamingFixedPoints X Z) :=
  subgroup_fixedPoints_closed_convex h _
omit [MetricSpace X] [CompleteCATZeroSpace X] [IsIsometricSMul (finiteRenamingGroup CoordSlot) X] in
theorem renamingFixedPoints_antitone {Z Z' : CoordIndex CoordSlot} (h : Z ≤ Z') :
    renamingFixedPoints X Z' ⊆ renamingFixedPoints X Z := subgroup_fixedPoints_antitone (stabilizer_mono h)
omit [MetricSpace X] [CompleteCATZeroSpace X] [IsIsometricSMul (finiteRenamingGroup CoordSlot) X] in
theorem renamingFixedPoints_agreeOn_empty : renamingFixedPoints X (agreeOn ∅) = MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
theorem renamingFixedPoints_agreeOn_inter (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty)
    (I I' : Finset CoordSlot) :
    renamingFixedPoints X (agreeOn I) ∩ renamingFixedPoints X (agreeOn I') = renamingFixedPoints X (agreeOn (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (renamingFixedPoints_antitone (agree_on_antitone Finset.inter_subset_left)) (renamingFixedPoints_antitone
        (agree_on_antitone Finset.inter_subset_right)))
  rw [← proj_eq_self (renamingFixedPoints_closed_convex h _) hp.1, proj_fixedPoints_eq_proj_inter h I I' p hp.2]
  exact proj_mem (renamingFixedPoints_closed_convex h _) p
theorem dist_sq_proj_inter_le_add (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty) (I I' :
    Finset CoordSlot) (p : X) :
    dist p (proj (renamingFixedPoints X (agreeOn (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (renamingFixedPoints X (agreeOn I)) p) ^ 2 + dist p (proj (renamingFixedPoints X (agreeOn I')) p) ^ 2 :=
  dist_proj_inter_sq_le (K := fun I => renamingFixedPoints X (agreeOn I))
    ⟨fun _ => renamingFixedPoints_closed_convex h _, renamingFixedPoints_agreeOn_inter h,
      fun S T y hy => (proj_fixedPoints_eq_proj_inter h S T y hy).symm ▸ proj_mem (renamingFixedPoints_closed_convex h _) y⟩ p I I'
theorem dist_proj_le_of_displacement_le (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty)
    (Z : CoordIndex CoordSlot) (p : X) (r : ℝ)
    (hr : ∀ g ∈ diagonal_equalizer_stable Z, dist (g • p) p ≤ r) : dist p (proj (renamingFixedPoints X Z) p) ≤ r := by
  have : IsIsometricSMul (diagonal_equalizer_stable Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := exists_fixedPoint_of_bounded_orbit (G := diagonal_equalizer_stable Z) p r fun g => hr g.1 g.2
  exact (dist_proj_le (renamingFixedPoints_closed_convex h Z) p hy).trans (dist_comm y p ▸ hd)

end AuxiliaryTheory
