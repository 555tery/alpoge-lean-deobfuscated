/- Reading edition
From a nested power bound system, defines base subobjects on partition paths, verifies
membership, volume and general position properties, and packages them into a realization
structure.
-/

module

public import P.Auxiliary.L.LevelledPointShiftStructure
public import P.Auxiliary.B.BlockSpansAndShiftedUnitJoins

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}
  {hQ : ChainClosure Q} {h : importedIsModel Q J Δ} {hf : NestedPowerBound Q J f} (W : (hf.toShiftData2 hQ h).Real)

namespace NestedPowerBound
theorem U_eq_shift_neg_beta (l : LevelPoint Q) : W.U l = W.C.scale2 (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.shift4]
  exact congrArg W.U (by simp [NestedPowerBound.toShiftData2, LevelPoint.shift2])

theorem span_mem_and_volume_eq {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q)
    (hWitness : (LevelPoint.rankStructure v l).IsStandard Q) : SubmoduleModel.Sub.span_bounded_elements_eq_top v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toMeasuredLattice.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => W.U (l i)) = f (LevelPoint.rankStructure v l) := by
  have e : ∀ φ, W.C.toMeasuredLattice.volume3 (W.C.joinShiftedUnit φ (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => W.U (l i))) = f ((LevelPoint.rankStructure v l).joinShiftedUnit φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (LevelPoint.cost_eq φ v l))
  have hL := Closed2.mem_lattice_of_join_volume_lower (Closed2.matrixSpan_mem_closed v fun i => W.mem (l i))
    fun φ => (hf.additionLawsExistIff.height_le_append_identity hQ.zero hWitness φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((Closed2.tendsto_volume_joinShiftedUnit hL).congr e) (hf.tendsto_append_identity_height hQ h hWitness)⟩

theorem U_mem_closed (l : LevelPoint Q) : W.U l ∈ W.C.L Unit := by
  have := (span_mem_and_volume_eq W 1 (fun _ : Unit => l) (Scheme2.isStandard_diagonal (fun _ => l.mem) _)).1
  rwa [SubmoduleModel.Sub.span_one_unit] at this

open Classical in
def baseSub (x : PartitionPath N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem baseSub_of_mem {x : PartitionPath N} (hx : Q x) : baseSub W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx

theorem baseSub_topPath : baseSub W PartitionPath.topPath = W.C.o := (baseSub_of_mem W hQ.zero).trans W.origin2

theorem generalPosition_baseSub : W.C.toMeasuredLattice.GeneratesByApproximation fun p : {x // Q x} × ℝ => W.C.scale2 p.2 (baseSub W p.1.1) := by
  refine ⟨fun p => Closed2.shift_mem_lattice _ (baseSub_of_mem W p.1.2 ▸ U_mem_closed W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', heSpec⟩ := BlockExpr.exists_eval_of_generator_substitution (V := fun p : {x // Q x} × ℝ => W.C.scale2 p.2 (baseSub W p.1.1))
    (U := fun p : LevelPoint Q × ℝ => W.C.joinShiftedUnit p.2 (W.U p.1)) (fun p => by
      have := BlockExpr.exists_bounded_sup (fun p : {x // Q x} × ℝ => W.C.scale2 p.2 (baseSub W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [baseSub_topPath, baseSub_of_mem W p.1.mem, ← U_eq_shift_neg_beta, ← SubmoduleModel.Sub.pow_unit W.C.o] at this) e
  exact ⟨e', heSpec ▸ he⟩

def toNestedRealization : Realization Q f where
  T := W.C
  U := baseSub W
  U_zero := baseSub_topPath W
  mem _ hx := baseSub_of_mem W hx ▸ W.mem _
  gen := generalPosition_baseSub W
  value s hs := by
    have := (span_mem_and_volume_eq W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [U_eq_shift_neg_beta W ⟨_, _, s.β _⟩, ← baseSub_of_mem] at this
    exact this
end NestedPowerBound

end AuxiliaryTheory
