/- Reading edition
Proves valuations are subadditive over joins, extends this to approximable families
meeting constant lifts, and shows the functional splits over disjoint cell-split pieces
and preserves cell splitting.
-/

module

public import P.Auxiliary.P.ProjectiveEvaluationCompatibility
public import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.LevelMap

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

theorem compatible_pairs_swap {n n' z z' : Filtration2 L} (hn : Filtration2.IsOpposite n n') (hz :
    Filtration2.IsOpposite z z') (k : Filtration2.CancelsOnSteps n n' z)
    (k' : Filtration2.CancelsOnSteps n n' z') : Filtration2.CancelsOnSteps z z' n ∧ Filtration2.CancelsOnSteps z z' n' := by
  have h₁ := (hn.compatible_iff_inner_add_eq_zero z).1 k
  have h₂ := (hn.compatible_iff_inner_add_eq_zero z').1 k'
  have h₃ := hz.inner_add_inner_nonpos n
  have h₄ := hz.inner_add_inner_nonpos n'
  rw [hz.compatible_iff_inner_add_eq_zero, hz.compatible_iff_inner_add_eq_zero]
  rw [inner_comm z n, inner_comm z n'] at h₁
  rw [inner_comm z' n, inner_comm z' n'] at h₂
  constructor <;> linarith

theorem val_le_add_of_eq_sup {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  rw [h]
  linarith [ValuedLattice.val_sup_add_val_inf2 A B, CompleteValuedLattice.val_nonneg (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

variable [Infinite K]

theorem val_inf_const_le_add (x : ApproximableFamily Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ ApproximableFamily.constantLift Λ S) ≤ val (x ⊓ ApproximableFamily.constantLift Λ A) + val (x ⊓
        ApproximableFamily.constantLift Λ B) :=
  le_of_tendsto_of_tendsto' (ApproximableFamily.tendsto_val_inf_apply x (ApproximableFamily.constantLift Λ S))
    ((ApproximableFamily.tendsto_val_inf_apply x (ApproximableFamily.constantLift Λ A)).add
        (ApproximableFamily.tendsto_val_inf_apply x (ApproximableFamily.constantLift Λ B))) h

namespace IsLevelExtension
variable {j : ℕ} {s : OnePoint K} {c : CellDecomposition M} {F F' : ApproximableFamily Λ M →o M.Sub Unit} (hF : IsLevelExtension j s c F)
include hF

theorem functional_inf_const_sup (x : ApproximableFamily Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (requiredDegree : Filtration2.IsCellSplit c.z c.z' A) (hB10 : Filtration2.IsCellSplit c.z c.z' B) (h : ∀ t,
        x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ ApproximableFamily.constantLift Λ S) = F (x ⊓ ApproximableFamily.constantLift Λ A) ⊔ F (x ⊓
        ApproximableFamily.constantLift Λ B) :=
  CompleteValuedLattice.eq_sup_of_disjoint_val_le F.mono hF.val (inf_le_inf_left x fun _ => hA) (inf_le_inf_left x fun _ => hB)
    (val_inf_const_le_add x fun t => val_le_add_of_eq_sup (h t))
    (hAB.mono (hF.map_le_of_le_const requiredDegree inf_le_right) (hF.map_le_of_le_const hB10 inf_le_right))

theorem cellSplit_of_pointwise {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hz : Filtration2.CancelsOnSteps n n' c.z)
    (hz' : Filtration2.CancelsOnSteps n n' c.z')
    {x : ApproximableFamily Λ M} (hx : ∀ t, Filtration2.IsCellSplit n n' (x.1 t)) : Filtration2.IsCellSplit n n' (F x) := by
  obtain ⟨k, k'⟩ := compatible_pairs_swap hn c.of_equiv2 hz hz'
  refine (hn.isCellSplit_iff _).2 fun a ha => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  have split := hF.functional_inf_const_sup x le_top le_top (hn.isCompl_step_of_no_atom ha).disjoint (k a) (k' (-a)) fun t => by
    rw [inf_top_eq]
    exact (hn.isCellSplit_iff _).1 (hx t) a ha
  rw [ApproximableFamily.const_top, inf_top_eq] at split
  exact split.trans_le (sup_le_sup (le_inf (F.mono inf_le_left) (hF.map_le_of_le_const (k a) inf_le_right))
    (le_inf (F.mono inf_le_left) (hF.map_le_of_le_const (k' (-a)) inf_le_right)))

end IsLevelExtension

end LocalModels.LevelMap
end AuxiliaryTheory
