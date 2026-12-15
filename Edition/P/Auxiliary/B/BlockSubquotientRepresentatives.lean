/- Reading edition
Characterizes membership in a block subquotient through flattened representatives in its
embedded submodule and proves that every quotient tuple admits representatives.
-/

module

public import P.Auxiliary.I.IntervalLiftsAndGradedIntersections

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace BlockSubquotient
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section SubmoduleSequence
variable {M : SubmoduleModel.{u} R} {A B : M.Sub κ} {hBA : B ≤ A}

omit [Fintype ι] in
theorem quotient_mk_mem_iff_mem_quotientEmbed {S : (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).Sub ι} (x : ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔ (fun p : ι × κ => (x p.1).1 p.2) ∈ (quotientEmbed S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩

omit [Fintype ι] in
theorem exists_measurable_rep (y : ι → (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).W) : ∃ x : ι →
    A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩

end SubmoduleSequence

variable {M : FiniteRankModel.{u} R} (C : M.DescendingFlag) {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : ∀ j,
    (C.c j).mapEnd f ≤ C.c j)
include hf

end BlockSubquotient

end AuxiliaryTheory
