/- Reading edition
Identifies the minor rank of a matrix family with the dimension of the span of its mapped
rows, and characterizes equal spans and orthogonal complements through additive minor rank
conditions.
-/

import P.Periods.M.MinorRankAndOrthogonalAnnihilators

namespace Reduction24.PeriodEncodingEnumeration

open Submodule Module

variable {R F α α' β : Type} [CommRing R] [DecidableEq R] [Field F] [Fintype α] [Fintype α']
    [Fintype β] {φ : R →+* F}
  (h : Function.Injective φ) {A : α → β → R} {A' : α' → β → R}
include h

theorem minorRank_eq_finrank_span (A : α → β → R) :
    minorRank2 A = finrank F (span F (Set.range fun a => φ ∘ A a)) := by
  classical
  exact (minor_rank_map_of_injective h A).symm.trans (minor_rank_eq_finrank_row_span _)

theorem minor_ranks_iff_mapped_spans_eq : (minorRank2 (Sum.elim A A') = minorRank2 A ∧ minorRank2 A = minorRank2 A') ↔
    span F (Set.range fun a => φ ∘ A a) = span F (Set.range fun a => φ ∘ A' a) := by
  have e : (Set.range fun a => φ ∘ Sum.elim A A' a) =
      (Set.range fun a => φ ∘ A a) ∪ Set.range fun a => φ ∘ A' a := Sum.range_eq _
  simp only [minorRank_eq_finrank_span h]
  rw [e, span_union]
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun k => by rw [k, sup_idem]; exact ⟨rfl, rfl⟩⟩
  exact (eq_of_le_of_finrank_eq le_sup_left h₁.symm).trans
    (eq_of_le_of_finrank_eq le_sup_right (h₁.trans h₂).symm).symm

theorem orthogonal_ranks_iff_span_eq_kernel :
    ((∀ a a', ∑ b, A a b * A' a' b = 0) ∧ minorRank2 A + minorRank2 A' = Fintype.card β) ↔
    ∀ v : β → F, (∀ a', ∑ b, v b * φ (A' a' b) = 0) ↔ v ∈ span F (Set.range fun a => φ ∘ A a) := by
  classical
  let N : Matrix α' β F := Matrix.of fun a' b => φ (A' a' b)
  have mem : ∀ v, v ∈ LinearMap.ker N.mulVecLin ↔ ∀ a', ∑ b, v b * φ (A' a' b) = 0 := fun v => by
    simp [N, funext_iff, Matrix.mulVec, dotProduct, mul_comm]
  have null : minorRank2 A' + finrank F (LinearMap.ker N.mulVecLin) = Fintype.card β := by
    rw [minorRank_eq_finrank_span h, ← Module.finrank_fintype_fun_eq_card F,
      ← N.mulVecLin.finrank_range_add_finrank_ker]
    exact congrArg (· + _) N.rank_eq_finrank_span_row.symm
  have le : (∀ a a', ∑ b, A a b * A' a' b = 0) ↔
      span F (Set.range fun a => φ ∘ A a) ≤ LinearMap.ker N.mulVecLin := by
    simp only [span_le, Set.range_subset_iff, SetLike.mem_coe, mem, Function.comp_apply, ← map_mul,
      ← map_sum,
      map_eq_zero_iff φ h]
  simp only [← mem]
  rw [le, minorRank_eq_finrank_span h A, ← SetLike.ext_iff]
  exact ⟨fun k => (eq_of_le_of_finrank_eq k.1 (by omega)).symm, fun k => ⟨k.ge, by rw [← k]; omega⟩⟩

end Reduction24.PeriodEncodingEnumeration
