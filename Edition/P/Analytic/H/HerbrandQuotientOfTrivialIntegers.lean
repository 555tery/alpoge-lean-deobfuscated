/- Reading edition
Computes that the identity action on ℤ with period n has finite Tate cohomology and a
Herbrand quotient equal to n.
-/

import Mathlib
import P.Analytic.C.CyclicTateCohomologyQuotient

namespace Deduction2

namespace RayNormReciprocity

namespace CyclicCohomology

variable {A : Type*} [AddCommGroup A]

theorem herbrandQuotient_trivial_int (n : ℕ) (hn : 0 < n) :
    hasFiniteTateCohomology (1 : AddMonoid.End ℤ) n ∧ herbrandQuotient (1 : AddMonoid.End ℤ) n = n := by
  have hKerTop : (1 - (1 : AddMonoid.End ℤ)).ker = ⊤ := by
    rw [sub_self]
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    exact AddMonoidHom.mem_ker.mpr rfl
  have hN : ∀ x : ℤ, normSumEnd (1 : AddMonoid.End ℤ) n x = (n : ℤ) * x := by
    intro x
    simp [normSumEnd, Finset.sum_apply]
  have hrange : (normSumEnd (1 : AddMonoid.End ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext x
    simp only [AddMonoidHom.mem_range, hN, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
  have hKerBot : (normSumEnd (1 : AddMonoid.End ℤ) n).ker = ⊥ := by
    ext x
    rw [AddSubgroup.mem_bot]
    show normSumEnd (1 : AddMonoid.End ℤ) n x = 0 ↔ x = 0
    rw [hN]
    have : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]
    intro h
    omega
  have c0 : Nat.card (FixedPointsModNorm (1 : AddMonoid.End ℤ) n) = n := by
    show AddSubgroup.relIndex _ _ = n
    rw [hKerTop, AddSubgroup.relIndex_top_right, hrange, Int.index_zmultiples, Int.natAbs_natCast]
  have c1 : Nat.card (oddTateCohomology (1 : AddMonoid.End ℤ) n) = 1 := by
    show AddSubgroup.relIndex _ _ = 1
    rw [hKerBot, AddSubgroup.relIndex_bot_right]
  refine ⟨⟨Nat.finite_of_card_ne_zero (by rw [c0]; omega),
    Nat.finite_of_card_ne_zero (by rw [c1]; omega)⟩, ?_⟩
  unfold herbrandQuotient
  rw [c0, c1]
  simp

end CyclicCohomology

end RayNormReciprocity

end Deduction2
