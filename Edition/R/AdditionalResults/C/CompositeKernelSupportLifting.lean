/- Reading edition
Proves support containment for kernels of composite morphisms and lifts points of the
composite kernel support through nested closed subschemes.
-/

import Mathlib

namespace SchemeGeometry

open CategoryTheory AlgebraicGeometry

theorem ker_comp_support_subset {T S Y : Scheme}
    (g : T ⟶ S) (f : S ⟶ Y) :
    ((g ≫ f).ker.support : Set Y) ⊆ (f.ker.support : Set Y) := by
  intro x hx
  exact Scheme.IdealSheafData.support_antitone (Scheme.Hom.le_ker_comp g f) hx

theorem ker_support_eq_range_of_closed {S Y : Scheme} (f : S ⟶ Y)
    [IsClosedImmersion f] :
    (f.ker.support : Set Y) = Set.range f.base := by
  have h : IsClosed (Set.range f.base) :=
    (Scheme.Hom.isClosedEmbedding f).isClosed_range
  rw [Scheme.Hom.support_ker]
  exact h.closure_eq

theorem exists_support_lift_of_mem_comp_ker {X : Scheme}
    (H : X.IdealSheafData) (Z : H.subscheme.IdealSheafData) {x : X}
    (hx : x ∈ (Z.subschemeι ≫ H.subschemeι).ker.support) :
    ∃ y : H.subscheme, y ∈ Z.support ∧ H.subschemeι.base y = x := by
  have hx' : x ∈ ((Z.subschemeι ≫ H.subschemeι).ker.support : Set X) := hx
  rw [ker_support_eq_range_of_closed] at hx'
  obtain ⟨z, hz⟩ := hx'
  have hrange : Set.range Z.subschemeι.base = (Z.support : Set H.subscheme) := by
    simp [Scheme.IdealSheafData.range_subschemeι]
  have hmem : Z.subschemeι.base z ∈ (Z.support : Set H.subscheme) := by
    rw [← hrange]
    exact ⟨z, rfl⟩
  exact ⟨Z.subschemeι.base z, hmem, by simpa using hz⟩

end SchemeGeometry
