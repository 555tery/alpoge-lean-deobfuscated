/- Reading edition
Defines corresponding submodules under equivariant basis changes and proves preservation
of relative measurements, volume, order, block expressions, shifts and general position.
-/

module

public import P.Auxiliary.M.MeasuredLatticeShiftedBases

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.MeasuredLattice.EquivariantBasisChanges
open SubmoduleModel SubmoduleModel.Sub TowerCompletion
universe u
variable {R : Type} [CommRing R] {N N' : MeasuredLattice.{u} R} (e : N.EquivariantBasisChanges N') {ι κ : Type} [Fintype ι] [Fintype κ]

def Corresponds2 (A : N.toSubmoduleModel.Sub ι) (A' : N'.toSubmoduleModel.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem corresponding_shifted_base (φ : ℝ) : e.Corresponds2 (N.shiftedBase φ ι) (N'.shiftedBase φ ι) :=
  ⟨shiftedBase_mem φ, congrArg Subtype.val ((e.shift (-φ) ι ⟨_, N.base_mem_closed ι⟩).trans (by rw [e.o]))⟩

theorem corresponding_base_pow : e.Corresponds2 (N.o.pow ι) (N'.o.pow ι) := ⟨N.base_mem_closed ι, congrArg Subtype.val (e.o ι)⟩

namespace Corresponds2
variable {e} {A B : N.toSubmoduleModel.Sub ι} {A' B' : N'.toSubmoduleModel.Sub ι} {C : N.toSubmoduleModel.Sub κ} {C' : N'.toSubmoduleModel.Sub κ}

theorem mem_hom_iff_intertwines (h : e.Corresponds2 A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι ⟨A, h.1⟩).2

theorem unique2 (h : e.Corresponds2 A A') (h' : e.Corresponds2 A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.Corresponds2 A A') (hB : e.Corresponds2 B B') : N'.rel A' B' = N.rel A B := by
  rw [← hA.2, ← hB.2, e.rel]

theorem volume3 (hA : e.Corresponds2 A A') : N'.volume3 A' = N.volume3 A := by
  rw [MeasuredLattice.volume3, MeasuredLattice.volume3, hA.rel e.corresponding_base_pow, e.corresponding_base_pow.rel hA]

theorem mono (hA : e.Corresponds2 A A') (hB : e.Corresponds2 B B') (h : A ≤ B) : A' ≤ B' :=
  N'.strict ((hA.rel hB).trans (N.rel_eq_zero_of_le h))

theorem sup2 (hA : e.Corresponds2 A A') (hB : e.Corresponds2 B B') : e.Corresponds2 (A ⊔ B) (A' ⊔ B') :=
  ⟨(N.L ι).supClosed hA.1 hB.1, by
    rw [← hA.2, ← hB.2]
    exact congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩

theorem inf_comap (t : Matrix κ ι R) (hA : e.Corresponds2 A A') (hC : e.Corresponds2 C C') :
    e.Corresponds2 (A ⊓ C.comap2 t) (A' ⊓ C'.comap2 t) :=
  ⟨N.inf_comap_int_mem t _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.inf_comap t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem blockSum (hA : e.Corresponds2 A A') (hC : e.Corresponds2 C C') : e.Corresponds2 (A.blockSum C) (A'.blockSum C') :=
  ⟨N.isClosed2 _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.blockSum ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem map {t : Matrix κ ι R} (ht : IsRightInvertible t) (hA : e.Corresponds2 A A') : e.Corresponds2 (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := isRightInvertible_iff_exists_mul_eq_one.1 ht
  have h := (N.map_mem' t s hs).1 A hA.1
  exact ⟨h, by rw [← hA.2]; exact e.map t ⟨A, hA.1⟩ h ht⟩

theorem map_sup2 (t : Matrix κ ι R) (hA : e.Corresponds2 A A') (hC : e.Corresponds2 C C') :
    e.Corresponds2 (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  simpa only [map_blockSum_fromCols, Sub.map_one2] using (hA.blockSum hC).map (isRightInvertible_fromCols_one t)

theorem columnSpan_sup (v : Matrix ι κ R) {U : κ → N.toSubmoduleModel.Sub Unit} {U' : κ → N'.toSubmoduleModel.Sub Unit}
    (hU : ∀ i, e.Corresponds2 (U i) (U' i)) (hA : e.Corresponds2 A A') : e.Corresponds2 (span_bounded_elements_eq_top v U ⊔ A) (span_bounded_elements_eq_top v U' ⊔ A') := by
  classical
  unfold span_bounded_elements_eq_top
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using hA
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
    exact (hU i).map_sup2 _ ih

theorem shift (s : ℝ) (hA : e.Corresponds2 A A') :
    e.Corresponds2 (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.mem_hom_iff_intertwines⟩).1 := by
  obtain ⟨h, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι _)⟩

theorem eval {T : Type} {U : T → N.toSubmoduleModel.Sub Unit} {U' : T → N'.toSubmoduleModel.Sub Unit} (hU : ∀ a, e.Corresponds2 (U a) (U' a))
    (x : BlockExpr R T ι) : e.Corresponds2 (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | blockSum _ _ h h' => exact h.blockSum h'
  | map _ ht _ h => exact h.map ht
  | infComap t _ _ h h' => exact h.inf_comap t h'
end Corresponds2

theorem gen {T : Type} {U : T → N.toSubmoduleModel.Sub Unit} {U' : T → N'.toSubmoduleModel.Sub Unit} (hU : ∀ a, e.Corresponds2 (U a) (U' a))
    (h : N.GeneratesByApproximation U) : N'.GeneratesByApproximation U' := by
  refine ⟨fun a => (hU a).mem_hom_iff_intertwines, fun ι _ S' hS' ε hε => ?_⟩
  let S := (e.e ι).symm ⟨S', hS'⟩
  have hS : e.Corresponds2 S.1 S' := ⟨S.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S', hS'⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι S.1 S.2 ε hε
  exact ⟨x, by rwa [hS.rel (Corresponds2.eval hU x), (Corresponds2.eval hU x).rel hS]⟩

end AuxiliaryTheory.MeasuredLattice.EquivariantBasisChanges
