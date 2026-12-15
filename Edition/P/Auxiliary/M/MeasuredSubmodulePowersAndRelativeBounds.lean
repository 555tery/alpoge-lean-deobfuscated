/- Reading edition
Proves that relative values of coordinate powers scale by cardinality and establishes
submodularity and an image plus kernel inequality for measured submodules.
-/

module

public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pow_mono2 {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V :=
  fun _ hx => mem_step_iff_fixed.2 fun i => h (mem_step_iff_fixed.1 hx i)

theorem pow_sum_eq_block_sum (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).blockSum (pow κ U) :=
  ext2 fun x => by simp only [mem_step_iff_fixed, mem_prod2, Sum.forall]

theorem comap_pow_of_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (U : M.Sub Unit) :
    (pow κ U).comap2 t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (map_le_iff_le_comap3.1 (map_pow_le t U))
  rw [← arithmeticAction_one_apply (R := R) x, ← h, arithmeticAction_mul_apply]
  exact map_pow_le s U ⟨_, hx, rfl⟩
end SubmoduleModel.Sub

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleModel SubmoduleModel.Sub

theorem rel_pow_equiv (e : ι ≃ κ) (U V : M.toSubmoduleModel.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁ : coordinateMatrix R e.symm * (coordinateMatrix R e.symm).transpose = 1 := coordinateMatrix_mul_transpose e.symm.injective
  have h₂ : (coordinateMatrix R e.symm).transpose * coordinateMatrix R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← map_pow2 h₁ U, ← map_pow2 h₁ V, M.rel_map_map_of_left_inverse h₂]

theorem rel_pow_eq_card_mul (ι : Type) [Fintype ι] (U V : M.toSubmoduleModel.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [M.rel_pow_equiv e, ih, Fintype.card_congr e]
  · rw [M.rel_eq_zero_of_le (eq_of_isEmpty _ _).le]; simp
  · intro α _ ih
    rw [M.rel_pow_equiv (Equiv.optionEquivSumPUnit.{0} α).symm, pow_sum_eq_block_sum, pow_sum_eq_block_sum, M.rel_blockSum, ih, pow_unit,
      pow_unit, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]

theorem rel_sup_eq_right_of_le {A C : M.toSubmoduleModel.Sub ι} (h : A ≤ C) (B : M.toSubmoduleModel.Sub ι) :
    M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.rel_sup_left, sup_right_comm, sup_eq_right.2 h, M.rel_sup_left_comm]

theorem rel_submodular (A B N : M.toSubmoduleModel.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have h₁ : M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N) + M.rel A N := by
    have := M.rel_triangle (A ⊔ B) (A ⊔ N) N
    rwa [M.rel_sup_eq_right_of_le le_sup_left, M.rel_sup_left] at this
  have h₂ : M.rel B (A ⊔ N) + M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.rel_refl B N, M.rel_add (le_sup_right : B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.rel_sup_left]
    exact add_le_add (M.rel_anti_right _ (sup_le_sup inf_le_left inf_le_right)) (M.rel_anti_right _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N) + M.rel A N + M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N + (M.rel B (A ⊔ N) + M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂

theorem rel_map_add_kernel_le (t : Matrix κ ι R) (A : M.toSubmoduleModel.Sub ι) {N : M.toSubmoduleModel.Sub ι}
    {N' : M.toSubmoduleModel.Sub κ}
    (h : N.map t ≤ N') : M.rel (A.map t) N' + M.rel (A ⊓ comap2 t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_refl A N, M.rel_eq_rel_map_add_rel_kernel t (inf_le_left : A ⊓ N ≤ A)]
  exact add_le_add (M.rel_anti_right _ ((map_mono2 t inf_le_right).trans h)) (M.rel_anti_right _ inf_le_right)
end MeasuredSystem

end AuxiliaryTheory
