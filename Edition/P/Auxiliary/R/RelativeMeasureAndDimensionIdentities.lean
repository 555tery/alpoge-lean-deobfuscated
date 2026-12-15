/- Reading edition
Derives relative measure formulas for matrix images, kernels and block sums, then bounds
the combined distances of images and kernel intersections.
-/

module

public import P.Auxiliary.D.DimensionTheoryOnSubobjectLattices
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleModel SubmoduleModel.Sub

theorem rel_self (A : M.toSubmoduleModel.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl
theorem rel_sup_left (A B : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.map_one2, comap_one] using M.rel_map 1 A B
theorem rel_sup_left_comm (A B : M.toSubmoduleModel.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, rel_sup_left]
theorem rel_eq_of_inf_eq {A B B' : M.toSubmoduleModel.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_refl, h, M.rel_refl]
theorem rel_mono_left {A A' : M.toSubmoduleModel.Sub ι} (h : A ≤ A') (B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.rel_eq_zero_of_le h] using M.rel_triangle A A' B
theorem rel_anti_right (A : M.toSubmoduleModel.Sub ι) {B B' : M.toSubmoduleModel.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.rel_eq_zero_of_le h] using M.rel_triangle A B B'
theorem rel_map_eq_rel_comap (t : Matrix κ ι R) (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap2 t) := by rw [← M.rel_map, rel_sup_left]
theorem rel_map_map (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ comap2 t ⊥) := by rw [rel_map_eq_rel_comap, comap_map_eq2]
theorem rel_map_map_of_le (t : Matrix κ ι R) {A B : M.toSubmoduleModel.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ comap2 t ⊥) := by
  rw [rel_map_map, ← M.rel_refl, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem rel_eq_rel_map_add_rel_kernel (t : Matrix κ ι R) {A B : M.toSubmoduleModel.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ comap2 t ⊥) B := by
  rw [M.rel_map_map_of_le t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ comap2 t ⊥) (sup_le h inf_le_left),
    rel_sup_left_comm]
theorem rel_map_map_of_inf_kernel_eq_bot (t : Matrix κ ι R) {A B : M.toSubmoduleModel.Sub ι} (h : (A ⊔ B) ⊓ comap2 t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← rel_sup_left, ← Sub.map_sup2, M.rel_map_map_of_le t le_sup_right, h, sup_bot_eq, rel_sup_left]
theorem rel_map_map_of_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toSubmoduleModel.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.rel_map_map_of_inf_kernel_eq_bot t (by rw [comap_bot_of_leftInverse h, inf_bot_eq])
theorem rel_blockSum (A B : M.toSubmoduleModel.Sub ι) (A' B' : M.toSubmoduleModel.Sub κ) :
    M.rel (A.blockSum A') (B.blockSum B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.toSubmoduleModel.Sub ι) (X' : M.toSubmoduleModel.Sub κ),
      (X.blockSum X').map (coordinateMatrix R Sum.inl) = X := fun X X' =>
    ext2 fun y => by
      simp only [mem_map2, mem_prod2, coordinateMatrix_action]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.toSubmoduleModel.Sub ι) (X' : M.toSubmoduleModel.Sub κ),
      (X.blockSum X').map (coordinateMatrix R Sum.inr) = X' := fun X X' =>
    ext2 fun y => by
      simp only [mem_map2, mem_prod2, coordinateMatrix_action]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.blockSum A') ((A ⊓ B).blockSum A') = M.rel A B := by
    rw [← hl A A', rel_map_eq_rel_comap, hl]
    refine M.rel_eq_of_inf_eq (ext2 fun x => ?_)
    simp only [mem_inf2, mem_prod2, mem_comap2, coordinateMatrix_action]
    tauto
  have h₂ : M.rel ((A ⊓ B).blockSum A') ((A ⊓ B).blockSum (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', rel_map_eq_rel_comap, hr]
    refine M.rel_eq_of_inf_eq (ext2 fun x => ?_)
    simp only [mem_inf2, mem_prod2, mem_comap2, coordinateMatrix_action]
    tauto
  rw [← M.rel_refl, prod_inf_prod, M.rel_add (prod_mono2 le_rfl inf_le_left) (prod_mono2 inf_le_left le_rfl), h₁, h₂]
end MeasuredSystem

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem dim_nonneg (A : M.Sub ι) : 0 ≤ size2 A := ENNReal.toReal_nonneg
theorem dim_mono {A B : M.Sub ι} (h : A ≤ B) : size2 A ≤ size2 B := dim_strictMono.monotone h
theorem eq_of_le_of_dim_le {A B : M.Sub ι} (h : A ≤ B) (h' : size2 B ≤ size2 A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (dim_strictMono hlt).not_ge h'
theorem rel_toReal_eq_dim_sub {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = size2 A - size2 B := by
  rw [size2, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _), size2,
    add_sub_cancel_right]
theorem valDist_of_le {A B : M.Sub ι} (h : B ≤ A) : ValuedLattice.dist2 A B = size2 A - size2 B := by
  rw [ValuedLattice.dist2, sup_eq_left.2 h, inf_eq_right.2 h, val_eq_dim, val_eq_dim]
theorem dist_map_add_dist_kernel_le (t : Matrix κ ι R) (A B : M.Sub ι) :
    ValuedLattice.dist2 (A.map t : M.Sub κ) (B.map t) + ValuedLattice.dist2 (A ⊓ SubmoduleModel.Sub.comap2 t ⊥)
        (B ⊓ SubmoduleModel.Sub.comap2 t ⊥) ≤
      ValuedLattice.dist2 A B := by
  simp only [ValuedLattice.dist2, val_eq_dim]
  have h₁ := dim_eq_map_add_ker t (A ⊔ B)
  have h₂ := dim_eq_map_add_ker t (A ⊓ B)
  have h₃ := dim_mono (M := M) (SubmoduleModel.Sub.map_inf_le2 t A B)
  have h₄ : size2 (A ⊓ SubmoduleModel.Sub.comap2 t ⊥ ⊔ B ⊓ SubmoduleModel.Sub.comap2 t ⊥) ≤ size2 ((A ⊔ B) ⊓
      SubmoduleModel.Sub.comap2 t ⊥) :=
    dim_mono (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [SubmoduleModel.Sub.map_sup2] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end FiniteRankModel

end AuxiliaryTheory
