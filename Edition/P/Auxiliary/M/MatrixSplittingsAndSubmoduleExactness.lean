/- Reading edition
Constructs generalized matrix inverses and splitting identities to transfer exactness,
injectivity and surjectivity to submodule images and preimages.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

@[expose] public section

open Matrix
noncomputable section
namespace AuxiliaryTheory
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

private lemma matrix_eq_of_mulVec_eq3 {m n : Type} [Fintype n] {A B : Matrix m n K}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun i => h _

theorem exists_matrix_inner_inverse (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  set f := Matrix.mulVecLin t
  obtain ⟨g₁, hg₁⟩ :=
    f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g₂, hg₂⟩ :=
    f.range.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (g₁ ∘ₗ g₂), matrix_eq_of_mulVec_eq3 fun x => ?_⟩
  have e : g₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun hg₂ (f.rangeRestrict x)
  simp [← Matrix.mulVec_mulVec]
  exact e ▸ congrArg Subtype.val (LinearMap.congr_fun hg₁ _)

theorem exists_splitting_of_ker_le_range [DecidableEq κ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) :
    ∃ (a : Matrix ι κ K) (b : Matrix κ μ K), s * a + b * t = 1 := by
  obtain ⟨a, ha⟩ := exists_matrix_inner_inverse s
  obtain ⟨b, hb⟩ := exists_matrix_inner_inverse t
  refine ⟨a * (1 - b * t), b, eq_sub_iff_add_eq.mp (matrix_eq_of_mulVec_eq3 fun x => ?_)⟩
  obtain ⟨y, hy⟩ := h ((1 - b * t) *ᵥ x) (by
    simp [Matrix.mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hb])
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ha]

namespace SubmoduleModel.Sub
variable {M : SubmoduleModel.{u} K}

theorem comap_bot_eq_map_top_of_exact {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : comap2 t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_splitting_of_ker_le_range h
  ext x
  simp
  refine ⟨fun hx => ⟨act2 M.W a x, ?_⟩, by rintro ⟨y, rfl⟩; rw [arithmeticAction_comp_apply, h₀, arithmeticAction_zero_apply]⟩
  rw [arithmeticAction_comp_apply, eq_sub_of_add_eq hab, arithmeticAction_sub_apply, arithmeticAction_one_apply, arithmeticAction_mul_apply, hx, map_zero, sub_zero]

theorem comap_bot_of_trivial_kernel {t : Matrix μ κ K} (h : ∀ x, t *ᵥ x = 0 → x = 0) :
    comap2 t (⊥ : M.Sub μ) = ⊥ := by
  rw [comap_bot_eq_map_top_of_exact (s := (0 : Matrix κ κ K)) (Matrix.mul_zero t)
    fun x hx => ⟨0, by rw [h x hx, Matrix.zero_mulVec]⟩, map_zero2]

theorem map_top_of_surjective2 {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) :
    map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← comap_bot_eq_map_top_of_exact (t := (0 : Matrix κ κ K)) (Matrix.zero_mul s) fun x _ => h x,
    comap_zero2]

end SubmoduleModel.Sub
end AuxiliaryTheory
