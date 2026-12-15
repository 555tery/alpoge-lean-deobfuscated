/- Reading edition
Decomposes complex vectors into real period coordinates and descends projectively Galois
invariant nonzero vectors to representatives over the fixed field.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.PeriodsAndProjectiveDescent
open Matrix
theorem exists_real_period_pair {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} (h : (Ω.map Complex.im).PosDef) (w : n → ℂ) :
    ∃ a : (n → ℝ) × (n → ℝ), (Ω *ᵥ fun i => (a.1 i : ℂ)) + (fun i => (a.2 i : ℂ)) = w := by
  obtain ⟨a, e⟩ := (mulVec_surjective_iff_isUnit.2 h.isUnit) fun i => (w i).im
  refine ⟨(a, fun i => (w i - (Ω *ᵥ fun i => (a i : ℂ)) i).re), funext fun i => Complex.ext (by simp) ?_⟩
  simpa [mulVec, dotProduct] using congrFun e i
variable {ι : Type} {k : IntermediateField ℚ (AlgebraicClosure ℚ)}
theorem perm_apply_eq_of_fixes_torsion {w : ι → AlgebraicClosure ℚ} (n : w ≠ 0) (h : ∀ γ : AlgebraicClosure ℚ ≃ₐ[k] AlgebraicClosure ℚ, ∃ c : AlgebraicClosure ℚ, c ≠ 0 ∧ w = c • (γ ∘ w)) :
    ∃ y : ι → AlgebraicClosure ℚ, (∀ i, y i ∈ k) ∧ ∃ c : AlgebraicClosure ℚ, c ≠ 0 ∧ w = c • y := by
  obtain ⟨j, u⟩ := Function.ne_iff.1 n
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois ℚ _
  refine ⟨fun i => w i / w j, fun i => (?_ : w i / w j ∈ k), w j, u, funext fun i => (mul_div_cancel₀ _ u).symm⟩
  obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (w i / w j)).2 fun γ => by
    obtain ⟨c, c0, e⟩ := h γ
    rw [map_div₀, ← mul_div_mul_left _ _ c0]
    exact congrArg₂ _ (congrFun e i).symm (congrFun e j).symm
  exact (show (y : AlgebraicClosure ℚ) = w i / w j from e) ▸ y.2
theorem chain_of_normal {F : Type} [Field F] (γ : F ≃+* F) {ξ midPoint z z' : ι → F} (a : ∃ c : F, c ≠ 0 ∧ midPoint = c • z') (b : ∃ c : F, c ≠ 0 ∧ midPoint = c • (γ ∘ ξ)) (d : ∃ c : F, c ≠ 0 ∧ ξ = c • z) :
    ∃ c : F, c ≠ 0 ∧ z' = c • (γ ∘ z) := by
  obtain ⟨a, a0, rfl⟩ := a
  obtain ⟨b, prodB, e⟩ := b
  obtain ⟨d, d0, rfl⟩ := d
  refine ⟨a⁻¹ * (b * γ d), by simp [a0, prodB, d0], funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq₀ a0]
  simpa [mul_assoc] using congrFun e i
end CanonicalHeights2.P.PeriodsAndProjectiveDescent
