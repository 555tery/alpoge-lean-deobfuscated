/- Reading edition
Constructs a rational basis from one and a nonzero anti-invariant element to show that a
nontrivial involution with rational fixed field forces degree two.
-/

module
public import P.Consequences.R.RationalDistanceLineOrCircleReduction

@[expose] public section

namespace ArithmeticResults.HyperellipticHeights

open Module

variable {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}

private theorem linear_independent_one_anti_invariant {θ : K} (hθ : θ ≠ 0) (hSigmaSub2 : σ θ = -θ) :
    LinearIndependent ℚ ![1, θ] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h₁ : (s : K) + t * θ = 0 := by simpa [Rat.smul_def] using h
  have h₂ : (s : K) + t * σ θ = 0 := by simpa using congrArg σ h₁
  rw [hSigmaSub2] at h₂
  have hs : (s : K) = 0 := by linear_combination (h₁ + h₂) / 2
  have ht : (t : K) * θ = 0 := by linear_combination (h₁ - h₂) / 2
  exact ⟨by exact_mod_cast hs, by exact_mod_cast (mul_eq_zero.1 ht).resolve_right hθ⟩

private theorem exists_rational_basis_expansion (hInvol4 : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x = x → ∃ q : ℚ, x = q) {θ : K} (hθ : θ ≠ 0) (hSigmaSub2 : σ θ = -θ) (y : K) :
    ∃ a b : ℚ, (a : K) + b * θ = y := by
  obtain ⟨a, ha⟩ := hfix ((y + σ y) / 2) (by
    rw [map_div₀, map_add, hInvol4, map_ofNat, add_comm])
  obtain ⟨b, hb⟩ := hfix ((y - σ y) / (2 * θ)) (by
    rw [map_div₀, map_sub, map_mul, hInvol4, hSigmaSub2, map_ofNat, mul_neg, div_neg, ← neg_div, neg_sub])
  refine ⟨a, b, ?_⟩
  rw [← ha, ← hb]
  field_simp
  ring

theorem finrank_two_of_rational_fixed_field : QuadraticFieldOfInvolution := by
  intro K _ _ σ hInvol4 hfix ⟨x, hx⟩
  have hθ : x - σ x ≠ 0 := sub_ne_zero.2 hx.symm
  have hSigmaSub2 : σ (x - σ x) = -(x - σ x) := by rw [map_sub, hInvol4, neg_sub]
  have hSpanTop : ⊤ ≤ Submodule.span ℚ (Set.range ![1, x - σ x]) := by
    rintro y -
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    obtain ⟨a, b, h⟩ := exists_rational_basis_expansion hInvol4 hfix hθ hSigmaSub2 y
    exact ⟨a, b, by simpa [Rat.smul_def] using h⟩
  simpa using finrank_eq_card_basis (Basis.mk (linear_independent_one_anti_invariant hθ hSigmaSub2) hSpanTop)

end ArithmeticResults.HyperellipticHeights
