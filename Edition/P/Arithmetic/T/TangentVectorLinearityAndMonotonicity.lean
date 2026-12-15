/- Reading edition
Establishes monotonicity of smallness, antitonicity and linear-combination closure of
tangent vectors, and preservation of field-endomorphism equivariance under rational linear
combinations for the specialized tangent-frame construction.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Vojta.L.LargeTangentScoreExceptionality

noncomputable section

namespace ArithmeticCore.TangentBounds
namespace SpecializedTangentFrame

open MvPolynomial Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep

theorem small_mono22 {ι F τ : Type} [Fintype ι] [Field F] [NumberField F] {Λ Λ' : ℝ} {x : ι → F} {u : τ → ι → F}
    (h : Small2 Λ x u) (hΛ : Λ ≤ Λ') : Small2 Λ' x u :=
  ⟨fun v a l => (h.1 v a l).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem is_tangent_vector_anti {ι F : Type} [Fintype ι] [Field F] {g g' : ℕ} {x u : ι → F} (h : TangentToBoundedRelations g' x u)
    (hg : g ≤ g') : TangentToBoundedRelations g x u :=
  fun p hp hx => h p (Main7.Compatibility.ExceptionalOfLargePlaceLogJacobianSum.bounded_mono2 hg hp) hx

theorem weight_target_linear_combination {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] (x : ι → F) (c : τ → F) (v : τ → ι → F)
    (p : MvPolynomial ι ℤ) : weightTarget x (fun l => ∑ b, c b * v b l) p = ∑ b, c b * weightTarget x (v b) p := by
  unfold weightTarget
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

theorem is_tangent_vector_sum_smul {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] {g : ℕ} {x : ι → F} (c : τ → F)
    {v : τ → ι → F} (h : ∀ b, TangentToBoundedRelations g x (v b)) : TangentToBoundedRelations g x fun l => ∑ b, c b * v b l :=
  fun p hp hx => by
    rw [weight_target_linear_combination]
    exact Finset.sum_eq_zero fun b _ => by rw [h b p hp hx, mul_zero]

theorem equivariant_rat_linear_comb {ι τ σ F : Type} [Fintype ι] [Fintype σ] [Field F] {x : ι → F} {v : σ → ι → F}
    (M : τ → σ → ℚ) (hWitness : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (v b l) = v b l') :
    EndomorphismCompatible x fun a l => ∑ b, (M a b : F) * v b l := by
  intro φ l l' h a
  simp only [map_sum, map_mul, map_ratCast, hWitness φ l l' h]


end SpecializedTangentFrame
end ArithmeticCore.TangentBounds
