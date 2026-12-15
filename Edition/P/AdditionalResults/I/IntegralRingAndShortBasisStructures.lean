/- Reading edition
Defines ring embeddings with integral inner products and compatible adjoints, a unit lower
bound on nonzero images, and short independent families spanning the image.
-/

import Mathlib

namespace Independence4

open RealInnerProductSpace

structure AdjointEmbedding (R V : Type) [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  embed : R →+ V
  action : R →+ V →ₗ[ℝ] V
  adjoint : R → R
  embed_mul : ∀ a b, embed (a * b) = action a (embed b)
  action_adjoint : ∀ a u v, ⟪action a u, v⟫ = ⟪u, action (adjoint a) v⟫
  inner_embed_mul_adjoint : ∀ a b x, ⟪embed (a * x), embed b⟫ = ⟪embed a, embed (b * adjoint x)⟫
  norm_action_le2 : ∀ a v, ‖action a v‖ ≤ ‖embed a‖ * ‖v‖
  integral : ∀ a b, ∃ z : ℤ, ⟪embed a, embed b⟫ = z
  injective : Function.Injective embed

def IsSeparated3 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] (ι : M →+ V) : Prop := ∀ m ≠ 0, 1 ≤ ‖ι m‖

structure ShortSpanningFamily {M V κ : Type} [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : M →+ V) (x : κ → M)
    (ρ : ℕ) : Prop where
  independent : LinearIndependent ℝ fun k => ι (x k)
  hSpan35 : ∀ m, ι m ∈ Submodule.span ℝ (Set.range fun k => ι (x k))
  short : ∀ k, ‖ι (x k)‖ ≤ ρ

end Independence4
