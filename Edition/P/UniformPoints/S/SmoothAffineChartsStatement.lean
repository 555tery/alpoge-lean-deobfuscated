/- Reading edition
Defines the statement that a finitely generated characteristic-zero function field admits
generators with first entry one whose every normalized coordinate algebra is smooth.
-/

import Mathlib

set_option autoImplicit false
namespace UniformPoints2
def existsSmoothAffineCharts : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (s : Fin n →
    K), IsTranscendenceBasis k s → (⊤ : IntermediateField k K).FG → ∃ (M : ℕ) (x : Fin (M + 1) → K), x 0 = 1 ∧
  IntermediateField.adjoin k (Set.range x) = ⊤ ∧ ∀ b, x b ≠ 0 ∧ Algebra.Smooth k (Algebra.adjoin k (Set.range fun i => x i / x b))
end UniformPoints2
