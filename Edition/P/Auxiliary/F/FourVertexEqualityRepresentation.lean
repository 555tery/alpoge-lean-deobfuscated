/- Reading edition
Defines a four-vertex sum of products for testing two row equalities and specifies uniform
size, support, and norm requirements across admissible widths.
-/

module

public import P.Auxiliary.S.SignedDigitConjunctionExpansion
public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev BlockCoordinate (x w : ℕ) := Fin x × Fin w
def sharedEdgeIndex (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

def fourVertexEvaluation {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x +
    1) w → F) → LaurentPoly)
    (G : Bool → (Fin 4 × BlockCoordinate x w → F) → LaurentPoly) (X : Fin 4 × BlockCoordinate x w → F) (s : TriState) : LaurentPoly :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (sharedEdgeIndex v p.1) p.2))) fun b => G b X

def HasFourVertexRepresentation [Val] (D i : ℕ) (p : GadgetParams) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) → LaurentPoly)
    (G : Bool → (Fin 4 × BlockCoordinate x w → F) → LaurentPoly), (∀ c v, hasSizeBound s (A c v)) ∧ (∀ b, hasSizeBound s (G b)) ∧
    (∀ c v y, VarsInRange i (i + 1) (A c v y) ∧ norm2 D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, norm2 D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, IsSplitGadget D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (fourVertexEvaluation A G X)

def fourVertexBudget (K x C C' β w : ℕ) : GadgetParams := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * size2 w⟩

def UniformFourVertexRepresentation (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.Has2 i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → HasFourVertexRepresentation D i (fourVertexBudget K x C C' β w) x' w (K * w * size2 w)

end
end AuxiliaryTheory.SignedSumProduct
