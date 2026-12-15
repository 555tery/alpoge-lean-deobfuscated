/- Reading edition
Defines selector-code and weight conditions on Boolean-tagged inputs and states existence
predicates for paired and tagged sign-valued gadget families built from small sum–product
circuits with norm and support bounds.
-/

module

public import P.Auxiliary.U.UniformWitnessesAboveCubicThreshold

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
variable [Val]

def IsSelectorCode {R : Type} (a : Bool ⊕ R → F) (s : TriState) : Prop := ∀ c, a (.inl c) = indicator2 (s = some c)
def hWitness {R : Type} (a : Bool ⊕ R → F) : ℕ := wt fun c => a (.inl c)

def HasPairGadget (D i : ℕ) (p : GadgetParams) (x x' w s : ℕ) : Prop :=
  ∃ A : Bool → (((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BlockCoordinate x' w → F) → LaurentPoly,
  (∀ b, hasSizeBound s (A b)) ∧ (∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → (∀ j k, a j = 0 → θ (j, k) = 0) ∧ hWitness a ≤ 1) ∧
  (∀ y : Bool × Bool × BlockCoordinate x' w → F, IsSplitGadget D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, indicator2 (IsSelectorCode a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) ∧
  ∀ a, CutOutInWeight2 (fun q : Bool × Bool × BlockCoordinate x' w => q.2.1) (2 * (x' * w) + 4 * w - wt a *
      w + (2 * x + 2) * w * hWitness a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

abbrev TaggedSlotIndex (x w : ℕ) := Bool × Σ c : Fin (x + 2), BlockCoordinate c w
def HasTaggedGadget (D i : ℕ) (p : GadgetParams) (x w s : ℕ) : Prop :=
  ∃ A : Bool → ((((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕ (Bool ⊕ Fin (x + 1)) × Fin w) ⊕
    (BlockCoordinate x w ⊕ TaggedSlotIndex x w) ⊕ Bool × BlockCoordinate x w → F) → LaurentPoly,
  (∀ b, hasSizeBound s (A b)) ∧ (∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))) ∧
  (∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
    (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
    (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ hWitness a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * hWitness a) ∧
  (∀ (y : Bool → BlockCoordinate x w → F) t, IsSplitGadget D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, indicator2 (IsSelectorCode a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))) ∧
  ∀ h a m, CutOutInWeight2 (Sum.elim (fun q : Bool × (BlockCoordinate x w ⊕ TaggedSlotIndex x w) =>
      q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q : Bool × BlockCoordinate x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))

end
end AuxiliaryTheory.SignedSumProduct
