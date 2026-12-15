/- Reading edition
Defines valuation rules and size bounds for sums of products of local relations, including
translation-invariant representations, families with auxiliary inputs, and indicators of
function graphs.
-/

module

public import P.Auxiliary.I.IndicatorAndSignLemmas

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  Index7 : Type
  [fin : Fintype Index7]
  var : Index7 → ℕ
  φ : Index7 → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.empty2 : Val := ⟨0, Empty, nofun, nofun⟩
def Val.withinBounds (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.Index7, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.Has2 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.Index7) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.Index7, V'.Has2 (V.var t) (V.φ t)

section
variable [V : Val]
abbrev RelationInput := Fin 3 ⊕ Fin V.a
abbrev LocalRelation := ((Fin 3 → F) → SignType) ⊕ V.Index7 × (F → F) × (Fin V.a → F → F)
def LocalRelation.ev (f : LocalRelation) (v : RelationInput → F) : LaurentPoly :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def hasSizeBound {ι : Type} (s : ℕ) (Φ : (ι → F) → LaurentPoly) : Prop :=
  ∃ (A natSmulCancels : Type) (_ : Fintype A) (_ : Fintype natSmulCancels) (arg : natSmulCancels → RelationInput →
      ι ⊕ A) (rel : natSmulCancels → LocalRelation),
    card A ≤ s ∧ card natSmulCancels ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def hasTranslationInvariantSize {T : ℕ} {ι : Type} (s : ℕ) (Θ : (BinaryVector T → ι → F) → LaurentPoly) : Prop :=
  ∃ (A natSmulCancels : Type) (_ : Fintype A) (_ : Fintype natSmulCancels) (arg : natSmulCancels → RelationInput →
      BinaryVector T × (ι ⊕ A)) (rel : natSmulCancels → LocalRelation),
    card A ≤ s ∧ card natSmulCancels ≤ s ∧ ∀ x, Θ x = ∑ u : BinaryVector T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def hasFamilySizeWithAdvice {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (BinaryVector T → ι → F) → LaurentPoly) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (BinaryVector T → D ⊕ ι → F) → LaurentPoly) (d : I → BinaryVector T → D →
      F), card D ≤ α ∧ hasTranslationInvariantSize s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev hasSizeWithAdvice {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (BinaryVector T → ι → F) → LaurentPoly) : Prop :=
    hasFamilySizeWithAdvice s α fun _ : Unit => Φ

abbrev LatticeExpression (l : ℕ) := BinaryVector l → F
def hasCubeInputSize {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → LatticeExpression l) → LaurentPoly) : Prop :=
  hasSizeBound s fun x : ι × BinaryVector l → F => f fun i p => x (i, p)
end

abbrev hasPlainSizeBound {ι : Type} (s : ℕ) (Φ : (ι → F) → LaurentPoly) : Prop := @hasSizeBound Val.empty2 ι s Φ
def hasGraphSizeBound {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  hasPlainSizeBound s fun x : ι ⊕ κ → F => indicator2 ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end AuxiliaryTheory.SignedSumProduct
