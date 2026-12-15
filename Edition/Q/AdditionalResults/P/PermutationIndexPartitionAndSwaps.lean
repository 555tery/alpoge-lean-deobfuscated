/- Reading edition
Partitions permutation indices into a residual class and two tagged classes, defines
involutive coordinate swaps, and assigns permutations to the resulting indices.
-/

module
public import Q.AdditionalResults.P.PermutationLiftsAndCountingEstimates
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace FiniteConstructions
open Finset TensorRestrictions
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D depth4 X : Type} [Fintype D] [Fintype depth4]

abbrev ExtendedLabel (D depth4 : Type) := (Bool × D × D) ⊕ depth4
abbrev TaggedIndex (D depth4 : Type) := D × D × D × depth4
abbrev ResidualIndex (D depth4 : Type) := {k : D × ExtendedLabel D depth4 × ExtendedLabel D depth4 // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def falseTaggedIndex (g : TaggedIndex D depth4) : D × ExtendedLabel D depth4 × ExtendedLabel D depth4 :=
    (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def trueTaggedIndex (g : TaggedIndex D depth4) : D × ExtendedLabel D depth4 × ExtendedLabel D depth4 :=
    (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma index_partition_bijective : (Sum.elim Subtype.val (Sum.elim falseTaggedIndex trueTaggedIndex) :
    ResidualIndex D depth4 ⊕ TaggedIndex D depth4 ⊕ TaggedIndex D depth4 →
        D × ExtendedLabel D depth4 × ExtendedLabel D depth4).Bijective := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) (⟨a', ha'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩) h <;>
      simp [falseTaggedIndex, trueTaggedIndex] at h ⊢ <;> grind
  · rintro ⟨k, ⟨_ | _, t, u⟩ | a, b | b⟩
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, k, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (k, t, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def swapLabel : Bool → ExtendedLabel D depth4 → ExtendedLabel D depth4
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma swapLabel_twice (b) (l : ExtendedLabel D depth4) : swapLabel b (swapLabel b l) =
    l := by cases b <;> rcases l with ⟨s, t, u⟩ | _ <;> rfl
@[simp] lemma swapLabel_inr (b) (l : depth4) : swapLabel (D := D) b (.inr l) = .inr l := by cases b <;> rfl
def swapResidualIndex (b b' : Bool) (k : ResidualIndex D depth4) : ResidualIndex D depth4 := ⟨(k.1.1,
    swapLabel b k.1.2.1, swapLabel b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma swapResidualIndex_involutive (b : Bool) (b' : D → Bool) : Function.Involutive fun k : ResidualIndex D depth4 =>
    swapResidualIndex b (b' k.1.1) k :=
  fun k => by simp [swapResidualIndex]
def extendedKey (π : D → Equiv.Perm X) : ExtendedLabel D depth4 → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def coordinateFamily (g : TaggedIndex D depth4) : Fin 4 → ExtendedLabel D depth4 := ![(falseTaggedIndex g).2.1,
    (trueTaggedIndex g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def fourPermutations (π : D → Equiv.Perm X) (g : TaggedIndex D depth4) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def endpointPermutation (π : D → Equiv.Perm X) : ResidualIndex D depth4 ⊕ TaggedIndex D depth4 → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (extendedKey π k.1.2.2 * π k.1.1) (extendedKey π k.1.2.1)) fun g b => π (cond b g.2.1 g.1)

end
end FiniteConstructions
