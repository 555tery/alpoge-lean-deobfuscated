/- Reading edition
Defines a ZMod 2 valued indicator of propositions, a predicate for functions that depend
on a single coordinate with closure lemmas, and an injective binary encoding of bit
vectors into numbers below 2ⁿ.
-/

module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Count
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Q.AdditionalResults.F.FieldOfTwoElements
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic

@[expose] public section

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

noncomputable def indicator2 (p : Prop) : F := if p then 1 else 0
lemma indicator_eq_one_eq_self (a : F) : indicator2 (a = 1) = a := by
  have : ∀ a : F, a ≠ 1 → 0 = a := by decide
  unfold indicator2; split_ifs with h
  exacts [h.symm, this a h]

def DependsOnOneCoord {ι : Type} (f : (ι → F) → F) : Prop := ∃ i φ, ∀ x, f x = (φ : F → F) (x i)

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → F}
lemma DependsOnOneCoord.coord3 (i : ι) : DependsOnOneCoord fun x => x i := ⟨i, id, fun _ => rfl⟩
lemma DependsOnOneCoord.const [Nonempty ι] (c : F) : DependsOnOneCoord fun _ : ι → F => c := ⟨Classical.arbitrary ι,
    fun _ => c, fun _ => rfl⟩
lemma DependsOnOneCoord.map (h : DependsOnOneCoord Φ) (ψ : F → F) : DependsOnOneCoord fun x => ψ (Φ x) :=
  let ⟨i, φ, e⟩ := h; ⟨i, ψ ∘ φ, fun x => congrArg ψ (e x)⟩
lemma DependsOnOneCoord.reindex2 (h : DependsOnOneCoord Φ) (r : ι → κ) : DependsOnOneCoord fun x : κ → F => Φ fun i => x (r i) :=
  let ⟨i, φ, e⟩ := h; ⟨r i, φ, fun _ => e _⟩
lemma DependsOnOneCoord.dite2 {p : Prop} {dp : Decidable p} {f : p → (ι → F) → F} {g : ¬ p → (ι → F) →
    F} (hf : ∀ h, DependsOnOneCoord (f h))
    (hg : ∀ h, DependsOnOneCoord (g h)) : DependsOnOneCoord fun x => if h : p then f h x else g h x := by
  by_cases h : p <;> simp only [h, dite_true, dite_false]
  exacts [hf _, hg _]

def binaryEncode {n : ℕ} (a : Fin n → F) : ℕ := finFunctionFinEquiv (m := 2) a
lemma binaryEncode_lt_two_pow {n} (a : Fin n → F) : binaryEncode a < 2 ^ n := Fin.is_lt _
lemma binaryEncode_eq_sum {n} (a : Fin n → F) : binaryEncode a = ∑ i, (a i).val * 2 ^ (i : ℕ) := rfl
lemma binaryEncode_injective {n} : Function.Injective (binaryEncode (n := n)) := fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

end Comp
