/- Reading edition
Defines irreducible closed sets, chain dimension and defect-optimal subsets, and shows
optimal subsets pull back along a map compatible with closed and special families.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.OptimalityTransfer
open Set

theorem finite_and_card_bound_of_rank_lt {α : Type} {levelPred : ℕ → α → Prop} {C : ℕ → ℕ} {O T : α → Set α} {P : α → Prop} {r : α → ℕ} {a : ℕ} (le : ∀ x, x ≤ C x)
    (hMono26 : ∀ {b b' Y}, b ≤ b' → levelPred b Y → levelPred b' Y) (unmatched_card_bound_of_mixing : ∀ b Z, levelPred b Z → (O Z).Finite ∧ (O Z).ncard ≤ C b ∧ ∀ W ∈ O Z, levelPred (C b) W)
    (st : ∀ b Y, a ≤ b → P Y → levelPred b Y → T Y ⊆ O Y ∨ ∃ Z, levelPred b Z ∧ (∀ W ∈ O Z, P W ∧ r W < r Y) ∧ T Y ⊆ ⋃ W ∈ O Z, T W) (d : ℕ) :
    ∀ b Y, a ≤ b → P Y → levelPred b Y → r Y < d → (T Y).Finite ∧ (T Y).ncard ≤ C^[d] b ^ d ∧ ∀ W ∈ T Y, levelPred (C^[d] b) W := by
  induction d with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro b Y l p c h
    have k : C b ≤ C^[d + 1] b := Function.id_le_iterate_of_id_le le d (C b)
    rcases st b Y l p c with s | ⟨Z, z, u, s⟩
    · obtain ⟨f1, f2, hUnmatched⟩ := unmatched_card_bound_of_mixing b Y c
      exact ⟨f1.subset s, (ncard_le_ncard s f1).trans (f2.trans (k.trans (Nat.le_self_pow d.succ_ne_zero _))), fun W m => hMono26 k (hUnmatched W (s m))⟩
    obtain ⟨f1, f2, hUnmatched⟩ := unmatched_card_bound_of_mixing b Z z
    have i := fun W m => ih _ W (l.trans (le b)) (u W m).1 (hUnmatched W m) ((u W m).2.trans_le (Nat.le_of_lt_succ h))
    have f := f1.biUnion fun W m => (i W m).1
    refine ⟨f.subset s, (ncard_le_ncard s f).trans ?_, fun W m => let ⟨V, v, n⟩ := mem_iUnion₂.1 (s m); (i V v).2.2 W n⟩
    lift O Z to Finset α using f1 with t
    rw [ncard_coe_finset] at f2
    rw [pow_succ']
    exact (Finset.set_ncard_biUnion_le t T).trans ((Finset.sum_le_card_nsmul _ _ _ fun W m => (i W m).2.1).trans
      (Nat.mul_le_mul_right _ (f2.trans k)))

section
variable {A : Type} (approxClosure SubFamily : Set A → Prop)
def IsIrreducibleClosed (W : Set A) : Prop := approxClosure W ∧ W.Nonempty ∧ ∀ Y Z, approxClosure Y → approxClosure Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chainDim (W : Set A) : ℕ := sSup {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, IsIrreducibleClosed approxClosure (c i) ∧ c i ⊆ W}
def dimensionDefect (W : Set A) : ℤ := (sInf {n | ∃ S, SubFamily S ∧ W ⊆ S ∧ chainDim approxClosure S = n} : ℕ) - (chainDim approxClosure W : ℤ)
def IsOptimal (V W : Set A) : Prop := IsIrreducibleClosed approxClosure W ∧ W ⊆ V ∧ ∀ W', IsIrreducibleClosed approxClosure W' → W ⊂ W' → W' ⊆ V → dimensionDefect approxClosure SubFamily W < dimensionDefect approxClosure SubFamily W'
end
def restrictedPreimage {A B : Type} (X : Set A) (τ : A → B) (Z : Set B) : Set A := {x ∈ X | τ x ∈ Z}

theorem first_joint_of_inputs {A B : Type} {X : Set A} {τ : A → B} {approxClosure SubFamily : Set A → Prop} {closedPred specialSet : Set B → Prop} {S : Set B}
    (down2 : ∀ Z, closedPred Z → approxClosure (restrictedPreimage X τ Z)) (up : ∀ Y, approxClosure Y → ∃ Z, closedPred Z ∧ Z ⊆ S ∧ restrictedPreimage X τ Z = Y)
    (h : ∀ Z Z', closedPred Z → closedPred Z' → Z ⊆ S → restrictedPreimage X τ Z ⊆ restrictedPreimage X τ Z' → Z ⊆ Z') (e0 : closedPred ∅) (un : ∀ Y Z, closedPred Y → closedPred Z → closedPred (Y ∪ Z))
    (sp : ∀ Y, SubFamily Y ↔ ∃ T, specialSet T ∧ T ⊆ S ∧ Y = restrictedPreimage X τ T) (hS : specialSet S) (c0 : ∀ T, specialSet T → closedPred T)
    (s0 : ∀ W, IsIrreducibleClosed closedPred W → ∃ T, IsLeast {T | specialSet T ∧ W ⊆ T} T) (scaled_second_constant_le_aux : ∀ W W', W ⊆ W' → chainDim closedPred W ≤ chainDim closedPred W')
    {V : Set B} (v1 : closedPred V) (v2 : V ⊆ S) : {Y | IsOptimal approxClosure SubFamily (restrictedPreimage X τ V) Y} ⊆ restrictedPreimage X τ '' {W | IsOptimal closedPred specialSet V W} := by
  have hMono26 : ∀ {Z Z'}, Z ⊆ Z' → restrictedPreimage X τ Z ⊆ restrictedPreimage X τ Z' := fun u x m => ⟨m.1, u m.2⟩
  have lt : ∀ {Z Z'}, closedPred Z → closedPred Z' → Z ⊆ S → Z' ⊆ S → (restrictedPreimage X τ Z ⊂ restrictedPreimage X τ Z' ↔ Z ⊂ Z') := fun a b c d =>
    and_congr ⟨h _ _ a b c, hMono26⟩ (not_congr ⟨h _ _ b a d, hMono26⟩)
  have s1 : ∀ W, IsIrreducibleClosed closedPred W → W ⊆ S → IsIrreducibleClosed approxClosure (restrictedPreimage X τ W) := fun W w c =>
    ⟨down2 W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 e0 c (fun y m => (u ⟨y, m⟩).elim) hx, fun Y Z y z u => by
      obtain ⟨Y, hYProp, -, rfl⟩ := up Y y
      obtain ⟨Z, hZProp, -, rfl⟩ := up Z z
      exact (w.2.2 Y Z hYProp hZProp (h W _ w.1 (un _ _ hYProp hZProp) c fun x m => ⟨m.1, (u m).imp (·.2) (·.2)⟩)).imp hMono26 hMono26⟩
  have s2 : ∀ Y, IsIrreducibleClosed approxClosure Y → ∃ W, IsIrreducibleClosed closedPred W ∧ W ⊆ S ∧ restrictedPreimage X τ W = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.elim fun x m => ⟨_, m.2⟩, fun Y Z a b u => (y.2.2 _ _ (down2 Y a) (down2 Z b) fun x m =>
      (u m.2).imp (⟨m.1, ·⟩) (⟨m.1, ·⟩)).imp (h _ _ w a c) (h _ _ w b c)⟩, c, rfl⟩
  have hChainDimEq : ∀ Z, closedPred Z → Z ⊆ S → chainDim approxClosure (restrictedPreimage X τ Z) = chainDim closedPred Z := fun Z z c => congrArg sSup (Set.ext fun n =>
    ⟨fun ⟨k, hkInj, hkSpec4⟩ => by
      choose W hWProps hWSpec15 hWEq15 using fun i => s2 _ (hkSpec4 i).1
      exact ⟨W, fun i i' u => (lt (hWProps i).1 (hWProps i').1 (hWSpec15 i) (hWSpec15 i')).1 (by rw [hWEq15, hWEq15]; exact hkInj u),
        fun i => ⟨hWProps i, h _ _ (hWProps i).1 z (hWSpec15 i) (by rw [hWEq15]; exact (hkSpec4 i).2)⟩⟩,
    fun ⟨k, hkInj, hkSpec4⟩ => ⟨fun i => restrictedPreimage X τ (k i), fun i i' u => (lt (hkSpec4 i).1.1 (hkSpec4 i').1.1 ((hkSpec4 i).2.trans c)
      ((hkSpec4 i').2.trans c)).2 (hkInj u), fun i => ⟨s1 _ (hkSpec4 i).1 ((hkSpec4 i).2.trans c), hMono26 (hkSpec4 i).2⟩⟩⟩)
  have hClosureEq : ∀ W, IsIrreducibleClosed closedPred W → W ⊆ S → dimensionDefect approxClosure SubFamily (restrictedPreimage X τ W) = dimensionDefect closedPred specialSet W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, hSubS⟩ := s0 W w
    have hTSubS : T ⊆ S := hSubS ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, SubFamily Y ∧ restrictedPreimage X τ W ⊆ Y ∧ chainDim approxClosure Y = n} (chainDim closedPred T) :=
      ⟨⟨_, (sp _).2 ⟨T, t1, hTSubS, rfl⟩, hMono26 t2, hChainDimEq T (c0 T t1) hTSubS⟩, by
        rintro _ ⟨Y, y, hYMem, rfl⟩
        obtain ⟨T', u1, hSub18, rfl⟩ := (sp Y).1 y
        rw [hChainDimEq T' (c0 T' u1) hSub18]
        exact scaled_second_constant_le_aux _ _ (hSubS ⟨u1, h _ _ w.1 (c0 T' u1) c hYMem⟩)⟩
    have b : IsLeast {n | ∃ T, specialSet T ∧ W ⊆ T ∧ chainDim closedPred T = n} (chainDim closedPred T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, hSub18, rfl⟩; exact scaled_second_constant_le_aux _ _ (hSubS ⟨u1, hSub18⟩)⟩
    rw [dimensionDefect, dimensionDefect, a.csInf_eq, b.csInf_eq, hChainDimEq W w.1 c]
  intro Y y
  obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
  refine ⟨W, ⟨w, h _ _ w.1 v1 c y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
  rw [← hClosureEq W w c, ← hClosureEq W' w' (u'.trans v2)]
  exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (hMono26 u')

end PureShimuraBounds2.B.OptimalityTransfer
