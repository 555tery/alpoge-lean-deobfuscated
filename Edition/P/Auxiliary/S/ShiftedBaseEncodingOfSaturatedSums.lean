/- Reading edition
Encodes operators and variable references by shifted bases and proves that the consistent
block sum equals the sum of operator products over saturated assignments.
-/

module

public import P.Auxiliary.D.DyadicProductsOfShiftedBaseFunctions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DyadicPortRouting
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n bitCount : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a + 1)) (cd : 𝓜.squareCoords → Fin bitCount → F)

lemma selected_shifted_base_zero_eq_one {cd : 𝓜.squareCoords → Fin bitCount → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → LatticeExpression l) : selectedShiftedBase e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma exists_shifted_base_encoding (Λ : Type) (f : (Λ → LatticeExpression l) → LaurentPoly) :
    ∃ (baseSelection : Fin bitCount → F) (sh : Fin (a + 1) × Fin l → F) (shiftSelection : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.FieldInequalityAt Λ f → ∀ w, f w = selectedShiftedBase e cd baseSelection sh fun r =>
          (shiftSelection r).elim 0 w := by
  by_cases h : 𝓜.FieldInequalityAt Λ f
  swap
  · exact ⟨0, 0, fun _ => none, fun _ h' => absurd h' h⟩
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨cd k, fun p => Function.extend (e k) sh 0 p.1 p.2, Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [selectedShiftedBase, Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm, ite_eq_left rfl, h]
  simp only [(e k).injective.extend_apply]

def operatorBaseCode {Λ : Type} (f : (Λ → LatticeExpression l) → LaurentPoly) : Fin bitCount → F :=
    (exists_shifted_base_encoding e cd Λ f).choose
def operatorShift {Λ : Type} (f : (Λ → LatticeExpression l) → LaurentPoly) : Fin (a + 1) × Fin l → F :=
    (exists_shifted_base_encoding e cd Λ f).choose_spec.choose
def operatorArgument {Λ : Type} (f : (Λ → LatticeExpression l) → LaurentPoly) : Fin (a + 1) → Option Λ :=
  (exists_shifted_base_encoding e cd Λ f).choose_spec.choose_spec.choose
lemma operator_eq_selected_shifted_base {Λ : Type} {f : (Λ → LatticeExpression l) → LaurentPoly} (hc :
    cd.Injective) (h : 𝓜.FieldInequalityAt Λ f) (w : Λ → LatticeExpression l) :
    f w = selectedShiftedBase e cd (operatorBaseCode e cd f) (operatorShift e cd f) fun r => (operatorArgument e cd f r).elim 0 w :=
  (exists_shifted_base_encoding e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → LatticeExpression l) → LaurentPoly)

def portOutput : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def act2 (b : Bool) (j : C ⊕ Λ) : Prop := cond b (portOutput st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def activeArgument (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (operatorArgument e cd (op c) r).map st = some none then none else operatorArgument e cd (op c) r) some
def portEncoding (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : ShiftedBaseIndex bitCount l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => operatorBaseCode e cd (op c)) 0) (Sum.elim (j.elim (fun c => operatorShift e cd (op c)) 0)
    fun p => cn (activeArgument e cd st op j p.1) p.2)

lemma active_argument_ne_absent {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : act2 st op b j) (r : Fin (a + 1)) :
    activeArgument e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [activeArgument, Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d, hi] at q
  · rintro ⟨⟩
    cases b <;> simp [act2, portOutput, hi] at hj

lemma decode_operator_port {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.FieldInequalityAt Λ (op c))
    {w : Λ → LatticeExpression l}
    (hw : ∀ i, st i = none → w i = 0) :
    selectedShiftedBase e cd (fun k => portEncoding e cd st op cn (.inl c) (.inl k)) (fun k =>
        portEncoding e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (activeArgument e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [operator_eq_selected_shifted_base e cd hc h]
  refine congrArg (selectedShiftedBase e cd _ _) (funext fun r => ?_)
  simp only [activeArgument, Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i, hi, hs⟩ := Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl

variable {StateSequenceIndex ShiftIndex : Type} [Fintype StateSequenceIndex] [Fintype ShiftIndex] (stateLabel :
    StateSequenceIndex → Option (C ⊕ Λ)) (shiftLabel : ShiftIndex → Option (C ⊕ Λ))

def routedArgument : StateSequenceIndex × Fin (a + 1) ⊕ ShiftIndex → Option Λ :=
  Sum.elim (fun j => (stateLabel j.1).bind (activeArgument e cd st op · j.2)) fun s => (shiftLabel s).bind (activeArgument e cd st op · 0)

lemma unused_argument_iff_absent (hi : ∀ j, act2 st op false j ↔ ∃ s, stateLabel s = some j) (ho : ∀ j,
    act2 st op true j ↔ ∃ s, shiftLabel s = some j)
    (i : Λ) : (∀ j, routedArgument e cd st op stateLabel shiftLabel j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun H => ?_⟩
  · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [routedArgument, hs, activeArgument])
  · rintro (⟨s, r⟩ | s) H' <;> obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.1 H'
    · exact active_argument_ne_absent e cd st op H ((hi j).2 ⟨_, hj⟩) _ hn
    · exact active_argument_ne_absent e cd st op H ((ho j).2 ⟨_, hj⟩) _ hn

lemma prod_decoded_inputs_eq_prod_operators [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.FieldInequalityAt Λ (op c)) (hi : ∀ j, act2 st op false j ↔ ∃ s, stateLabel s = some j)
    (hu : ∀ s s' j, stateLabel s = some j → stateLabel s' = some j → s = s') {w : Λ → LatticeExpression l} (hw : ∀ i,
        st i = none → w i = 0) :
    ∏ s, selectedShiftedBase e cd (fun k => (stateLabel s).elim 0 (portEncoding e cd st op cn) (.inl k))
      (fun k => (stateLabel s).elim 0 (portEncoding e cd st op cn) (.inr (.inl k)))
      (fun r => (routedArgument e cd st op stateLabel shiftLabel (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  refine (prod_congr rfl fun s _ => ?_).trans ((prod_option_elim_of_unique_fibers stateLabel (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [routedArgument, Sum.elim_inl]
    rcases hs : stateLabel s with _ | c | i
    · exact selected_shifted_base_zero_eq_one e h0 _ _
    · exact decode_operator_port e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
    · exact selected_shifted_base_zero_eq_one e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s, hs, fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc

lemma saturated_iff_zero_and_outputs (ho : ∀ j, act2 st op true j ↔ ∃ s, shiftLabel s = some j) (x : T →
    LatticeExpression l) (w : Λ → LatticeExpression l) :
    (∀ i, IsSaturated2 x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((shiftLabel s).bind (portOutput st)).elim 0 x = (routedArgument e cd st op stateLabel shiftLabel (.inr s)).elim 0 w := by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi, IsSaturated2] using H i, fun s => ?_⟩, fun H i => ?_⟩
  · rcases hs : shiftLabel s with _ | c | i
    · simp [routedArgument, hs]
    · simpa [act2, portOutput] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩
      have h2 := H i
      rcases d : st i with _ | _ | _ <;> simp_all [act2, portOutput, IsSaturated2, routedArgument, activeArgument]
  · rcases d : st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [act2, portOutput, d])
      simpa [routedArgument, hs, portOutput, d, activeArgument, IsSaturated2, eq_comm] using H.2 s

lemma consistent_block_sum_eq_saturated_sum [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n →
    F)} (hComparison5 : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.FieldInequalityAt Λ (op c))
    (hi : ∀ j, act2 st op false j ↔ ∃ s, stateLabel s = some j) (ho : ∀ j, act2 st op true j ↔ ∃ s, shiftLabel s = some j)
    (hu : ∀ s s' j, stateLabel s = some j → stateLabel s' = some j → s = s') (x : T → LatticeExpression l) :
    consistentBlockSum e cd (fun s => (stateLabel s).elim 0 (portEncoding e cd st op cn))
      (fun s k => (shiftLabel s).elim 0 (portEncoding e cd st op cn) (.inr (.inr (0, k)))) (fun s =>
          ((shiftLabel s).bind (portOutput st)).elim 0 x) =
      ∑ w, indicator2 (∀ i, IsSaturated2 x (st i) (w i)) * ∏ c, op c w := by
  have e1 : ∀ (o : Option (C ⊕ Λ)) r, (fun k => o.elim 0 (portEncoding e cd st op cn) (.inr (.inr (r, k)))) =
      cn (o.bind (activeArgument e cd st op · r)) := by
    rintro (_ | _) _
    · exact hComparison5.symm
    · rfl
  have e2 : Sum.elim (fun (j : StateSequenceIndex × _) k => (stateLabel j.1).elim 0 (portEncoding e cd st op cn) (.inr (.inr (j.2, k))))
      (fun s k => (shiftLabel s).elim 0 (portEncoding e cd st op cn) (.inr (.inr (0, k)))) =
      fun j => cn (routedArgument e cd st op stateLabel shiftLabel j) := by
    ext1 (_ | _) <;> exact e1 ..
  rw [consistentBlockSum, e2]
  simp only [consistent_iff_exists_assignment hComparison5, unused_argument_iff_absent e cd st op stateLabel shiftLabel hi ho]
  simp only [saturated_iff_zero_and_outputs e cd st op stateLabel shiftLabel ho, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine (sum_indicator_eq_of_bij_on (fun w j => (routedArgument e cd st op stateLabel shiftLabel (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w, H.1, fun _ => rfl, H.2⟩, prod_decoded_inputs_eq_prod_operators e cd st op stateLabel shiftLabel hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w, h1, h2, h3⟩ => ?_).symm
  · by_cases hs : st i = none
    · rw [H.1 i hs, H'.1 i hs]
    · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
      simpa [routedArgument, hs, activeArgument] using congrFun d (s, 0)
  · cases funext h2
    exact ⟨w, ⟨h1, h3⟩, rfl⟩

end
end AuxiliaryTheory.SignedSumProduct.DyadicPortRouting
