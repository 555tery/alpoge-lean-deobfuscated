/- Reading edition
Defines key consistency for active rows, tracks the last active predecessor, and shows
adjacent consistency checks suffice under the interval property, yielding small circuits
computing the indicator.
-/

module

public import P.Auxiliary.S.SumProductReductionCalculus
public import P.Auxiliary.S.SignedReductionsAndSortingChecks
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ReductionCalculus
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {I I' CodeBit Kv : Type} {n : ℕ}

def IsKeyConsistent (X : I → CodeBit ⊕ Option Kv → F) : Prop := ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 →
  (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k)

def IncidenceData [LT I] (T : CodeBit → Prop) (X : I → CodeBit ⊕ Option Kv → F) : Prop := ∀ p q u, p < q → q < u →
  X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def lastActive (X : Fin (n + 1) → CodeBit ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → CodeBit ⊕ Option Kv → F)

lemma lastActive_zero : lastActive X 0 = 0 := rfl
lemma lastActive_succ (p : Fin n) :
    lastActive X p.succ = if X p.succ (.inr none) = 1 then p.succ else lastActive X p.castSucc := rfl

lemma lastActive_spec (q : Fin (n + 1)) :
    lastActive X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ lastActive X q ∧ X (lastActive X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [lastActive_zero]
  | succ q ih =>
    rw [lastActive_succ]
    split_ifs with r
    · exact ⟨le_rfl, fun p l _ => ⟨l, r⟩⟩
    · exact ⟨ih.1.trans q.castSucc_lt_succ.le, fun p l a =>
        ih.2 p (Fin.le_castSucc_iff.2 (l.lt_of_ne fun j => r (j ▸ a))) a⟩

def IsCompatible2 : Prop := ∀ p : Fin n, IsKeyConsistent fun c : Bool => X (cond c p.succ (lastActive X p.castSucc))

lemma adjacent_iff_key_consistent (c : IncidenceData (fun _ => True) X) : IsCompatible2 X ↔ IsKeyConsistent X := by
  refine ⟨fun H p q => ?_, fun H p _ _ => H _ _⟩
  wlog l : p ≤ q generalizing p q
  · exact fun a b t i => (this q p (le_of_not_ge l) b a (fun j => (t j).symm) i).symm
  induction q using WellFoundedLT.induction with | ind q ih => ?_
  obtain rfl | l := l.eq_or_lt
  · simp
  cases q using Fin.cases with | zero => simp at l | succ q => ?_
  intro a b t i
  obtain ⟨f1, f2⟩ := (lastActive_spec X _).2 p (Fin.le_castSucc_iff.2 l) a
  have hIndexLtSucc := (lastActive_spec X _).1.trans_lt q.castSucc_lt_succ
  have g : ∀ j, X p (.inl j) = X (lastActive X q.castSucc) (.inl j) := fun j =>
    f1.eq_or_lt.elim (fun e => e ▸ rfl) fun e => c _ _ _ e hIndexLtSucc a f2 b (fun j _ => t j) j trivial
  exact (ih _ hIndexLtSucc f1 a f2 g i).trans (H q false true f2 b (fun j => (g j).symm.trans (t j)) i)

lemma eq_lastActive_iff (U : Fin (n + 1) → CodeBit ⊕ Option Kv → F) : (∀ p, U p = X (lastActive X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun H => by simp +contextual [H, lastActive_zero, lastActive_succ], fun ⟨a, b⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact a
  | succ p ih =>
    rw [lastActive_succ]
    split_ifs with r
    exacts [funext fun i => (b p i).1 r, (funext fun i => (b p i).2 r).trans ih]
end

variable [Fintype CodeBit] [Fintype Kv]

lemma key_consistency_indicator_bound {ι : Type} (u : Bool → CodeBit ⊕ Option Kv → ι) :
    hasPlainSizeBound (10 ^ 6 * (card CodeBit + card Kv + 2)) fun x => indicator2 (IsKeyConsistent fun c i => x (u c i)) :=
  congr_fun2 (of_size_le (conditional_rule _ _ _ _ (.coord3 (u true (.inr none))) (conditional_rule _ _ _ _
      (.coord3 (u false (.inr none)))
    (reindex_vars (deduction_cost_bound (σ := 1) (by simp)) fun y : Bool × _ => u y.1 y.2))) (by simp; omega))
    fun x => by split_ifs <;> simp [IsKeyConsistent, Deduction2, *]

lemma sizeBound_adjacentConsistency : hasPlainSizeBound (10 ^ 7 * ((n + 1) * (card CodeBit + card Kv + 1)))
    fun x : Fin (n + 1) × (CodeBit ⊕ Option Kv) → F => indicator2 (IsCompatible2 x.curry) := by
  let V := Fin (n + 1) × (CodeBit ⊕ Option Kv)
  have x : ∀ p i, DependsOnOneCoord fun z : V ⊕ V → F => z (.inl (p, i)) := fun _ _ => .coord3 _
  have u : ∀ p i, DependsOnOneCoord fun z : V ⊕ V → F => z (.inr (p, i)) := fun _ _ => .coord3 _
  have start := circuit_indicator_eq (u 0) (x 0)
  have step := indicator_forall fun p : Fin n => indicator_forall fun i => indicator_and
    (atom_relation (x p.succ (.inr none)) (u p.succ i) (x p.succ i) fun r u v => r = 1 → u = v)
    (atom_relation (x p.succ (.inr none)) (u p.succ i) (u p.castSucc i) fun r u v => r ≠ 1 → u = v)
  have test := indicator_forall fun p : Fin n =>
    key_consistency_indicator_bound (ι := V ⊕ V) fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and start step) test) (fun x y =>
      x (lastActive x.curry y.1, y.2)) fun x u => ?_)
    (by simp [V]; nlinarith)
  have e : (u = fun y => x (lastActive x.curry y.1, y.2)) ↔ ∀ p, u.curry p = x.curry (lastActive x.curry p) := by
    simp [funext_iff, V]
  refine (and_congr_left' (e.trans (eq_lastActive_iff ..)).symm).trans (and_congr_right fun a => ?_)
  refine forall_congr' fun p => iff_of_eq (congrArg _ ?_)
  subst a
  ext (_ | _) <;> rfl

lemma exists_sorted_consistency_circuit [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (CodeBit ⊕ Option Kv) → F) → LaurentPoly,
    hasPlainSizeBound (10 ^ 7 * (card I * (card CodeBit + card Kv + 1))) Φ ∧ (∀ x, IsSign (Φ x)) ∧
    ∀ x, IncidenceData (fun _ => True) x.curry → Φ x = indicator2 (IsKeyConsistent x.curry) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨_, of_size_le (reindex_vars (sizeBound_adjacentConsistency (n := n)) (Prod.map o id)) (by rw [e]), fun _ => IsSign.indicator2 _,
    fun x c => bool_indicator_congr ?_⟩
  refine (adjacent_iff_key_consistent _ fun p q u l1 hQLtU => c _ _ _ (o.strictMono l1) (o.strictMono hQLtU)).trans ?_
  exact (o.surjective.forall₂ (p := fun p q => x.curry p (.inr none) = 1 → x.curry q (.inr none) = 1 →
    (∀ t, x.curry p (.inl t) = x.curry q (.inl t)) → ∀ k, x.curry p (.inr k) = x.curry q (.inr k))).symm

end
end AuxiliaryTheory.SignedSumProduct.ReductionCalculus
