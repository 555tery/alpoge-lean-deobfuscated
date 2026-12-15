/- Reading edition
Develops size bounds under input conditions and applies them to checking values exchanged
by the unique pairing of equal labels with opposite flags.
-/

module

public import P.Auxiliary.S.SmallCircuitsForArithmeticChecks

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Coloring
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def SubmoduleModel (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → LaurentPoly, hasPlainSizeBound s Φ ∧ ∀ x, P x → Φ x = indicator2 (q x)

lemma SubmoduleModel.of_dist_le2 (h : hasPlainSizeBound s fun x => indicator2 (p x)) (e : ∀ x, P x → (p x ↔
    q x)) : SubmoduleModel P s q :=
  ⟨_, h, fun x hx => bool_indicator_congr (e x hx)⟩

lemma SubmoduleModel.mono (h : SubmoduleModel P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x →
    (q x ↔ q' x)) : SubmoduleModel P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, of_size_le h1 hs, fun x hx => (h2 x (hP x hx)).trans (bool_indicator_congr (e x hx))⟩

lemma SubmoduleModel.and_intro (h : SubmoduleModel P s p) (h' : SubmoduleModel (fun x => P x ∧
    p x) s' q) : SubmoduleModel P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, hPsiBound, hPsiEq⟩ := h'
  refine ⟨_, h1.mul hPsiBound, fun x hx => ?_⟩
  rw [h2 x hx, bool_indicator_and]
  by_cases hp : p x
  · rw [hPsiEq x ⟨hx, hp⟩]
  · simp [hp]

lemma SubmoduleModel.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : SubmoduleModel (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : SubmoduleModel P (card B + s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, sum_aux_vars h1, fun x hx => ?_⟩
  rw [← SignedSumProduct.Carry2.sum_indicator_eq_mul (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx

lemma coordinate_eq_indicator_size (h : hasPlainSizeBound s fun x => indicator2 (P x)) {o : (ι → F) → F} (ho : DependsOnOneCoord o) :
    hasPlainSizeBound (10 * s + 2) fun x => indicator2 (o x = indicator2 (P x)) := by
  have v : DependsOnOneCoord fun z : ι ⊕ Unit → F => z (.inr ()) := .coord3 _
  refine congr_fun2 (of_size_le (sum_aux_vars ((hasSizeBound.val (ho.reindex2 Sum.inl) v v fun a b _ =>
    if a = 1 then indicator2 (b = 1) else if b = 1 then -1 else 1).mul (conditional_rule _ _ _ _ v (reindex_vars h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
  rcases zmod2_eq_zero_or_one (o x) with a | a <;> by_cases b : P x <;> simp [a, b]

lemma graph_size_mono {g : (ι → F) → κ → F} (h : hasGraphSizeBound s g) (hs : s ≤ s') : hasGraphSizeBound s' g := of_size_le h hs

lemma SubmoduleModel.total_layout_size_le [Fintype κ] {g : (ι → F) → κ → F} (hP : hasPlainSizeBound s fun x => indicator2 (P x))
    (h : SubmoduleModel (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    hasGraphSizeBound (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v : DependsOnOneCoord fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .coord3 _
  refine congr_fun2 (of_size_le (sum_aux_vars ((coordinate_eq_indicator_size (reindex_vars hP fun i => Sum.inl (Sum.inl i)) v).mul
    (circuit_ite v (reindex_vars h1 Sum.inl) (circuit_indicator_eq (fun k => DependsOnOneCoord.coord3 (Sum.inl
        (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, sum_indicator_eq_mul_right]
  by_cases b : P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]

variable {X CodeBit Kv : Type}

def SquareMatrix (T : X → CodeBit → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace SquareMatrix
variable {T : X → CodeBit → F} {r : X → F} {φ : X → X} (h : SquareMatrix T r φ)
include h
lemma pairing_involutive (x : X) : φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
lemma apply_ne_self (x : X) : φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
lemma target_matches {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have k := (h y _).2 rfl
  rw [← h.pairing_involutive y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.pairing_involutive]
end SquareMatrix

lemma paired_values_conditional_size [Fintype X] [Fintype CodeBit] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι →
    F) → X → CodeBit → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, DependsOnOneCoord (T · z k)) (hr : ∀ z, DependsOnOneCoord (r · z))
    (hWitness : ∀ z k, DependsOnOneCoord (v · z k)) (ho : ∀ z k, DependsOnOneCoord (o · z k)) (φ : (ι → F) → X → X) :
    SubmoduleModel (fun x => SquareMatrix (T x) (r x) (φ x)) (2000 * card X * (card CodeBit + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine SubmoduleModel.of_dist_le2 (of_size_le (consistency_rule ι (X × Bool) (Option CodeBit) Kv (w + 1)
    (fun x z k => k.elim (r x z.1 + cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [hWitness _ _, ho _ _]
  have flip : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  have flip' : ∀ a b : F, a = b + 1 ↔ a ≠ b := by decide
  have tag : ∀ (a b : F) (t u : CodeBit → F),
      ((fun k : Option CodeBit => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.target_matches e.1 e.2]
  · rw [H, e, h.pairing_involutive]
  · rw [H, e]
  · rw [h.target_matches e.1 e.2]

end
end AuxiliaryTheory.SignedSumProduct.Coloring
