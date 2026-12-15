/- Reading edition
Builds decoder and vertex entries as signed monomials from an expansion, bounds their
exponents, and shows the resulting template's combined tensor equals the expansion term by
term.
-/

module

public import P.Auxiliary.F.FlipActionTensorTemplates

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.GroupTensor
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G StepIndex IsPlaneNorm L Y X : Type} [Fintype H] [Fintype G] [Fintype StepIndex] [Fintype IsPlaneNorm]
    [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def HasSignTensorRepresentation (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (incidentEdge2 fl v p.1, p.2)) : ℤ)

lemma edge_dimension_bound_of_factorization {Λ : Type} {M : ℕ} {alpha_add_three_le_two_pow_I_two : DecidableEq H}
    {one_le_second_constant : Fintype (H × G)}
    {scaled_second_constant_le_aux : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @IsSignNetwork H (H × G) _ alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux
        (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (labelMap : (L → F) → Λ) : HasSignTensorRepresentation Y fl (fun y v => labelMap fun l => y (v, l)) t := by
  obtain ⟨A, h1, h2⟩ := h
  let equivFin : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v x w => A v (labelMap x) fun p => equivFin fun k => w ((decide (p.1 ≠ v), p.2), k), fun y => ?_⟩
  rw [h2]
  refine (sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => equivFin)) (by simp) fun u _ => ?_).symm
  refine prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ ?_)
  rintro ⟨a, i⟩ ⟨b, hb⟩
  refine congrArg equivFin (funext fun k => congrArg u (Prod.ext (Prod.ext ?_ rfl) rfl))
  by_cases ha : a = v
  · simp [incidentEdge2, ha]
  · cases b
    · exact absurd hb ha
    · have : fl i a = v := hb
      subst this
      simp [incidentEdge2, ha]

lemma mono_sign_mul (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : LaurentPoly) * mono j (1, a) := by
  rcases s with _ | _ | _ <;> simp [mono]
lemma mono_sign_zero (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : LaurentPoly) := by
  rw [mono_sign_mul]; simp [mono, ← AddMonoidAlgebra.one_def]
def signOf (p : Prop) : SignType := if p then 1 else 0
lemma mono_sign_of_prop (j : ℕ) (p : Prop) : mono j (signOf p, 0) = indicator2 p := by
  by_cases h : p <;> simp [mono_sign_zero, signOf, h]
lemma extend_mem {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]
  split_ifs
  exacts [hg _, he _]

variable (B : SignedDigitExpansion X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) →
    X) (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def decoderEntry (u : (TriBits ⊕ IsPlaneNorm) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (encodeState nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (signOf (I (toX fun p => u (.inr p))), 0) fun d => B.decodeEntry lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def vertexEntry (v : H) (u : (TriBits ⊕ IsPlaneNorm) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (encodeState nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (signOf (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma decoder_entry_abs_le {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(decoderEntry lo hi B I toX nm u).2| ≤ D := by
  rw [decoderEntry]
  split_ifs
  · refine extend_mem (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2
      fin_cases c <;> simp [SignedDigitExpansion.decodeEntry, abs_le] <;> omega
  · simp
lemma vertex_entry_abs_le {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(vertexEntry B nm v₀ A v u).2| ≤ D := by
  refine extend_mem (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
  rintro (j | o)
  · simp only [Sum.elim_inl]
    split_ifs <;> simp [h]
  · simp

def block2 (j : ℕ) : ControlTemplate H G IsPlaneNorm L Y where
  checkPoly u := mono j (decoderEntry lo hi B I toX nm u)
  stepPoly v u := mono j (vertexEntry B nm v₀ A v u)
  good c y h := by simp [decoderEntry, h, mono_sign_zero]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (incidentEdge2 fl v p.1, p.2)) : ℤ))

include hA in
lemma sum_matrix_block_encode (j : ℕ) (st : ExpansionTermIndex J z) (y : H × L → F) :
    ∑ u, (block2 lo hi B I toX nm v₀ A j).matrixBlock fl (encodeState nm st) y u = B.term lo hi j I (toX y) st := by
  simp only [ControlTemplate.matrixBlock, block2, decoderEntry, vertexEntry, Sum.elim_inl, Sum.elim_inr,
      (encode_state_injective nm).extend_apply, encode_state_flag_eq_one_iff, ← mul_sum]
  rcases st with a | o
  · have : ¬ MatchesTermFlag (J := J) (z := z) (.inl a) (.inr true) := fun h => h a rfl
    simp only [this, ite_false, mono_sign_zero, Sum.elim_inl, SignedDigitExpansion.term, hA]
    push_cast
    rw [SignType.coe_one, one_mul, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_congr rfl fun v _ => mono_sign_mul _ _ _, prod_mul_distrib,
      prod_eq_single (f := fun v => mono j (1, _)) v₀ (fun v _ hNe => by simp [hNe, mono_sign_zero]) (by simp)]
    simp
  · have : MatchesTermFlag (J := J) (z := z) (.inr o) (.inr true) := nofun
    simp only [this, ite_true, Sum.elim_inr, mono_sign_of_prop, prod_boolIndicator]
    have key : ∀ u : (H × G) × Y → F, (∀ v (p : (Bool × G) × Y), u (incidentEdge2 fl v p.1, p.2) = 0) ↔ u = 0 := fun u =>
      ⟨fun h => funext fun q => h q.1.1 ((false, q.1.2), q.2), fun h _ _ => by simp [h]⟩
    simp only [key]
    rw [sum_indicator_unique (p := True) (by simp) (by simp), boolIndicator_true, mul_one]
    rcases o with _ | d
    exacts [mono_sign_of_prop _ _, rfl]

lemma sum_matrix_block_of_not_encoded (j : ℕ) {c : TriBits ⊕ IsPlaneNorm → F} (hc : ¬ ∃ st, encodeState nm st = c) (y : H × L → F) :
    ∑ u, (block2 lo hi B I toX nm v₀ A j).matrixBlock fl c y u = 0 := by
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v₀) ?_)
  simp only [block2, vertexEntry, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc]
  simp [mono]

include hA in
lemma combined_tensor_eq_expansion (j : ℕ) (s : TriState) (x : StepIndex → H × L → F) :
    (block2 lo hi B I toX nm v₀ A j).combinedTensor fl κ s x = B.evaluate lo hi j κ I (fun b => toX (x b)) s := by
  rw [ControlTemplate.combinedTensor, sum_admissible_flags_eq nm s (fun b c =>
      ∑ u, (block2 lo hi B I toX nm v₀ A j).matrixBlock fl c (x b) u)
    fun b c hc => sum_matrix_block_of_not_encoded lo hi B I toX nm v₀ A fl j hc _]
  simp only [sum_matrix_block_encode lo hi B I toX nm v₀ A fl hA, SignedDigitExpansion.evaluate]

end
end AuxiliaryTheory.SignedSumProduct.GroupTensor
