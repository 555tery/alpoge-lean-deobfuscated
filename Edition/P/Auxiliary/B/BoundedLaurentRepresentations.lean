/- Reading edition
Defines auxiliary representations with variable and norm bounds and proves closure under
coordinate substitutions, products, summation over assignments, and finite sums.
-/

module

public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → LaurentPoly}

omit [Val] in
lemma sum_unit_assignments (f : (Unit → F) → LaurentPoly) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma auxiliary_space_not_indicator {p : (ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) :
    hasSizeBound (10 * s + 11) fun x => indicator2 (¬ p x) := by
  have v : DependsOnOneCoord fun x : ι ⊕ Unit → F => x (.inr ()) := .coord3 _
  refine (sum_aux_vars (circuit_ite v (representable_one (s := 0)) ((hasSizeBound.val v v v fun _ _ _ =>
      -1).mul (reindex_vars h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [sum_unit_assignments]
  by_cases q : p x <;> simp [q]

lemma sum_one_hot_products [Fintype J] (f : J → LaurentPoly) :
    ∑ e : J → F, indicator2 (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * indicator2 (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one : ∀ p : Prop, (indicator2 p : F) = 1 ↔ p := fun p => by by_cases q : p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (indicator2 (k = j) : F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (bool_indicator_of_true rfl))
  · by_contra hNonzero
    have h1 := of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hNonzero))
    obtain ⟨j, hj⟩ := not_forall.1 (of_indicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hNonzero)))
    have hj := (zmod2_eq_zero_or_one _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q : k = j
    · rw [bool_indicator_of_true q, q, hj]
    · rw [bool_indicator_of_false q, h1 (j, k) (Ne.symm q) hj]
  · rw [bool_indicator_of_true, bool_indicator_of_true, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((bool_indicator_of_true rfl).symm.trans (h j))
    · exact fun q h1 h2 => bool_indicator_of_false fun h3 => h1 (((one _).1 h2).trans h3.symm)

lemma auxiliary_space_finset_sum [Fintype J] {Φ : J → (ι → F) → LaurentPoly} (h : ∀ j, hasSizeBound s (Φ j)) :
    hasSizeBound (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have v : ∀ j, DependsOnOneCoord fun x : ι ⊕ J → F => x (.inr j) := fun j => .coord3 _
  refine (sum_aux_vars (((indicator_forall fun q : J × J => atom_relation (v q.1) (v q.2) (v q.2) fun a b _ =>
      q.1 ≠ q.2 → a = 1 → b = 0).mul
    (auxiliary_space_not_indicator (indicator_forall fun j => atom_relation (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (prod_uniform fun j => conditional_rule _ _ _ _ (v j) (reindex_vars (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact sum_one_hot_products fun j => Φ j x

def BoundedRepresentation (D i s : ℕ) (Φ : (ι → F) → LaurentPoly) : Prop :=
  hasSizeBound s Φ ∧ ∀ y, VarsInRange i (i + 1) (Φ y) ∧ norm2 D (Φ y) ≤ 2 ^ (2 * s)

namespace BoundedRepresentation
lemma mono (h : BoundedRepresentation D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : BoundedRepresentation D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
lemma of_indicator {p : (ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) :
    BoundedRepresentation D i s fun x => indicator2 (p x) :=
  ⟨h, fun _ => ⟨(IsSign.indicator2 _).f670928, (norm_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
lemma comp {κ : Type} (h : BoundedRepresentation D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, DependsOnOneCoord fun x => g x j) :
    BoundedRepresentation D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
lemma mul (h : BoundedRepresentation D i s Φ) (h' : BoundedRepresentation D i s' Ψ) : BoundedRepresentation D i (s +
    s') fun x => Φ x * Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, norm_mul_le2.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (normOf_nonneg ..) (by positivity))⟩⟩
omit [Val] in
private lemma norm_sum_le_two_pow [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {f : J → LaurentPoly} (h : ∀ j, norm2 D (f j) ≤ 2 ^ s)
    (hs : n + s ≤ s') : norm2 D (∑ j, f j) ≤ 2 ^ s' :=
  calc norm2 D (∑ j, f j) ≤ card J * 2 ^ s := (norm_sum_le2 ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2 ^ n * 2 ^ s := by gcongr; exact_mod_cast hn
    _ ≤ 2 ^ s' := by rw [← pow_add]; gcongr; norm_num
lemma sum2 [Fintype B] {Φ : (ι ⊕ B → F) → LaurentPoly} (h : BoundedRepresentation D i s Φ) :
    BoundedRepresentation D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨h.1.sum2, fun _ => ⟨VarsInRange.sum2 fun _ _ => (h.2 _).1,
    norm_sum_le_two_pow (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
lemma sum_fintype2 [Fintype J] {Φ : J → (ι → F) → LaurentPoly} (h : ∀ j, BoundedRepresentation D i s (Φ j)) :
    BoundedRepresentation D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨auxiliary_space_finset_sum fun j => (h j).1, fun _ => ⟨VarsInRange.sum2 fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact norm_sum_le_two_pow (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end BoundedRepresentation

end
end AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
