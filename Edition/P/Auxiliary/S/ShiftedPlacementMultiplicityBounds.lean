/- Reading edition
Combines residue class counts and two successive shifts with distinct pairwise sums to
bound the final multiplicity of each label.
-/

module

public import P.Auxiliary.C.ContiguousKeySortingForPlacements

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.IndexSet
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

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma output_eq_of_injective_placement {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h :
    IsPartialInjection Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : exists_int_lift_of_reduction Ψ o = some p) : leftOutputKeys Ψ c p = c o := funext fun _ =>
        action_eq_of_partial_injection h.exists_int_lift_of_reduction e
lemma exists_preimage_of_output_eq_one {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : leftOutputKeys Ψ c p t = 1) : ∃ o, exists_int_lift_of_reduction Ψ o = some p := exists_preimage_of_action_eq_one e

lemma HasContiguousFibers.card_residue_class_mul_le {R : Type} {e : J ≃ Fin n} {k : J →
    R} (h : HasContiguousFibers e k) (r : R) (m j : ℕ) :
    m * dist_sq_le_of_segment (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ dist_sq_le_of_segment (k · = r) + m := by
  have hi : Function.Injective fun s => (e s : ℕ) := Fin.val_injective.comp e.injective
  have := Comp.card_residue_class_mul_le (q := m) (j := j) (({s | k s = r} : Finset J).image fun s => (e s : ℕ)) (by
    simp only [mem_image, mem_filter, mem_univ, true_and]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s'', hs'', rfl⟩ i l l'
    have hi : i < n := l'.trans_lt (e s'').2
    exact ⟨e.symm ⟨i, hi⟩, (h s _ s'' (by simpa [Fin.le_def] using l) (by simpa [Fin.le_def] using l')
      (hs.trans hs''.symm)).trans hs, by simp⟩)
  rwa [filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter,
      card_filter_eq_pred_count, card_filter_eq_pred_count,
    mul_comm] at this

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → BinaryVector T) : J ⊕ J' → BinaryVector T := Sum.elim (fun s => ι (e s % m)) 0

lemma shifted_label_count_le (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → BinaryVector T) (c : BinaryVector T × J → Option (Fin b) → F)
    (k : BinaryVector T → J → Option (Fin b) → F) (φ : BinaryVector T → J → Option (J ⊕ J'))
    (hφ : ∀ g, IsKeyedRouting (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, HasContiguousFibers e (k g)) (γ : Fin b →
        F) (g : BinaryVector T) :
    m * dist_sq_le_of_segment (fun s => leftOutputKeys (shiftPlacement (shift e m ι) φ) c (g, s) = act2 γ) ≤
      ∑ j ∈ range m, dist_sq_le_of_segment (k (g - ι j) · = act2 γ) + m * m := by
  have h1 : dist_sq_le_of_segment (fun s => leftOutputKeys (shiftPlacement (shift e m ι) φ) c (g, s) = act2 γ) ≤
      ∑ j ∈ range m, dist_sq_le_of_segment fun s => k (g - ι j) s = act2 γ ∧ (e s : ℕ) % m = j := by
    simp only [← card_filter_eq_pred_count]
    refine (card_le_card fun s hs => ?_).trans card_biUnion_le
    have hs := (mem_filter.1 hs).2
    obtain ⟨o, ho⟩ := exists_preimage_of_output_eq_one (eq_active_key_iff.1 hs).1
    rw [output_eq_of_injective_placement (IsPartialInjection.shiftPlacement fun g => (hφ g).inj) c ho] at hs
    obtain ⟨e1, e2⟩ := shift_placement_eq_some_iff.1 (restrict_left_eq_some_iff.1 ho)
    refine mem_biUnion.2 ⟨e s % m, mem_range.2 (Nat.mod_lt _ hm), mem_filter.2 ⟨mem_univ _, ?_, rfl⟩⟩
    rw [show g - ι (e s % m) = o.1 from (eq_sub_of_add_eq e2).symm, ← ((hφ o.1).key _ _ e1).1, hs]
  refine (Nat.mul_le_mul_left m h1).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j _ => (hk (g - ι j)).card_residue_class_mul_le (act2 γ) m j).trans (by simp [sum_add_distrib])

lemma two_shift_count_le {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have h3 : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2) fun x hx y hy e => ?_]
    · exact sum_le_sum_of_subset (subset_univ _)
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [sub_sub, sub_right_inj, add_comm (ι₂ _)] at e
    exact Prod.ext (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).2 (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).1
  have h4 := sum_le_sum fun j (_ : j ∈ range m₂) => e₁ (g - ι₂ j)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at h4
  refine Nat.le_of_mul_le_mul_left (c := m₁ * m₂) ?_ (Nat.mul_pos h₁ h₂)
  nlinarith [Nat.mul_le_mul_left m₁ (e₂ g)]

lemma exists_injective_shift_sums {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → BinaryVector T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (binaryDecode T₁ i) 0, fun j => Fin.append 0 (binaryDecode T₂ j), fun i hi j hj i' hi' j' hj' e => ⟨?_, ?_⟩⟩
  · rw [← binaryEncode_binaryDecode hi, ← binaryEncode_binaryDecode hi']
    exact congrArg binaryEncode (funext fun t => by simpa using congrFun e (t.castAdd T₂))
  · rw [← binaryEncode_binaryDecode hj, ← binaryEncode_binaryDecode hj']
    exact congrArg binaryEncode (funext fun t => by simpa using congrFun e (t.natAdd T₁))

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
