/- Reading edition
Reindexes invariant assignments by involution orbit representatives and factors weighted
sums of the consistent tensor into products of contributions from individual orbits.
-/

module

public import P.Auxiliary.P.PermutationCertificatesAndBoxConsistency

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.HeightTransfer2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace CycleLabelDecomposition
variable (C : CycleLabelDecomposition π)
def partner2 (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev DegreeCompatible := {p : J × Bool // ¬ C.isAscending p.2 p.1}
lemma partner_fixed_iff (p : J × Bool) : C.partner2 p = p ↔ C.σ p.2 p.1 = p.1 := by simp [partner2, Prod.ext_iff]
lemma partner_partner (p : J × Bool) : C.partner2 (C.partner2 p) = p := by simp [partner2, C.inv]
lemma partner_orientation_spec (p : J × Bool) : C.partner2 (C.partner2 p) = p ∧ (C.partner2 p = p → ¬ C.isAscending p.2 p.1) ∧
    (C.partner2 p ≠ p → (¬ C.isAscending (C.partner2 p).2 (C.partner2 p).1 ↔ ¬ ¬ C.isAscending p.2 p.1)) :=
  ⟨C.partner_partner p, fun h t => C.ne_of_isAscending t ((C.partner_fixed_iff p).1 h), fun h =>
      not_congr (C.isAscending_partner_iff_not (mt (C.partner_fixed_iff p).2 h))⟩
def rep (p : J × Bool) : C.DegreeCompatible :=
  if h : C.isAscending p.2 p.1 then ⟨C.partner2 p, fun t => (C.isAscending_partner_iff_not (C.ne_of_isAscending h)).1 t h⟩ else ⟨p, h⟩
lemma rep_of_representative (r : C.DegreeCompatible) : C.rep r.1 = r := dif_neg r.2
lemma rep_partner (p : J × Bool) : C.rep (C.partner2 p) = C.rep p := by
  have := C.partner_orientation_spec p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
lemma rep_eq_self_or_partner (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.partner2 p := by
  unfold rep; split_ifs <;> simp

lemma sum_invariant_eq_sum_representatives {V : Type} [Fintype V] (G : (J × Bool → V) → LaurentPoly) :
    ∑ m : J × Bool → V, indicator2 (∀ p, m p = m (C.partner2 p)) * G m = ∑ μ : C.DegreeCompatible → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ : C.DegreeCompatible → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.rep_of_representative] using congrFun e r
  · refine mul_eq_zero_of_left (bool_indicator_of_false fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.rep_eq_self_or_partner p with t | t <;> simp only [t, ← e]
  · rw [bool_indicator_of_true fun p => by simp only [C.rep_partner], one_mul]
end CycleLabelDecomposition

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (MaskPayloadIndex R w ⊕ Bool × L → F) → LaurentPoly) (c : J → Option (Bool × Fin τ) → F)

def combinedTensor (x : J × Bool × L → F) (y : (J × BoxRow R) × BoxColumn R τ w → F) : LaurentPoly :=
  ∏ j, boxTensor e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def spliceInputs (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def CycleLabelDecomposition.certificateBoxes (C : CycleLabelDecomposition π) (m : J × Bool → MaskPayloadIndex R w →
    F) : (J × BoxRow R) × BoxColumn R τ w → F :=
  batchedBoxCoord e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def CycleLabelDecomposition.point2 (C : CycleLabelDecomposition π) (X : J × Bool → Bool × L →
    F) (r : J × Bool) (μ : MaskPayloadIndex R w → F) : LaurentPoly :=
  if C.partner2 r = r then indicator2 (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.partner2 r) r)))

def RespectsMask : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma payload_zero_of_mask_inactive (h2 : RespectsMask A) {g g' m x} (h : orientedFactor A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [orientedFactor, ← Sum.elim_comp_inl_inr m] at h
  have t : m (.inl j) = 0 := (zmod2_eq_zero_or_one _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (of_indicator_ne_zero h).1 (.inr (j, i))]

lemma local_checks_iff_eq_boxes (hk : card J ≤ 2 ^ k) (h : EncodesPermutation c π) (C : CycleLabelDecomposition π)
    (y : (J × BoxRow R) × BoxColumn R τ w → F)
    (m : J → Bool × MaskPayloadIndex R w → F) : (∀ j, ValidBox e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = batchedBoxCoord e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.decode_certificate_labels hk _ _)] using (C.links_iff_eq C.a).2 rfl (π⁻¹ j)
  · simp [CycleLabelDecomposition.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]

theorem change_support_weight_bound (hk : card J ≤ 2 ^ k) (h2 : RespectsMask A) (h : EncodesPermutation c π)
    (C : CycleLabelDecomposition π) (x y) :
    combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y = ∑ v, ∑ m : J × Bool → MaskPayloadIndex R w →
        F, indicator2 (∀ p, m p = m (C.partner2 p)) *
      (indicator2 (y = C.certificateBoxes e₁ e₂ e₃ c m) *
        ∏ p, orientedFactor A (indicator2 (C.isAscending p.2 p.1)) (indicator2 (C.isAscending p.2 (C.σ p.2 p.1)))
            (m p) (spliceInputs x v p)) := by
  simp only [combinedTensor, boxTensor, ← sum_prod_pi, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_uncurry]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, branchSpace, prod_mul_distrib, prod_boolIndicator] at n
    have ok := of_indicator_ne_zero n.1.1
    obtain rfl : y = batchedBoxCoord e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact labels_eq_certificate_of_consistent e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (sum_curry_prod _).trans (sum_congr rfl fun m _ => ?_)
  simp only [branchSpace, prod_mul_distrib, prod_boolIndicator, Sum.elim_inl, Sum.elim_inr,
      local_checks_iff_eq_boxes e₁ e₂ e₃ hk h C, C.comparison_eq_ascending_indicator hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change pairConsistencyIndicator y * (indicator2 (y = C.certificateBoxes e₁ e₂ e₃ c m) * ∏ j, ∏ s,
      orientedFactor A _ _ (m (j, s)) (spliceInputs x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := of_indicator_ne_zero (left_ne_zero_of_mul z)
  refine (consistency_eq_invariance_indicator e₁ e₂ e₃ hk h C _ fun s y j i t =>
      payload_zero_of_mask_inactive h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (bool_indicator_congr ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩

lemma prod_local_eq_prod_orbits (C : CycleLabelDecomposition π) (μ : C.DegreeCompatible → MaskPayloadIndex R w →
    F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, orientedFactor A (indicator2 (C.isAscending p.2 p.1)) (indicator2 (C.isAscending p.2 (C.σ p.2 p.1)))
        (μ (C.rep p)) (X p) =
      ∏ r : C.DegreeCompatible, C.point2 A X r (μ r) := by
  rw [prod_pair C.partner_orientation_spec]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_partner, C.rep_of_representative, CycleLabelDecomposition.point2]
  by_cases n : C.partner2 r = r
  · simp [orientedFactor, n, (C.partner_fixed_iff _).1 n, r.2, funext_iff (α := L)]
  · have := (C.isAscending_partner_iff_not (mt (C.partner_fixed_iff _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [orientedFactor, CycleLabelDecomposition.partner2, r.2, this, mul_comm]

theorem weighted_sum_eq_sum_orbit_products (hk : card J ≤ 2 ^ k) (h2 : RespectsMask A) (h : EncodesPermutation c π)
    (C : CycleLabelDecomposition π) (x)
    (G : ((J × BoxRow R) × BoxColumn R τ w → F) → LaurentPoly) : ∑ y, G y * (combinedTensor e₁ e₂ e₃ A c x y *
        pairConsistencyIndicator y) =
      ∑ v, ∑ μ : C.DegreeCompatible → MaskPayloadIndex R w → F, G (C.certificateBoxes e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.DegreeCompatible, C.point2 A (spliceInputs x v) r (μ r) := by
  simp only [change_support_weight_bound e₁ e₂ e₃ hk h2 h C, C.sum_invariant_eq_sum_representatives, prod_local_eq_prod_orbits, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), sum_indicator_eq_mul_right]

lemma exists_invariant_data_of_nonzero (hk : card J ≤ 2 ^ k) (h2 : RespectsMask A) (h : EncodesPermutation c π)
    (C : CycleLabelDecomposition π) {x y}
    (n : combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y ≠ 0) :
    ∃ m : J × Bool → MaskPayloadIndex R w → F, (∀ p, m p = m (C.partner2 p)) ∧ y = C.certificateBoxes e₁ e₂ e₃ c m := by
  rw [change_support_weight_bound e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, of_indicator_ne_zero (left_ne_zero_of_mul n), of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma permutation_eq_indicator_as_sum (C : CycleLabelDecomposition π) (x : J × Bool × L → F) :
    (indicator2 (∀ y i, x (y, false, i) = x (π y, true, i)) : LaurentPoly) =
      ∑ v, indicator2 (∀ p i, spliceInputs x v p (false, i) = spliceInputs x v (C.partner2 p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, spliceInputs, CycleLabelDecomposition.partner2, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (sum_indicator_unique (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
