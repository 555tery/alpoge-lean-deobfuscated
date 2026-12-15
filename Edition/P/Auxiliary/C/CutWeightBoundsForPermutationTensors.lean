/- Reading edition
Factors the tensor sum with prescribed activity coordinates over involution orbits and
combines fixed-point and two-element orbit estimates into a global cut weight bound.
-/

module

public import P.Auxiliary.P.PermutationTensorExpansionAndFlags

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
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : GadgetParams}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (MaskPayloadIndex (Bool ⊕ R) w ⊕ Bool × L → F) → LaurentPoly} {c : J → Option (Bool × Fin τ) → F}

def CycleLabelDecomposition.matchesActivity (C : CycleLabelDecomposition π) (α : J × BoxRow (Bool ⊕ R) →
    F) (r : J × Bool) (μ : MaskPayloadIndex (Bool ⊕ R) w → F) : Prop :=
  ∀ o : Option (Bool ⊕ R), indicator2 (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def CycleLabelDecomposition.restrictedOrbitFactor (C : CycleLabelDecomposition π) (A : Bool →
    (MaskPayloadIndex (Bool ⊕ R) w ⊕ Bool × L → F) → LaurentPoly) (α : J × BoxRow (Bool ⊕ R) → F)
    (X : J × Bool → Bool × L → F) (r : J × Bool) : LaurentPoly :=
  ∑ μ, (indicator2 (C.matchesActivity α r μ) * if C.partner2 r = r then 1 else indicator2 (C.matchesActivity α
      (C.partner2 r) μ)) * C.point2 A X r μ
def endpointCutWeight (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × BoxRow (Bool ⊕ R) → F) (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) - wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma restricted_sum_eq_orbit_product_sum (hk : card J ≤ 2 ^ k) (h2 : RespectsMask A) (h : EncodesPermutation c π)
    (C : CycleLabelDecomposition π) (α : J × BoxRow (Bool ⊕ R) → F) (x) :
    ∑ y, indicator2 (∀ j, y (j, .inl (.inl true)) = α j) * (combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y) =
      indicator2 (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.DegreeCompatible, C.restrictedOrbitFactor A α (spliceInputs x v) r := by
  rw [weighted_sum_eq_sum_orbit_products e₁ e₂ e₃ hk h2 h C, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [CycleLabelDecomposition.restrictedOrbitFactor, ← sum_prod_pi, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  have split : (∀ j, C.certificateBoxes e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) ↔
      (∀ j b, c j none = α (j, .inl b)) ∧ ∀ p, C.matchesActivity α p (μ (C.rep p)) := by
    simp only [Prod.forall, Sum.forall, forall_and, CycleLabelDecomposition.certificateBoxes, box_tag_activity,
        box_path_activity e₁ e₂ e₃ hk, CycleLabelDecomposition.matchesActivity]
  rw [bool_indicator_congr split, bool_indicator_and, ← prod_boolIndicator fun p => C.matchesActivity α p (μ (C.rep p)),
      prod_pair C.partner_orientation_spec]
  exact congrArg _ (prod_congr (by ext; simp) fun r _ => by rw [C.rep_partner, C.rep_of_representative]; congr)

lemma moved_endpoints_active (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) {r : J × Bool} (n :
    C.partner2 r ≠ r) (b : Bool) :
    c (cond b (C.partner2 r) r).1 none = 1 := by
  refine by_contra fun t => n ((C.partner_fixed_iff r).2 ?_)
  cases b
  exacts [C.fix _ _ (h.idle _ t), (C.fix r.2 _ (h.idle _ t)).symm.trans (C.inv ..)]

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × BoxRow (Bool ⊕ R) → F} {r : J × Bool}

lemma orbit_cut_zero_of_same_side (C : CycleLabelDecomposition π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t) (h1 : ∀ q,
    sd (vr (C.partner2 r) q) = t) :
    CutOutInWeight2 sd 0 fun z => C.restrictedOrbitFactor A α (fun p q => z (vr p q)) r := by
  refine .compare_of_coordinate_dependence t fun z z' e => ?_
  have : ∀ b q, z (vr (cond b (C.partner2 r) r) q) = z' (vr (cond b (C.partner2 r) r) q) := by
    rintro (_ | _) q; exacts [e _ (h0 q), e _ (h1 q)]
  simp only [CycleLabelDecomposition.restrictedOrbitFactor, CycleLabelDecomposition.point2, this, fun q => e _ (h0 q)]

lemma fixed_orbit_cut_bound (hGammaNonneg5 : 0 ≤ γ) (C : CycleLabelDecomposition π) (n : C.partner2 r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    CutOutInWeight2 sd (endpointCutWeight c (card L) w γ α r) fun z => C.restrictedOrbitFactor A α (fun p q => z (vr p q)) r := by
  have n' := (C.partner_fixed_iff r).1 n
  by_cases t : ∀ o, 0 = α (r.1, .inr (r.2, o))
  swap
  · exact CutOutInWeight2.topPath.congr fun z => by simp [CycleLabelDecomposition.restrictedOrbitFactor,
      CycleLabelDecomposition.matchesActivity, n', t]
  refine ((CutOutInWeight2.abelianProd fun i => CutOutInWeight2.coord_eq_indicator (vr r (false, i)) (vr r (true,
      i))).mono ?_).congr fun z => ?_
  · by_cases u : c r.1 none = 1 <;> simp [endpointCutWeight, h0, ← t, wt, u]
  · simp [CycleLabelDecomposition.restrictedOrbitFactor, CycleLabelDecomposition.matchesActivity,
      CycleLabelDecomposition.point2, n, n', ← t, bool_indicator_and, prod_boolIndicator]

lemma moved_orbit_cut_bound (h : LocalExpansionData D i p γ A) (hc : EncodesPermutation c π) (C :
    CycleLabelDecomposition π) (n : C.partner2 r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.partner2 r) r) q) = q.1) :
    CutOutInWeight2 sd (endpointCutWeight c (card L) w γ α r + endpointCutWeight c (card L) w γ α (C.partner2 r))
      fun z => C.restrictedOrbitFactor A α (fun p q => z (vr p q)) r := by
  have n0 : C.σ r.2 r.1 ≠ r.1 := mt (C.partner_fixed_iff r).2 n
  have n1 : C.σ (C.partner2 r).2 (C.partner2 r).1 ≠ (C.partner2 r).1 := mt (C.partner_fixed_iff _).2
      (by rw [C.partner_partner]; exact n.symm)
  let a : Bool ⊕ R → F := fun j => α (r.1, .inr (r.2, some j))
  by_cases t : (∀ o : Option _, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
    ∀ o : Option _, α ((C.partner2 r).1, .inr ((C.partner2 r).2, o)) = o.elim 1 a
  swap
  · refine CutOutInWeight2.topPath.congr fun z => sum_eq_zero fun μ _ => mul_eq_zero_of_left (by_contra fun e => t ?_) _
    rw [if_neg n, indicator_mul] at e
    obtain ⟨a0, a1⟩ := of_indicator_ne_zero e
    simp only [CycleLabelDecomposition.matchesActivity, bool_indicator_of_true n0, bool_indicator_of_true n1, one_mul] at a0 a1
    simp only [a, ← a0, ← a1, Option.elim_some, implies_true, and_self]
  have am : ∀ μ : MaskPayloadIndex (Bool ⊕ R) w → F, C.matchesActivity α r μ ∧ C.matchesActivity α (C.partner2 r) μ ↔
      (fun j => μ (.inl j)) = a := fun μ => by
    simp only [CycleLabelDecomposition.matchesActivity, bool_indicator_of_true n0, bool_indicator_of_true n1,
        one_mul, t.1, t.2, and_self, Option.forall, Option.elim, true_and,
      funext_iff]
  refine (((h.cut a).reindex2 (fun q => vr (cond q.1 (C.partner2 r) r) q.2) fun q => h0 _ _).mono (le_of_eq ?_)).congr
    fun z => ?_
  · have u0 := moved_endpoints_active hc C n false
    have u1 := moved_endpoints_active hc C n true
    have wo : wt (fun o : Option _ => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]; rfl
    simp only [Bool.cond_true, Bool.cond_false] at u0 u1
    simp only [endpointCutWeight, u0, u1, t.1, t.2, wo, ite_true, Option.elim_some, hWitness]
    push_cast; ring
  · simp only [CycleLabelDecomposition.restrictedOrbitFactor, CycleLabelDecomposition.point2, if_neg n,
      indicator_mul, am, sum_sum_type_fun (U := Bool ⊕ R), Sum.elim_inl, ← mul_sum, sum_indicator_eq_mul_right]
end

lemma orbit_product_sum_cut_bound (hk : card J ≤ 2 ^ k) (hGammaNonneg5 : 0 ≤ γ) (h : LocalExpansionData D i p γ A)
    (hc : EncodesPermutation c π) (C : CycleLabelDecomposition π)
    (α : J × BoxRow (Bool ⊕ R) → F) (s : Bool) :
    CutOutInWeight2 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1) (∑ j, endpointCutWeight c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.DegreeCompatible, C.restrictedOrbitFactor A α (spliceInputs x v) r := by
  let sd := Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
    fun q : J × L => decide (c q.1 none = 1) && !s
  let vr := fun (p : J × Bool) (q : Bool × L) =>
    (if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) : J × Bool × L ⊕ J × L)
  let cs := fun p : J × Bool => if p.2 = s then endpointCutWeight c (card L) w γ α p else 0
  have side : ∀ p q, sd (vr p q) = (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, _ | _⟩ ⟨_ | _, i⟩ <;> cases s <;> simp [sd, vr]
  have hPartnerSum : ∀ r : C.DegreeCompatible, CutOutInWeight2 sd (cs r + if C.partner2 r = r then 0 else cs (C.partner2 r))
      fun z => C.restrictedOrbitFactor A α (fun p q => z (vr p q)) r := fun ⟨r, _⟩ => by
    have hPartnerSnd : (C.partner2 r).2 = r.2 := rfl
    by_cases e : r.2 = s <;> by_cases n : C.partner2 r = r <;> simp only [cs, hPartnerSnd, e, n, ite_true, ite_false, add_zero]
    · exact fixed_orbit_cut_bound hGammaNonneg5 C n fun q => by simp [side, e]
    · refine moved_orbit_cut_bound h hc C n fun b q => ?_
      rw [side, moved_endpoints_active hc C n b]; cases b <;> simp [hPartnerSnd, e]
    · exact orbit_cut_zero_of_same_side C (t := decide (c r.1 none = 1) && r.2) (fun q => by simp [side, e]) fun q => by simp [side, e, n]
    · have u0 := moved_endpoints_active hc C n false
      have u1 := moved_endpoints_active hc C n true
      simp only [Bool.cond_true, Bool.cond_false] at u0 u1
      exact orbit_cut_zero_of_same_side C (t := r.2) (fun q => by simp [side, e, u0]) fun q => by simp [side, e, u1, hPartnerSnd]
  refine ((CutOutInWeight2.sum2 _ (CutOutInWeight2.abelianProd hPartnerSum)).mono (le_of_eq ?_)).congr fun x => ?_
  · have : ∑ p, cs p = ∑ j, endpointCutWeight c (card L) w γ α (j, s) := by simp [cs, Fintype.sum_prod_type]
    rw [← this, sum_pair C.partner_orientation_spec cs]
    exact sum_congr (by ext; simp) fun _ _ => by congr
  · simp only [vr, apply_ite (Sum.elim x _), Sum.elim_inl, Sum.elim_inr]
    rfl

theorem restricted_tensor_cut_bound (hk : card J ≤ 2 ^ k) (hGammaNonneg5 : 0 ≤ γ) (h : LocalExpansionData D i p γ A)
    (hc : EncodesPermutation c π)
    (α : J × BoxRow (Bool ⊕ R) → F) :
    CutOutInWeight2 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, indicator2 (∀ j, y (j, .inl (.inl true)) = α j) * (combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y) := by
  obtain ⟨C⟩ := exists_permutation_certificate π
  by_cases q : ∀ j b, c j none = α (j, .inl b)
  swap
  · exact CutOutInWeight2.topPath.congr fun x => by rw [restricted_sum_eq_orbit_product_sum e₁ e₂ e₃ hk h.mask hc C,
      bool_indicator_of_false q, zero_mul]
  have total : ∑ j, endpointCutWeight c (card L) w γ α (j, false) + ∑ j, endpointCutWeight c (card L) w γ α (j, true) =
      2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    simp only [endpointCutWeight, wt, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, ← q, Nat.cast_sum,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, ← sum_div]
    ring
  have pos : 0 ≤ γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, ∑ j, endpointCutWeight c (card L) w γ α (j, s) ≤ wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
      γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    by_contra! H
    linarith [H false, H true]
  exact ((orbit_product_sum_cut_bound hk hGammaNonneg5 h hc C α s).mono hs).congr fun x => by
    rw [restricted_sum_eq_orbit_product_sum e₁ e₂ e₃ hk h.mask hc C, bool_indicator_of_true q, one_mul]

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
