/- Reading edition
Reindexes the auxiliary sums, derives constraints from nonzero terms and reduces each
supported coordinate fiber to the core sum to obtain directional weight bounds.
-/

module

public import P.Auxiliary.T.TwoStageBoxRepresentation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J CodeBit T T' : Type} [Fintype J] [Fintype CodeBit] [Fintype T] [Fintype T']
  {A : FourVertexGadgets x w} (paddedTensor : SlotFactorFamily J CodeBit T x w) (intervalProjection2 :
      CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w) (e : (Option (MaskIndex x) ⊕ squareCoords x) ⊕ T ↪ T')

def HasFixedFalseBits : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ CodeBit) → F), hasOppositePairs (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, paddedTensor κ (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def packFirstAux (m : J → CombinedMaskIndex x → F) (θ : J → MaskIndex x × Fin w → F) (σ : J × TaggedSlotIndex x w →
    F) (f : Bool × TriBits J x → F) : FirstAuxIndex J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def packSecondAux (Y : squareCoords x → MaskPayloadIndex J T x w → F) (f : Bool × TriBits J x →
    F) : SecondAuxIndex J T x w → F := Sum.elim (fun q => Y q.1 q.2) f

lemma sum_first_aux_eq (G : (FirstAuxIndex J x w → F) → LaurentPoly) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (packFirstAux m θ σ f) := by
  rw [sum_sum_elim]
  refine (sum_uncurry fun v : J → MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w → F => ∑ f, G (Sum.elim (fun q => v q.1 q.2) f)).trans ?_
  rw [sum_assignments_sum_type, sum_assignments_sum_type]
  refine sum_congr rfl fun m _ => sum_comm.trans ?_
  exact (sum_uncurry fun σ : J → TaggedSlotIndex x w → F => ∑ θ, ∑ f, G (packFirstAux m θ (fun q => σ q.1 q.2) f)).symm
lemma sum_second_aux_eq (G : (SecondAuxIndex J T x w → F) → LaurentPoly) : ∑ a, G a = ∑ Y, ∑ f, G (packSecondAux Y f) := by
  rw [sum_sum_elim]
  exact sum_uncurry fun Y : squareCoords x → MaskPayloadIndex J T x w → F => ∑ f, G (packSecondAux Y f)

lemma combined_consistency_factorization (h1 : HasSparseSupport A) (z : CombinedInputIndex J CodeBit T x w →
    F) : combinedStageValue A paddedTensor z * pairConsistencyIndicator (taggedConsistencyRows
    intervalProjection2 em e z) =
    indicator2 ((fun q => z (.inr (.inr q))) = secondWeightFlags fun κ k => z (.inr (.inl (κ, k)))) *
    (firstFlagIndicator (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (indicator2 (hasOppositePairs (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧ ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (partner2 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j, .inl k))))) *
      localFactorProduct A (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, translateWitt paddedTensor (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k =>
          z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        pairConsistencyIndicator fun k => z (.inr (.inl (κ, k))))) := by
  rw [combinedStageValue, tagged_pair_consistency_eq, mul_assoc, mul_assoc,
      labeled_tensor_consistency_factor paddedTensor intervalProjection2 em h1]

structure IsValidTaggedAssignment (c : J → Bool ⊕ CodeBit → F) (m : J → CombinedMaskIndex x → F) (Y : squareCoords x →
    MaskPayloadIndex J T x w → F) (f₁ f₂ : Bool × TriBits J x → F) :
    Prop where
  hConfig : hasOppositePairs c
  ok : ∀ j, AdmissibleMask (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (partner2 c j)
  one : f₁ = firstWeightFlags c m
  two : f₂ = secondWeightFlags Y
  tr : ∃ σ, ∀ κ, translateWitt paddedTensor c m σ κ (Y κ) * pairConsistencyIndicator (Y κ) ≠ 0

lemma constraints_of_combined_ne_zero (h1 : HasSparseSupport A) {z : CombinedInputIndex J CodeBit T x w →
    F} (h : combinedStageValue A paddedTensor z * pairConsistencyIndicator (taggedConsistencyRows intervalProjection2
    em e z) ≠ 0) :
    IsValidTaggedAssignment paddedTensor (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k =>
        z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q)))) fun q => z (.inr (.inr q)) := by
  simp only [combined_consistency_factorization paddedTensor intervalProjection2 em e h1, mul_ne_zero_iff] at h
  obtain ⟨a, b, ⟨c, d⟩, f⟩ := h
  exact ⟨(of_indicator_ne_zero c).1, fun j => (constraints_of_product_ne_zero h1 d j).1, fun j => funext fun k =>
      congrFun ((of_indicator_ne_zero c).2 j) (.inl k),
    of_indicator_ne_zero b, of_indicator_ne_zero a, _, fun κ => prod_ne_zero_iff.1 f κ (mem_univ _)⟩

lemma IsValidTaggedAssignment.second_flags_eq_of_true_bits_eq (h4 : HasFixedFalseBits paddedTensor) {c : J →
    Bool ⊕ CodeBit → F} {m : J → CombinedMaskIndex x → F} {Y Y' : squareCoords x → MaskPayloadIndex J T x w → F}
    {f₁ f₂} (h : IsValidTaggedAssignment paddedTensor c m Y f₁ f₂) {σ} (h' : ∀ κ,
        TaggedPairConsistency.translateWitt paddedTensor c m σ κ (Y' κ) * pairConsistencyIndicator (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = secondWeightFlags Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]
  ext ⟨b, j | ⟨κ, j, s⟩⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (slot_mask_pairing_consistency (L := Unit) (chosen_pairing_is_involution c h.hConfig) h.ok h.eq κ).1
  exact congrArg₂ (· * ·) (a ..).symm ((hρ _ _ (h₀ κ) (j, s, b)).trans (hρ _ _ (h' κ) (j, s, b)).symm)

lemma supported_fiber_sum_eq_core (h1 : HasSparseSupport A) (h4 : HasFixedFalseBits paddedTensor) {z₀ :
    CombinedInputIndex J CodeBit T x w → F} (h : combinedStageValue A paddedTensor z₀ * pairConsistencyIndicator
    (taggedConsistencyRows intervalProjection2 em e z₀) ≠ 0)
    (z : BaseInputIndex J CodeBit x w → F) :
    ∑ a₁, ∑ a₂, indicator2 ((fun q => Sum.elim (Sum.elim z a₁) a₂ (selectedCoordinate q)) = fun q => z₀ (selectedCoordinate q)) *
      (combinedStageValue A paddedTensor (Sum.elim (Sum.elim z a₁) a₂) * pairConsistencyIndicator
          (taggedConsistencyRows intervalProjection2 em e (Sum.elim (Sum.elim z a₁) a₂))) =
    indicator2 ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A paddedTensor (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := constraints_of_combined_ne_zero paddedTensor intervalProjection2 em e h1 h
  have nm : ∀ m θ σ f₁ (Y : squareCoords x → MaskPayloadIndex J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (packFirstAux m θ σ f₁)) (packSecondAux Y f₂) (selectedCoordinate q)) =
          fun q => z₀ (selectedCoordinate q)) ↔
      (f₂ = fun q => z₀ (.inr (.inr q))) ∧ (f₁ = fun q => z₀ (.inl (.inr (.inr q)))) ∧
      (m = fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true)))) := fun m θ σ f₁ Y f₂ => by
    simp only [funext_iff, Sum.forall (α := _ ⊕ J × CombinedMaskIndex x), Sum.forall (α := J × _), Sum.forall (α := squareCoords x × _),
      Sum.forall (α := Bool × TriBits J x), Prod.forall (α := J), Prod.forall (α := squareCoords x),
          selectedCoordinate, packFirstAux, packSecondAux, Sum.elim_inl,
      Sum.elim_inr]
    tauto
  simp only [sum_first_aux_eq, sum_second_aux_eq, nm]
  simp only [combined_consistency_factorization paddedTensor intervalProjection2 em e h1, Sum.elim_inl,
      Sum.elim_inr, packFirstAux, packSecondAux, firstFlagIndicator]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  swap
  · simp only [hc, false_and, and_false, boolIndicator_false, zero_mul, sum_const_zero]
  simp only [hc, ← indicator_mul, mul_assoc, ← mul_sum, sum_indicator_eq_mul_right, boolIndicator_true, one_mul, Core]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_prod_pi, sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
  have e1 : (∀ j, Sum.elim (m j) (θ j) = Sum.elim (m (partner2 c j)) (θ (partner2 c j))) ↔ ∀ j, θ j = θ (partner2 c j) :=
    forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j))
  rw [prod_mul_distrib (f := fun _ => indicator2 _), prod_boolIndicator, bool_indicator_of_true L.one,
      bool_indicator_of_true L.hConfig, bool_indicator_congr e1]
  by_cases a : ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true))))
  swap
  · simp only [bool_indicator_of_false a, zero_mul, mul_zero]
  by_cases n : ∏ κ, translateWitt paddedTensor c m (fun j k => σ (j, k)) κ (Y κ) * pairConsistencyIndicator (Y κ) = 0
  · simp only [n, mul_zero]
  rw [bool_indicator_of_true (L.second_flags_eq_of_true_bits_eq paddedTensor h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]
  ring

lemma cut_out_coordinate_fiber_sum (h0 : TrueBranchIndependent A) (h1 : HasSparseSupport A) (h2 :
    HasPairedWeightBound A) (h3 : HasTranslatedWeightBound paddedTensor γ) (h4 : HasFixedFalseBits paddedTensor)
    (ν : IsPlaneNorm J CodeBit x → F)
    (h : Bool) : CutOutInWeight2 (Sum.elim (fun _ => false) fun q : Bool × J × BlockCoordinate x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, auxiliary_structure_of_components x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : BaseInputIndex J CodeBit x w → F => ∑ a₁, ∑ a₂, indicator2 ((fun q =>
          Sum.elim (Sum.elim z a₁) a₂ (selectedCoordinate q)) = ν) *
        (combinedStageValue A paddedTensor (Sum.elim (Sum.elim z a₁) a₂) * pairConsistencyIndicator
            (taggedConsistencyRows intervalProjection2 em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases n : ∃ z₀ : CombinedInputIndex J CodeBit T x w → F, (fun q => z₀ (selectedCoordinate q)) = ν ∧
      combinedStageValue A paddedTensor z₀ * pairConsistencyIndicator (taggedConsistencyRows
      intervalProjection2 em e z₀) ≠ 0
  swap
  · refine CutOutInWeight2.topPath.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => by_contra fun o => ?_
    exact n ⟨_, of_indicator_ne_zero (left_ne_zero_of_mul o), right_ne_zero_of_mul o⟩
  obtain ⟨z₀, rfl, n⟩ := n
  have L := constraints_of_combined_ne_zero paddedTensor intervalProjection2 em e h1 n
  have loc : CutOutInWeight2 (Sum.elim (fun _ => false) fun q : Bool × J × BlockCoordinate x w =>
      q.1 == h) 0 fun z : BaseInputIndex J CodeBit x w → F =>
      indicator2 ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) :=
    CutOutInWeight2.compare_of_coordinate_dependence false fun y y' o => by simp only [fun i => o (.inl i) rfl]
  exact ((loc.mul (cut_out_core h0 h2 h3 L.hConfig L.ok L.eq (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
    (zero_add _).le).congr (supported_fiber_sum_eq_core paddedTensor intervalProjection2 em e h1 h4 n)

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
