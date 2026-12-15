/- Reading edition
Combines auxiliary space estimates for row factors and flag constraints, bounds the
resulting polynomial norm and variable range, and verifies coordinate dependence.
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

variable {x w D i s s' : ℕ} {J CodeBit T T' ι : Type} [Fintype J] [Fintype CodeBit] [Fintype T] [Fintype T']
  {A : FourVertexGadgets x w} {paddedTensor : SlotFactorFamily J CodeBit T x w} (intervalProjection2 :
      CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w) (e : (Option (MaskIndex x) ⊕ squareCoords x) ⊕ T ↪ T')

lemma auxiliary_space_block_equality (r : Bool × BlockCoordinate x w → ι) : hasSizeBound (x * w) fun z : ι →
    F => equalHalvesIndicator fun q => z (r q) := by
  simpa [equalHalvesIndicator] using indicator_forall fun k : BlockCoordinate x w => atom_relation (.coord3 (r (false,
      k))) (.coord3 (r (true, k))) (.coord3 (r (true, k)))
    fun a b _ => a = b

lemma auxiliary_space_row_factor (hA : ∀ b, hasSizeBound s (A b)) (c : Bool ⊕ CodeBit → ι) (u : MaskAssignmentIndex x w →
    ι) (σ : TaggedSlotIndex x w → ι) (y : BlockCoordinate x w → ι)
    (t : Bool × BlockCoordinate x w → ι) : hasSizeBound (200 * (s + x * w + card (MaskAssignmentIndex x w) +
        card (TaggedSlotIndex x w))) fun z : ι → F =>
      squareInterp A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have : Nonempty ι := ⟨c (.inl true)⟩
  have a : ∀ b, hasSizeBound s fun z : ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .coord3 _)
  exact of_size_le (circuit_ite (.coord3 _) (circuit_ite (.coord3 _) (a _) ((a _).mul (auxiliary_space_block_equality t)))
    ((indicator_and (circuit_indicator_eq (fun _ => .coord3 _) fun _ => .const _) (circuit_indicator_eq (fun _ =>
        .coord3 _) fun _ => .const _)).mul (auxiliary_space_block_equality t)))
    (by omega)

lemma auxiliary_space_product_flags {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    hasSizeBound (card Q) fun z => indicator2 ((fun q => z (f q)) = g z) := by
  refine (indicator_forall (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => bool_indicator_congr funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [atom_relation (.coord3 (f q)) (.coord3 (f q)) (.coord3 (f q)) fun a _ _ => a = 0,
    atom_relation (.coord3 (f q)) (.coord3 a) (.coord3 b) fun a b c => a = b * c]

lemma auxiliary_space_combined_stage (hA : ∀ b, hasSizeBound s (A b)) (hL : ∀ κ, hasSizeBound s' (paddedTensor κ)) :
    hasSizeBound (card (Bool × TriBits J x) + (card (Bool × TriBits J x) +
      (card J * (200 * (s + x * w + card (MaskAssignmentIndex x w) + card (TaggedSlotIndex x w))) +
          card (squareCoords x) * s'))) (combinedStageValue A paddedTensor) := by
  refine (auxiliary_space_product_flags _ ?_).mul ((auxiliary_space_product_flags (ι :=
      CombinedInputIndex J CodeBit T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((prod_uniform fun j => auxiliary_space_row_factor (ι := CombinedInputIndex J CodeBit T x w) hA (fun k =>
        .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (prod_uniform fun κ : squareCoords x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .coord3 _

lemma combined_stage_range_and_norm (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, VarsInRange (i + 1) (i + 1 + 1) (paddedTensor κ y) ∧ norm2 D (paddedTensor κ y) ≤ 2 ^ s') (z :
        CombinedInputIndex J CodeBit T x w → F) :
    VarsInRange i (i + 2) (combinedStageValue A paddedTensor z) ∧ norm2 D (combinedStageValue A paddedTensor z) ≤
        2 ^ (card J * (2 * s) + card (squareCoords x) * s') := by
  refine ⟨(IsSign.indicator2 _).f670928.mul ((IsSign.indicator2 _).f670928.mul (((product_range_and_norm_bound
      hA _ _).1.mono le_rfl (by omega)).mul
    (VarsInRange.abelianProd fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [combinedStageValue, mul_comm, firstFlagIndicator, mul_comm (indicator2 _), pow_add]
  exact norm_mul_indicator_le (norm_mul_indicator_le (norm_mul_le2.trans (mul_le_mul
      (product_range_and_norm_bound hA _ _).2 (norm_prod_le_pow fun κ => (hL ..).2)
    (normOf_nonneg ..) (by positivity))) _) _

lemma tagged_rows_depend_on_one_coord (q : ConsistencyRowIndex J x × ((Bool ⊕ T') ⊕ Fin w)) : DependsOnOneCoord fun z :
    CombinedInputIndex J CodeBit T x w → F => taggedConsistencyRows intervalProjection2 em e z q := by
  have : Nonempty (CombinedInputIndex J CodeBit T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine tagging_depends_on_one_coord e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .coord3 _
    | exact DependsOnOneCoord.dite2 (fun _ => .coord3 _) fun _ => .const _

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
