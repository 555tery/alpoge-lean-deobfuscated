/- Reading edition
Combines a geodesic profile with zero error and an entropy cost family on disjoint
coordinates to obtain a joint profile and establish bounded product expansion.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.W.WittCoordinateLawAssembly
import P.Auxiliary.L.LocalLawsAndBoxCouplings

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ArithmeticCore.E (IntegerObservable JointLawApproximation HasEntropyCost)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem isGeodesicProfile_of_hasEntropyCost {β : Type} [Fintype β] {V : β → IntegerObservable} {w : β → ℝ} {I : Finset CoordSlot}
    (h : HasEntropyCost V w I) : JointLawApproximation V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self])⟩

private theorem geodesic_profile_sum_of_disjoint {α β : Type} [Fintype α] [Fintype β] {U : α → IntegerObservable} {V : β → IntegerObservable} {u : α → ℝ} {v : β → ℝ}
    {I I' : Finset CoordSlot} (hU : JointLawApproximation U u 0) (hMem9 : ∀ a, DependsOn (U a) (I : Set CoordSlot)) (hV : HasEntropyCost V v I')
    (hDisjoint7 : Disjoint I I') : JointLawApproximation (Sum.elim U V) (Sum.elim u v) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, box_approx_extend_shifted_family, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  simpa using box_approx_extend_shifted_family U u 0 0 V (fun _ _ => 0) v (fun _ => 0) I I' hV hDisjoint7 (fun _ _ _ _ => rfl) hMem9 hU
    (fun _ => le_rfl) (by simp [AuxiliaryTheory.PrimeCoordinates.prob])

theorem bounded_product_expansion_exists : BoundedProductExpansionReduction := by
  intro initialInput hStepStage hBaseStage replicate A n ι _ _ K dep τ hDerivAux hKey
  obtain ⟨box_approx_restrict, -, -, -, -, -, -, exists_disjoint_box_family, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  have additionLawsExistIff := initialInput K dep τ hDerivAux.num hKey
  obtain ⟨halfSupportIntegral2, I₀, -, hSumAux2⟩ := exists_disjoint_box_family (∅ : Finset CoordSlot) (K.flipFirstBlock (budget K dep τ))
  obtain ⟨hInj2, I₁, d₁, hYAux4⟩ := exists_disjoint_box_family I₀ fun x : DigitLayerIndex K dep => K.flipFirstBlock (budget K dep τ) (.inl x, ∅)
  obtain ⟨hZeroSum, I₂, d₂, hFinrank⟩ := exists_disjoint_box_family (I₀ ∪ I₁) fun x : IsPlaneNorm dep => K.flipFirstBlock (budget K dep τ) (.inr x, ∅)
  have left : ∀ {V : IntegerObservable} {I : Finset CoordSlot} (J : Finset CoordSlot), DependsOn V (I : Set CoordSlot) →
      DependsOn V ((I ∪ J : Finset CoordSlot) : Set CoordSlot) := fun _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have right : ∀ {V : IntegerObservable} (I : Finset CoordSlot) {J : Finset CoordSlot}, DependsOn V (J : Set CoordSlot) →
      DependsOn V ((I ∪ J : Finset CoordSlot) : Set CoordSlot) := fun _ _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hGeodesic := geodesic_profile_sum_of_disjoint (geodesic_profile_sum_of_disjoint (isGeodesicProfile_of_hasEntropyCost hSumAux2) hSumAux2.1 hYAux4 d₁)
    (Sum.rec (fun l => left I₁ (hSumAux2.1 l)) fun x => right I₀ (hYAux4.1 x)) hFinrank d₂
  let e : LayeredIndex K dep × K.C → (LayeredIndex K dep × K.C ⊕ DigitLayerIndex K dep) ⊕ IsPlaneNorm dep := fun l =>
    if l.2 = ∅ then Sum.map Sum.inr id l.1 else .inl (.inl l)
  have he : Function.Injective e := Function.LeftInverse.injective
    (g := Sum.elim (Sum.elim id fun x => (.inl x, ∅)) fun x => (.inr x, ∅)) (by
      rintro ⟨x | x, c⟩ <;> by_cases hc : c = ∅ <;> simp [e, hc])
  obtain ⟨Z, hDataZ⟩ : ∃ Z, Z = Sum.elim (Sum.elim halfSupportIntegral2 hInj2) hZeroSum ∘ e := ⟨_, rfl⟩
  have hBaseRelation : JointLawApproximation Z (K.flipFirstBlock (budget K dep τ)) 0 := by
    convert box_approx_restrict _ _ _ hGeodesic ⟨e, he⟩ using 1
    funext ⟨x, c⟩
    rcases x with x | x <;> by_cases hc : c = ∅ <;> simp [e, hc]
  have digitVectorSum : ∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set CoordSlot) := fun x c hc => by simpa [hDataZ, e, hc] using hSumAux2.1 (x, c)
  have hDependsY : ∀ x, DependsOn (Z (.inl x, ∅)) (I₁ : Set CoordSlot) := fun x => by simpa [hDataZ, e] using hYAux4.1 x
  have diagScale : ∀ x, DependsOn (Z (.inr x, ∅)) (I₂ : Set CoordSlot) := fun x => by simpa [hDataZ, e] using hFinrank.1 x
  have hLeftGeodesic : JointLawApproximation (Z ∘ Prod.map Sum.inl id) (K.flipFirstBlock (budget K dep τ ∘ Sum.inl)) 0 :=
    box_approx_restrict _ _ _ hBaseRelation ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hGeodesicFlip : JointLawApproximation (Z ∘ Prod.map (base_proof K dep τ) id) (K.flipFirstBlock (budget K dep τ ∘ base_proof K dep τ)) 0 :=
    box_approx_restrict _ _ _ hBaseRelation ⟨Prod.map (base_proof K dep τ) id, additionLawsExistIff.injective9.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hStepStage K hDerivAux (Z ∘ Prod.map Sum.inl id) (budget K dep τ ∘ Sum.inl) (activeLayerWeight K dep τ)
    hLeftGeodesic (fun x => (additionLawsExistIff.size (.inl x)).1) additionLawsExistIff.card.2.1 additionLawsExistIff.sum.1
  obtain ⟨yp, hSubseq, hyp, -⟩ := hStepStage K hDerivAux Z (budget K dep τ) (action2 K dep τ) hBaseRelation
    (fun x => (additionLawsExistIff.size x).1) additionLawsExistIff.card.1 additionLawsExistIff.sum.2.1
  have hSize20 : ∀ α : IsPlaneNorm dep, K.Size2 (IndexIntegrality.int α) ((budget K dep τ ∘ base_proof K dep τ) α) := fun α => by
    rw [← additionLawsExistIff.kind.2 α]
    exact (additionLawsExistIff.size _).1
  choose Θ hΘ using fun ω => hStepStage K hDerivAux (Z ∘ Prod.map (base_proof K dep τ) id) (budget K dep τ ∘ base_proof K dep τ)
    (exceptionRateNNReal K dep τ ω) hGeodesicFlip hSize20 additionLawsExistIff.card.2.2 (additionLawsExistIff.sum.2.2 ω)
  have ha0 : ∀ x : LayeredIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl → prodA K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hZBound : K.WittRepresentable Z (K.importedIteratedJumpAckermannBound _) (prodA K dep τ) y₀ (K.invLogPow 60) 100 1 :=
    hBaseStage K hDerivAux.num Sum.inl Z _ _ _ _ _ _ hBaseRelation.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  obtain ⟨U, h, eval_pairing_cancels, hU⟩ := replicate K hDerivAux.num Z (budget K dep τ) I₀ (I₁ ∪ I₂) (prodA K dep τ) y₀ hBaseRelation additionLawsExistIff.card.1
    (Finset.disjoint_union_right.2 ⟨d₁, (Finset.disjoint_union_left.1 d₂).1⟩) digitVectorSum
    (Sum.rec (fun x => left I₂ (hDependsY x)) fun x => right I₁ (diagScale x)) hZBound
  exact ⟨{
    I₀ := I₀
    I := I₀ ∪ I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    hDisjoint7 := d₂
    hBasis16 := fun x c => if hc : c = ∅ then hc ▸ right I₀ (hDependsY x) else left I₁ (digitVectorSum _ c hc)
    hFinrankEq7 := diagScale
    side := ⟨Finset.subset_union_left, digitVectorSum, eval_pairing_cancels⟩
    hCoordFamily := hBaseRelation
    hFrameFixed2 := hGeodesicFlip
    hBase45 := hy₀
    extension9 := hZBound
    hYp := ⟨hSubseq, hyp⟩
    thetaProp := fun ω => (hΘ ω).2.1
    consistency := fun ω => hBaseStage K hDerivAux.num (base_proof K dep τ) Z _ _ _ _ _ _ hBaseRelation.1 additionLawsExistIff.injective9
      additionLawsExistIff.kind.2 (additionLawsExistIff.weightSpec3 ω).1 (additionLawsExistIff.weightSpec3 ω).2 (hΘ ω).2.1
    replicate := hU }⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
