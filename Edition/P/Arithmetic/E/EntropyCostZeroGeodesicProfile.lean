/- Reading edition
Derives a geodesic profile with parameter zero from an entropy cost hypothesis on a finite
weighted family.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic
import P.Auxiliary.L.LocalLawsAndBoxCouplings

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem isGeodesicProfile_zero_of_entropy {β : Type} [Fintype β] {V : β → IntegerObservable} {w : β → ℝ} {I : Finset CoordSlot}
    (h : HasEntropyCost V w I) : JointLawApproximation V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self])⟩

theorem boxApprox_holds : BoxApproxReduction := by
  intro hScalingLaws hInitialInput hFirstConsequence A d n ι _ _ K dep τ hDerivAux hKey
  obtain ⟨hVariation, box_approx_marginal, -, -, -, -, -, hDisjointBoxFamily, hExtendShiftedFamily, -⟩ := hScalingLaws.var
  have hInitial := hInitialInput K dep τ hDerivAux.num hKey
  have hConsequence := hFirstConsequence K hDerivAux.num (LayeredIndex K dep)
  obtain ⟨leftFamily, I₁, -, hLeftFamily⟩ := hDisjointBoxFamily (∅ : Finset CoordSlot) (budget K dep ∘ Sum.inl)
  obtain ⟨rightFamily, I₂, hdisj, hRightFamily⟩ := hDisjointBoxFamily I₁ (budget K dep ∘ Sum.inr)
  have hExtendedFamily := hExtendShiftedFamily leftFamily (budget K dep ∘ Sum.inl) 0 0 rightFamily (fun _ _ => 0) (budget K dep ∘ Sum.inr)
    (fun _ => 0) I₁ I₂ hRightFamily hdisj (by intro b x y h; rfl) hLeftFamily.1 (isGeodesicProfile_zero_of_entropy hLeftFamily)
    (fun _ => le_rfl) (by simp [prob])
  have hCombinedProfile : JointLawApproximation (Sum.elim leftFamily rightFamily) (budget K dep) 0 := by
    convert hExtendedFamily using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have hLeftProfile : JointLawApproximation (Sum.elim leftFamily rightFamily ∘ Sum.inl) (budget K dep ∘ Sum.inl) 0 :=
    hVariation _ _ _ hCombinedProfile ⟨Sum.inl, Sum.inl_injective⟩
  have hReindexedProfile : JointLawApproximation (Sum.elim leftFamily rightFamily ∘ base_proof K dep τ) (budget K dep ∘ base_proof K dep τ) 0 :=
    hVariation _ _ _ hCombinedProfile ⟨base_proof K dep τ, hInitial.injective8⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hDerivAux.lift16 (Sum.elim leftFamily rightFamily ∘ Sum.inl) (budget K dep ∘ Sum.inl) (activeLayerWeight K dep τ)
    (fun x => ⟨(hInitial.size (.inl x)).1, box_approx_marginal _ _ _ hLeftProfile x⟩) hInitial.card.2.1 hInitial.sum.1
  obtain ⟨yp, hProfilePoint, hyp, -⟩ := hDerivAux.lift16 (Sum.elim leftFamily rightFamily) (budget K dep) (action2 K dep τ)
    (fun x => ⟨(hInitial.size x).1, box_approx_marginal _ _ _ hCombinedProfile x⟩) hInitial.card.1 hInitial.sum.2.1
  choose Θ hΘ using fun ω => hDerivAux.lift16 (Sum.elim leftFamily rightFamily ∘ base_proof K dep τ) (budget K dep ∘ base_proof K dep τ)
    (exceptionRateNNReal K dep τ ω) (fun x => ⟨(hInitial.size _).1, box_approx_marginal _ _ _ hReindexedProfile x⟩) hInitial.card.2.2 (hInitial.sum.2.2 ω)
  have ha0 : ∀ x : LayeredIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl → prodA K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim leftFamily rightFamily
    y₀ := y₀
    yp := yp
    Θ := Θ
    hDisjoint7 := hdisj
    hBasis16 := fun x => hLeftFamily.1 x
    hFinrankEq7 := fun x => hRightFamily.1 x
    hCoordFamily := hCombinedProfile
    hFrameFixed2 := hReindexedProfile
    hBase45 := hy₀
    extension9 := hConsequence.ext Sum.inl _ _ _ _ _ _ _ Sum.inl_injective (fun _ _ => rfl) ha0 hy₀
    hYp := ⟨hProfilePoint, hyp⟩
    thetaProp := fun ω => (hΘ ω).2.1
    consistency := fun ω => hConsequence.ext (base_proof K dep τ) _ _ _ _ _ _ _ hInitial.injective8 (hInitial.hRestrict17 ω).1
      (hInitial.hRestrict17 ω).2 (hΘ ω).2.1 }⟩

end ArithmeticCore.E.InfiniteDepthScaling
