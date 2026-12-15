/- Reading edition
Proves smooth fibers exist by forming the open set of base points with smooth fibers and
applying smoothness and openness inputs for the nodal family.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



theorem smooth_fiber_existence_step : SmoothFiberExistenceStep := by
  open AlgebraicGeometry CategoryTheory Limits in
  intro _ hSI hCS hSL Φ E _ t ht
  let V : Φ.T.Opens := ⟨{τ | Φ.HasSmoothFiberAt τ}, (hCS Φ).2.1⟩
  have : SmoothOfRelativeDimension 1 (Φ.π ∣_ V) := hSL Φ V (fun τ h => h)
  have hr : Set.range t ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : x = IsLocalRing.closedPoint E := Subsingleton.elim _ _
    subst hx
    exact ht
  let t' := IsOpenImmersion.lift V.ι t hr
  have ht' : t' ≫ V.ι = t := IsOpenImmersion.lift_fac _ _ _
  have : SmoothOfRelativeDimension 1 (pullback.snd (Φ.π ∣_ V) t') :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback (Φ.π ∣_ V) t') ‹_›
  have : GeometricallyIntegral (pullback.snd (Φ.π ∣_ V) t') := hSI _ _ _
  have hP : IsPullback (pullback.fst (Φ.π ∣_ V) t' ≫ (Φ.π ⁻¹ᵁ V).ι)
      (pullback.snd (Φ.π ∣_ V) t') Φ.π t := by
    have h := (IsPullback.of_hasPullback (Φ.π ∣_ V) t').paste_horiz
      (isPullback_morphismRestrict Φ.π V).flip
    rwa [ht'] at h
  exact ⟨NodalFamily2.RelativeHeightBounds.mk (SmoothCurveData.mk (pullback (Φ.π ∣_ V) t') (pullback.snd _ _))
    t _ hP, rfl⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
