/- Reading edition
Defines the ideal and boundary for each restriction branch and identifies the boundary
step with a lifted resolution, prepending an identity blowup in the nonunit case.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Classical

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

noncomputable abbrev identityPullbackIdeal (T : ResolutionProblem.{u}) : T.scheme.IdealSheafData :=
  T.ideal.comap (𝟙 T.scheme)

noncomputable abbrev identityPullbackBoundary (T : ResolutionProblem.{u}) : List T.scheme.IdealSheafData :=
  T.boundary.map (fun D => D.comap (𝟙 T.scheme))

@[simp]
theorem identity_pullback_boundary_eq (T : ResolutionProblem.{u}) : identityPullbackBoundary T = T.boundary := by
  simp [identityPullbackBoundary]

noncomputable abbrev identityBlowupTransformIdeal (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  frobeniusRootMatrix ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (exceptionalIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) T.mult

noncomputable abbrev identityBlowupBoundary (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List T.scheme.IdealSheafData :=
  (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
      (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) ++
    [exceptionalIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)]

noncomputable def liftRestrictedResolution (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (hdn : (restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim ∧ AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdn.1)).toBlowupSequenceData.CentersAvoidComponents) :
    BlowupSequenceData T.scheme :=
  letI := hdn.2
  pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdn.1)).toBlowupSequenceData
    hres hno hpr

theorem boundary_component_ideal_of_open (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult}) :
    boundaryComponentIdeal T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  boundaryComponentIdeal_of_open T j hj h

theorem boundary_component_ideal_of_not_open (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult}) :
    boundaryComponentIdeal T j hj = ⊤ :=
  boundaryComponentIdeal_of_not_open T j hj h

theorem boundary_step_of_component_eq_top (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : orderLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hDataZ : boundaryComponentIdeal T j hj = ⊤)
    (hdn : (restrictedBoundaryProblem T j hj (identityPullbackIdeal T) (identityPullbackBoundary T)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictedBoundaryProblem T j hj (identityPullbackIdeal T)
      (identityPullbackBoundary T)) hdn.1)).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (liftRestrictedResolution hres hno T alg j hj (identityPullbackIdeal T) (identityPullbackBoundary T) hdn hpr).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    exists_power_series_correction hres hno T alg j =
      ((liftRestrictedResolution hres hno T alg j hj (identityPullbackIdeal T) (identityPullbackBoundary T) hdn hpr).toMarked
        T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2 := by
  have := hdn.2
  refine (boundary_step_of_componentIdeal_top hres hno T alg j hj hcs hDataZ).trans ?_
  exact lift_boundary_eq_of_admissible hres hno T alg j hj (identityPullbackIdeal T) (identityPullbackBoundary T) id
    hdn.1 hpr hMarkedAdmissible

theorem boundary_step_of_component_ne_top (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : orderLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hDataZ : boundaryComponentIdeal T j hj ≠ ⊤)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (hdn : (restrictedBoundaryProblem T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictedBoundaryProblem T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj))
        hdn.1)).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftRestrictedResolution hres hno T alg j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj)
          hdn hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    exists_power_series_correction hres hno T alg j =
      ((BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
          (liftRestrictedResolution hres hno T alg j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj)
            hdn hpr)).toMarked
        T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2 := by
  have := hdn.2
  refine (boundary_step_of_identity_blowup hres hno T alg j hj hcs hDataZ hb).trans ?_
  exact lift_boundary_eq_of_admissible hres hno T alg j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj)
    (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb) hdn.1 hpr hMarkedAdmissible

end BoundaryStepCompatibility

end SchemeGeometry
