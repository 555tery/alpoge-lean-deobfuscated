/- Reading edition
Constructs a candidate resolution by lifting a lower-dimensional boundary sequence,
optionally prepending an identity blowup, and returning the trivial sequence when required
checks fail.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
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

namespace BlowupSequenceData

def prependObj {X : Scheme.{u}} (d : BlowupSequenceData X) : ℕ → Scheme.{u}
  | 0 => X
  | (n + 1) => d.obj n

def prependMap {X : Scheme.{u}} (d : BlowupSequenceData X) :
    (i : ℕ) → d.prependObj (i + 1) ⟶ d.prependObj i
  | 0 => d.isoZero.hom
  | (n + 1) => d.map n

def prependCenter {X : Scheme.{u}} (d : BlowupSequenceData X) (Z : X.IdealSheafData) :
    (i : ℕ) → (d.prependObj i).IdealSheafData
  | 0 => Z
  | (n + 1) => d.center n

theorem prepend_step_spec {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hDataZ : isBlowup (𝟙 X) Z) (d : BlowupSequenceData X) (i : ℕ) (hi : i < d.length + 1) :
    isBlowup (d.prependMap i) (d.prependCenter Z i) := by
  cases i with
  | zero =>
      have h := hDataZ.comp_iso d.isoZero
      rw [Category.comp_id] at h
      exact h
  | succ n =>
      exact d.stepSpec n (by omega)

def prependIdentityBlowup {X : Scheme.{u}} (Z : X.IdealSheafData) (hDataZ : isBlowup (𝟙 X) Z)
    (d : BlowupSequenceData X) : BlowupSequenceData X where
  length := d.length + 1
  obj := d.prependObj
  map := d.prependMap
  isoZero := Iso.refl X
  center := d.prependCenter Z
  stepSpec := fun i hi => prepend_step_spec Z hDataZ d i hi

section Descent2

variable {X : Scheme.{u}} (Z : X.IdealSheafData) (hDataZ : isBlowup (𝟙 X) Z) (d : BlowupSequenceData X)

@[simp] theorem prependIdentityBlowup_length : (prependIdentityBlowup Z hDataZ d).length = d.length + 1 := rfl

@[simp] theorem prependIdentityBlowup_obj_zero : (prependIdentityBlowup Z hDataZ d).obj 0 = X := rfl

@[simp] theorem prependIdentityBlowup_obj_succ (n : ℕ) : (prependIdentityBlowup Z hDataZ d).obj (n + 1) = d.obj n := rfl

@[simp] theorem prependIdentityBlowup_map_zero : (prependIdentityBlowup Z hDataZ d).map 0 = d.isoZero.hom := rfl

@[simp] theorem prependIdentityBlowup_map_succ (n : ℕ) : (prependIdentityBlowup Z hDataZ d).map (n + 1) = d.map n := rfl

@[simp] theorem prependIdentityBlowup_isoZero : (prependIdentityBlowup Z hDataZ d).isoZero = Iso.refl X := rfl

@[simp] theorem prependIdentityBlowup_center_zero : (prependIdentityBlowup Z hDataZ d).center 0 = Z := rfl

@[simp] theorem prependIdentityBlowup_center_succ (n : ℕ) : (prependIdentityBlowup Z hDataZ d).center (n + 1) = d.center n := rfl

end Descent2

def CentersAvoidComponents {S : Scheme.{u}} (d : BlowupSequenceData S) : Prop :=
  ∀ i, i < d.length → ∀ W ∈ irreducibleComponents ↥(d.obj i),
    ¬ W ⊆ ((d.center i).support : Set ↥(d.obj i))

end BlowupSequenceData

namespace BoundaryStepCompatibility

def boundaryComponentsInOrderLocus (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult}

noncomputable def boundaryComponentIdeal (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  if h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult} then
    Scheme.Hom.ker
      (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
          ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
              connectedComponent x ⊆
                ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult}, h⟩ ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι)
  else ⊤

theorem boundaryComponentIdeal_of_open (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult}) :
    boundaryComponentIdeal T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) := dif_pos h

theorem boundaryComponentIdeal_of_not_open (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult}) :
    boundaryComponentIdeal T j hj = ⊤ := by
  exact dif_neg h

noncomputable def restrictedBoundaryProblem (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) : ResolutionProblem.{u} :=
  T.subst (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2)
    (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    (((E₀.eraseIdx j).take (T.boundary.length - 1)).map
      (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))

noncomputable def exists_factor_of_surjective (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupSequenceData T.scheme → BlowupSequenceData T.scheme) : T.Resolution3 :=
  if hdn : (restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme then
    letI := hdn.2
    if hpr : (MarkedBlowupSequenceData.ofMarkedSequence
        (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdn.1)).toBlowupSequenceData.CentersAvoidComponents then
      if hMarkedAdmissible : (pre (pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdn.1)).toBlowupSequenceData
          hres hno hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary then
        ((pre (pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
            (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdn.1)).toBlowupSequenceData
            hres hno hpr)).toMarked T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2
      else trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary
    else trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary
  else trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary

theorem lift_boundary_eq_of_admissible (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupSequenceData T.scheme → BlowupSequenceData T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdim)).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (pre (pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdim)).toBlowupSequenceData
        hres hno hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    exists_factor_of_surjective hres hno T alg j hj I₀ E₀ pre =
      ((pre (pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdim)).toBlowupSequenceData
          hres hno hpr)).toMarked T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2 := by
  have h1 : (restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_pos hMarkedAdmissible))

theorem lift_boundary_of_failed_prerequisites (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupSequenceData T.scheme → BlowupSequenceData T.scheme)
    (h : ¬ ((restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)) :
    exists_factor_of_surjective hres hno T alg j hj I₀ E₀ pre =
      trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary := by
  unfold exists_factor_of_surjective
  exact dif_neg h

theorem lift_boundary_of_center_contains_comp (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupSequenceData T.scheme → BlowupSequenceData T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim)
    (hpr : ¬ (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdim)).toBlowupSequenceData.CentersAvoidComponents) :
    exists_factor_of_surjective hres hno T alg j hj I₀ E₀ pre =
      trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary := by
  have hdn : (restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  have hNotPred : ¬ (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdn.1)).toBlowupSequenceData.CentersAvoidComponents := hpr
  unfold exists_factor_of_surjective
  rw [dif_pos hdn, dif_neg hNotPred]

theorem lift_boundary_of_not_admissible (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupSequenceData T.scheme → BlowupSequenceData T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdim)).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : ¬ (pre (pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictedBoundaryProblem T j hj I₀ E₀) hdim)).toBlowupSequenceData
        hres hno hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    exists_factor_of_surjective hres hno T alg j hj I₀ E₀ pre =
      trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary := by
  have h1 : (restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_neg hMarkedAdmissible))

noncomputable def exists_power_series_correction (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) : T.Resolution3 :=
  if hj : j < T.boundary.length then
    if orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme) then
      trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary
    else
      if boundaryComponentIdeal T j hj = ⊤ then
        exists_factor_of_surjective hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
          (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id
      else
        if hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj) then
          exists_factor_of_surjective hres hno T alg j hj
            (frobeniusRootMatrix ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
              (exceptionalIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) T.mult)
            ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
                (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) ++
              [exceptionalIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)])
            (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb)
        else trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary
  else trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary

theorem boundary_step_of_index_out_of_range (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ)
    (hj : ¬ j < T.boundary.length) :
    exists_power_series_correction hres hno T alg j = trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary := by
  unfold exists_power_series_correction
  exact dif_neg hj

theorem boundary_step_of_empty_orderLocus (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    exists_power_series_correction hres hno T alg j = trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary := by
  unfold exists_power_series_correction
  rw [dif_pos hj, if_pos hcs]

theorem boundary_step_of_componentIdeal_top (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : orderLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hDataZ : boundaryComponentIdeal T j hj = ⊤) :
    exists_power_series_correction hres hno T alg j =
      exists_factor_of_surjective hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
        (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id := by
  unfold exists_power_series_correction
  rw [dif_pos hj, if_neg hcs, if_pos hDataZ]

theorem boundary_step_of_identity_blowup (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : orderLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hDataZ : boundaryComponentIdeal T j hj ≠ ⊤) (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) :
    exists_power_series_correction hres hno T alg j =
      exists_factor_of_surjective hres hno T alg j hj
        (frobeniusRootMatrix ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
          (exceptionalIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) T.mult)
        ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
            (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) ++
          [exceptionalIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)])
        (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb) := by
  unfold exists_power_series_correction
  rw [dif_pos hj, if_neg hcs, if_neg hDataZ, dif_pos hb]

theorem boundary_step_of_no_identity_blowup (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : orderLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hDataZ : boundaryComponentIdeal T j hj ≠ ⊤) (hb : ¬ isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj)) :
    exists_power_series_correction hres hno T alg j = trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary := by
  unfold exists_power_series_correction
  rw [dif_pos hj, if_neg hcs, if_neg hDataZ, dif_neg hb]

noncomputable def resolveBoundaryStep (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) : T.Resolution3 :=
  exists_power_series_correction hres hno T alg j

theorem resolveBoundaryStep_eq (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    (alg : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) (j : ℕ) :
    resolveBoundaryStep hres hno T alg j = exists_power_series_correction hres hno T alg j := rfl

end BoundaryStepCompatibility

end SchemeGeometry
