/- Reading edition
Defines the coefficient ideal cover problem and establishes equations for sequence
descent, admissible continuation, recursive boundary resolution, and the final coordinate
ideal step.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

namespace SchemeGeometry

namespace CoordinateCoverResolutionEquations

noncomputable def problemCoefficientIdeal (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) : T.scheme.IdealSheafData :=
  @coefficientIdeal T.base _ _ T.scheme T.structureMap2 hWitness.locallyOfFiniteType T.ideal T.mult

abbrev problemCoefficientWeight (T : ResolutionProblem.{u}) : ℕ := coefficientWeight2 T.mult

noncomputable def coefficientCover (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    CoordinateCoverResolution.CoordinateCoverData T :=
  CoordinateCoverResolution.chooseCoordinateCover T hWitness.locallyOfFiniteType (problemCoefficientIdeal T hWitness) (problemCoefficientWeight T)

theorem choose_coordinate_cover_adapted (T : ResolutionProblem.{u})
    (hft : LocallyOfFiniteType T.structureMap2) (W : T.scheme.IdealSheafData) (μ : ℕ)
    (h : ∃ D : CoordinateCoverResolution.CoordinateCoverData T, CoordinateCoverResolution.IsAdaptedCoordinateCover T D hft W μ) :
    CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolution.chooseCoordinateCover T hft W μ) hft W μ := by
  have he : CoordinateCoverResolution.chooseCoordinateCover T hft W μ = h.choose := dif_pos h
  rw [he]
  exact h.choose_spec

theorem coefficient_cover_adapted (T : ResolutionProblem.{u}) (hWitness : T.IsStandard)
    (h : ∃ D : CoordinateCoverResolution.CoordinateCoverData T,
      CoordinateCoverResolution.IsAdaptedCoordinateCover T D hWitness.locallyOfFiniteType (problemCoefficientIdeal T hWitness) (problemCoefficientWeight T)) :
    CoordinateCoverResolution.IsAdaptedCoordinateCover T (coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (problemCoefficientIdeal T hWitness) (problemCoefficientWeight T) :=
  choose_coordinate_cover_adapted T hWitness.locallyOfFiniteType (problemCoefficientIdeal T hWitness) (problemCoefficientWeight T) h

@[reducible] noncomputable def coefficientCoverProjection (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    (coefficientCover T hWitness).total_layout_size_le ⟶ T.scheme :=
  (coefficientCover T hWitness).coverProjection

theorem projection_eq_open_coproduct_map (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    coefficientCoverProjection T hWitness = openCoproductMap T.scheme (coefficientCover T hWitness).opens := rfl

theorem etale_coefficient_cover_projection (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    Etale (coefficientCoverProjection T hWitness) := by
  rw [projection_eq_open_coproduct_map]
  exact etale_open_coproduct_map T.scheme (coefficientCover T hWitness).opens

instance instEtaleCoefficientCoverProjection (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    Etale (coefficientCoverProjection T hWitness) :=
  etale_coefficient_cover_projection T hWitness

theorem smooth_coefficient_cover_projection (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    AlgebraicGeometry.Smooth (coefficientCoverProjection T hWitness) := by
  have : Etale (coefficientCoverProjection T hWitness) := etale_coefficient_cover_projection T hWitness
  infer_instance

instance instSmoothCoefficientCoverProjection (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    AlgebraicGeometry.Smooth (coefficientCoverProjection T hWitness) :=
  smooth_coefficient_cover_projection T hWitness

theorem flat_coefficient_cover_projection (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    AlgebraicGeometry.Flat (coefficientCoverProjection T hWitness) := by
  have : Etale (coefficientCoverProjection T hWitness) := etale_coefficient_cover_projection T hWitness
  infer_instance

instance instFlatCoefficientCoverProjection (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    AlgebraicGeometry.Flat (coefficientCoverProjection T hWitness) :=
  flat_coefficient_cover_projection T hWitness

theorem locally_finite_type_coefficient_proj (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    LocallyOfFiniteType (coefficientCoverProjection T hWitness) := by
  rw [projection_eq_open_coproduct_map]
  exact locally_finite_type_open_coproduct_map T.scheme (coefficientCover T hWitness).opens

instance instLocallyFiniteTypeCoefficientProj (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    LocallyOfFiniteType (coefficientCoverProjection T hWitness) :=
  locally_finite_type_coefficient_proj T hWitness

theorem surjective_projection_of_adapted (T : ResolutionProblem.{u}) (hWitness : T.IsStandard)
    (h : CoordinateCoverResolution.IsAdaptedCoordinateCover T (coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (problemCoefficientIdeal T hWitness) (problemCoefficientWeight T)) :
    Surjective (coefficientCoverProjection T hWitness) := by
  rw [projection_eq_open_coproduct_map]
  exact surjective_open_coproduct_map T.scheme (coefficientCover T hWitness).opens h.covers

@[reducible] noncomputable def coefficientCoverCoordinateIdeal (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    (coefficientCover T hWitness).total_layout_size_le.IdealSheafData :=
  (coefficientCover T hWitness).coverCoordinateIdeal

noncomputable def coefficientCoverProblem (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) : ResolutionProblem.{u} :=
  (coefficientCover T hWitness).coverProblem (problemCoefficientIdeal T hWitness) (problemCoefficientWeight T)

@[simp] theorem coefficient_cover_problem_scheme (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    (coefficientCoverProblem T hWitness).scheme = (coefficientCover T hWitness).total_layout_size_le := rfl

@[simp] theorem coefficient_cover_problem_base (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    (coefficientCoverProblem T hWitness).base = T.base := rfl

@[simp] theorem coefficient_cover_problem_structure_map (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    (coefficientCoverProblem T hWitness).structureMap2 = coefficientCoverProjection T hWitness ≫ T.structureMap2 := rfl

@[simp] theorem coefficient_cover_problem_ideal (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    (coefficientCoverProblem T hWitness).ideal = (problemCoefficientIdeal T hWitness).comap (coefficientCoverProjection T hWitness) := rfl

@[simp] theorem coefficient_cover_problem_mult (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    (coefficientCoverProblem T hWitness).mult = problemCoefficientWeight T := rfl

@[simp] theorem coefficient_cover_problem_boundary (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    (coefficientCoverProblem T hWitness).boundary = T.boundary.map (fun D => D.comap (coefficientCoverProjection T hWitness)) := rfl

@[simp] theorem coefficient_cover_problem_dim (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    (coefficientCoverProblem T hWitness).dim = schemeDimNat (coefficientCover T hWitness).total_layout_size_le := rfl

noncomputable def resolveCoefficientCover (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) (hinv : IsoTransportAxioms.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) :
    MarkedBlowupSequenceData (coefficientCoverProblem T hWitness).structureMap2 (coefficientCoverProblem T hWitness).ideal
      (coefficientCoverProblem T hWitness).mult (coefficientCoverProblem T hWitness).boundary :=
  CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T rc (coefficientCoverProblem T hWitness) (coefficientCoverCoordinateIdeal T hWitness)

theorem resolve_coefficient_cover_eq (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) (hinv : IsoTransportAxioms.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) :
    resolveCoefficientCover T hWitness hinv rc =
      CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T rc (coefficientCoverProblem T hWitness) (coefficientCoverCoordinateIdeal T hWitness) := rfl

theorem sequence_pullback_of_descent_some {T S : ResolutionProblem.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) {d : BlowupSequenceData T.scheme}
    (hd : CoordinateCoverResolution.exists_factor_of_surjective T S φ s = some d) :
    IsSequencePullback φ s.toBlowupSequenceData.toBlowupSequence d.toBlowupSequence := by
  by_cases hex : ∃ e : BlowupSequenceData T.scheme, IsSequencePullback φ s.toBlowupSequenceData.toBlowupSequence e.toBlowupSequence
  · have he : CoordinateCoverResolution.exists_factor_of_surjective T S φ s = some hex.choose := dif_pos hex
    rw [he] at hd
    have h2 : hex.choose = d := Option.some.inj hd
    exact h2 ▸ hex.choose_spec
  · have he : CoordinateCoverResolution.exists_factor_of_surjective T S φ s = none := dif_neg hex
    rw [he] at hd
    simp at hd

theorem descent_some_of_exists_pullback {T S : ResolutionProblem.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (h : ∃ d : BlowupSequenceData T.scheme, IsSequencePullback φ s.toBlowupSequenceData.toBlowupSequence d.toBlowupSequence) :
    ∃ d : BlowupSequenceData T.scheme, CoordinateCoverResolution.exists_factor_of_surjective T S φ s = some d :=
  ⟨h.choose, dif_pos h⟩

theorem descent_none_of_no_pullback {T S : ResolutionProblem.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (h : ¬ ∃ d : BlowupSequenceData T.scheme, IsSequencePullback φ s.toBlowupSequenceData.toBlowupSequence d.toBlowupSequence) :
    CoordinateCoverResolution.exists_factor_of_surjective T S φ s = none :=
  dif_neg h

theorem resolution_of_sequence_of_admissible (T : ResolutionProblem.{u}) (d : BlowupSequenceData T.scheme)
    (h : d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    CoordinateCoverResolution.resolutionOfSequence T d =
      (d.toMarked T.structureMap2 T.ideal T.mult T.boundary h).toPrincipalization2 :=
  dif_pos h

theorem resolution_of_sequence_of_inadmissible (T : ResolutionProblem.{u}) (d : BlowupSequenceData T.scheme)
    (h : ¬ d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    CoordinateCoverResolution.resolutionOfSequence T d = CoordinateCoverResolution.emptyResolution T :=
  dif_neg h

theorem admissible_resolution_sequence_eq (T : ResolutionProblem.{u}) (d : BlowupSequenceData T.scheme)
    (h : d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    (CoordinateCoverResolution.resolutionOfSequence T d).toBlowupSequence2 = d.toBlowupSequence := by
  rw [resolution_of_sequence_of_admissible T d h,
    BlowupSequenceData.toMarked_toPrincipalization_eq]

theorem resolution_eq_of_descent_some (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (hWitness : T.IsStandard)
    (hNonzero : orderLocus T.ideal T.mult ≠ ∅)
    (hTransformedHyp : (CoordinateCoverResolution.removeUnitBoundary T).IsStandard) (d : BlowupSequenceData T.scheme)
    (hd : CoordinateCoverResolution.exists_factor_of_surjective (CoordinateCoverResolution.removeUnitBoundary T)
        (coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp)
        (coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp)
        (resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp hinv rc) = some d) :
    CoordinateCoverResolution.nodePositions hinv T rc = CoordinateCoverResolution.resolutionOfSequence T d := by
  have key : CoordinateCoverResolution.resolveStandardProblem hinv T rc hWitness = CoordinateCoverResolution.resolutionOfSequence T d := by
    show (match CoordinateCoverResolution.exists_factor_of_surjective (CoordinateCoverResolution.removeUnitBoundary T)
            (coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp)
            (coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp)
            (resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp hinv rc) with
          | some e => CoordinateCoverResolution.resolutionOfSequence T e
          | none => CoordinateCoverResolution.emptyResolution T) = CoordinateCoverResolution.resolutionOfSequence T d
    rw [hd]
  unfold CoordinateCoverResolution.nodePositions
  rw [dif_pos hWitness, if_neg hNonzero, key]

theorem resolution_eq_of_admissible_descent (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (hWitness : T.IsStandard)
    (hNonzero : orderLocus T.ideal T.mult ≠ ∅)
    (hTransformedHyp : (CoordinateCoverResolution.removeUnitBoundary T).IsStandard) (d : BlowupSequenceData T.scheme)
    (hd : CoordinateCoverResolution.exists_factor_of_surjective (CoordinateCoverResolution.removeUnitBoundary T)
        (coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp)
        (coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp)
        (resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp hinv rc) = some d)
    (hm : d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    CoordinateCoverResolution.nodePositions hinv T rc =
      (d.toMarked T.structureMap2 T.ideal T.mult T.boundary hm).toPrincipalization2 := by
  rw [resolution_eq_of_descent_some hinv T rc hWitness hNonzero hTransformedHyp d hd, resolution_of_sequence_of_admissible T d hm]

theorem resolution_eq_empty_of_descent_none (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (hWitness : T.IsStandard)
    (hNonzero : orderLocus T.ideal T.mult ≠ ∅)
    (hTransformedHyp : (CoordinateCoverResolution.removeUnitBoundary T).IsStandard)
    (hd : CoordinateCoverResolution.exists_factor_of_surjective (CoordinateCoverResolution.removeUnitBoundary T)
        (coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp)
        (coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp)
        (resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp hinv rc) = none) :
    CoordinateCoverResolution.nodePositions hinv T rc = CoordinateCoverResolution.emptyResolution T := by
  have key : CoordinateCoverResolution.resolveStandardProblem hinv T rc hWitness = CoordinateCoverResolution.emptyResolution T := by
    show (match CoordinateCoverResolution.exists_factor_of_surjective (CoordinateCoverResolution.removeUnitBoundary T)
            (coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp)
            (coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp)
            (resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp hinv rc) with
          | some e => CoordinateCoverResolution.resolutionOfSequence T e
          | none => CoordinateCoverResolution.emptyResolution T) = CoordinateCoverResolution.emptyResolution T
    rw [hd]
  unfold CoordinateCoverResolution.nodePositions
  rw [dif_pos hWitness, if_neg hNonzero, key]

@[simp] theorem empty_resolution_length (T : ResolutionProblem.{u}) :
    (CoordinateCoverResolution.emptyResolution T).length = 0 :=
  trivialMarkedData_sequence_length T.structureMap2 T.ideal T.mult T.boundary

section Append

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem continuation_some_of_admissible (s : MarkedBlowupSequenceData p I m E) (d : BlowupSequenceData (s.obj s.length))
    (h : d.MarkedAdmissible (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    CoordinateCoverResolution.admissibleContinuation s d =
      some (d.toMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h) :=
  dif_pos h

theorem continuation_none_of_inadmissible (s : MarkedBlowupSequenceData p I m E) (d : BlowupSequenceData (s.obj s.length))
    (h : ¬ d.MarkedAdmissible (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    CoordinateCoverResolution.admissibleContinuation s d = none :=
  dif_neg h

theorem append_if_admissible_of_admissible (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (d : BlowupSequenceData (s.obj s.length))
    (h : d.MarkedAdmissible (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    CoordinateCoverResolution.appendIfAdmissible hinv s d =
      s.append4 (d.toMarked (s.proj s.length ≫ p) (s.ideal s.length) m
        (s.boundary s.length) h) hinv := by
  have hr := continuation_some_of_admissible s d h
  show (match CoordinateCoverResolution.admissibleContinuation s d with
        | some t => s.append4 t hinv
        | none => s) = _
  rw [hr]

theorem append_if_admissible_of_inadmissible (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (d : BlowupSequenceData (s.obj s.length))
    (h : ¬ d.MarkedAdmissible (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    CoordinateCoverResolution.appendIfAdmissible hinv s d = s := by
  have hr := continuation_none_of_inadmissible s d h
  show (match CoordinateCoverResolution.admissibleContinuation s d with
        | some t => s.append4 t hinv
        | none => s) = _
  rw [hr]

end Append

noncomputable def auxiliaryProblem (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : ResolutionProblem.{u} :=
  CoordinateCoverResolution.transformedAuxiliaryProblem S s hft extra keep

@[simp] theorem auxiliary_problem_scheme (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (auxiliaryProblem S s hft extra keep).scheme = s.obj s.length := rfl

@[simp] theorem auxiliary_problem_mult (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (auxiliaryProblem S s hft extra keep).mult = coefficientWeight2 S.mult := rfl

@[simp] theorem auxiliary_problem_boundary (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (auxiliaryProblem S s hft extra keep).boundary = extra ++ (s.boundary s.length).drop keep := rfl

theorem auxiliary_problem_structure_map (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (auxiliaryProblem S s hft extra keep).structureMap2 = s.proj s.length ≫ S.structureMap2 := rfl

theorem append_recursive_of_dim_le (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (offset5 : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hdim : (auxiliaryProblem S s hft extra keep).dim ≤ T.dim) :
    CoordinateCoverResolution.appendRecursiveResolution hinv T rc S s extra keep offset5 =
      CoordinateCoverResolution.appendIfAdmissible hinv s
        (BlowupSequenceData.ofBlowupSequence (rc (auxiliaryProblem S s hft extra keep) hdim offset5).toBlowupSequence2) := by
  unfold CoordinateCoverResolution.appendRecursiveResolution
  rw [dif_pos hft]
  exact dif_pos hdim

theorem append_recursive_of_not_locally_ft (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (offset5 : ℕ)
    (hft : ¬ LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2)) :
    CoordinateCoverResolution.appendRecursiveResolution hinv T rc S s extra keep offset5 = s := by
  unfold CoordinateCoverResolution.appendRecursiveResolution
  exact dif_neg hft

theorem append_recursive_of_dim_not_le (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (offset5 : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hdim : ¬ (auxiliaryProblem S s hft extra keep).dim ≤ T.dim) :
    CoordinateCoverResolution.appendRecursiveResolution hinv T rc S s extra keep offset5 = s := by
  unfold CoordinateCoverResolution.appendRecursiveResolution
  rw [dif_pos hft]
  exact dif_neg hdim

@[simp] theorem iterate_boundary_resolution_zero (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (S : ResolutionProblem.{u}) :
    CoordinateCoverResolution.iterateBoundaryResolution hinv T rc S 0 =
      trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary := rfl

theorem iterate_boundary_resolution_succ (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (S : ResolutionProblem.{u}) (j : ℕ) :
    CoordinateCoverResolution.iterateBoundaryResolution hinv T rc S (j + 1) =
      CoordinateCoverResolution.appendRecursiveResolution hinv T rc S (CoordinateCoverResolution.iterateBoundaryResolution hinv T rc S j) [] 0 j := rfl

theorem resolve_with_coordinate_ideal_eq (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (S : ResolutionProblem.{u})
    (H : S.scheme.IdealSheafData) :
    CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T rc S H =
      CoordinateCoverResolution.appendRecursiveResolution hinv T rc S
        (CoordinateCoverResolution.iterateBoundaryResolution hinv T rc S S.boundary.length)
        [CoordinateCoverResolution.finalTransform (CoordinateCoverResolution.iterateBoundaryResolution hinv T rc S S.boundary.length) H]
        S.boundary.length 0 := rfl

end CoordinateCoverResolutionEquations

end SchemeGeometry
