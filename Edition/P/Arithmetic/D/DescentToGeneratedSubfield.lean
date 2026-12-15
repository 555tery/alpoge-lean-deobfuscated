/- Reading edition
States base-change invariance of heights, descent of scaled maps to subfields, transfer of
preperiodic bounds from descended maps, and minimality of the map descended to the
preperiodic field.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions
public import P.Arithmetic.B.BasicPreperiodicProperties
public import P.Arithmetic.C.ConjugationInvariance
public import P.Arithmetic.M.MinimalConjugateExistence
public import P.Arithmetic.C.CoefficientDescentToSubfield
public import P.Arithmetic.R.ReductionToMatchedMaps

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def InfinitePlaceSumBaseChange : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (φ : InfinitePlace E → ℝ),
    ∑ v : InfinitePlace F, (v.mult : ℝ) * φ (v.comap (algebraMap E F)) = finrank E F * ∑ w : InfinitePlace E, (w.mult : ℝ) * φ w

def FinitePlaceSumBaseChange : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E), x ≠ 0 →
    ∑ᶠ v : FinitePlace F, log (⨆ i, v.val (x i : F)) = finrank E F * ∑ᶠ w : FinitePlace E, log (⨆ i, w.val (x i))

def LogHeightBaseChange : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E),
    logHeight (fun i => (x i : F)) = finrank E F * logHeight x

def LogHeightBaseChangeReduction : Prop := InfinitePlaceSumBaseChange → FinitePlaceSumBaseChange → LogHeightBaseChange

def DescendedMapExists : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : HomogeneousMap2 F δ) (c : F), c ≠ 0 →
    (∀ e m, c * (f.form e).coeff m ∈ E) → ∃ h : HomogeneousMap2 E δ, ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e

def PreperiodicUnderDescent : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : HomogeneousMap2 F δ) (h : HomogeneousMap2 E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      ∀ x : Fin 2 → E, h.isPreperiodic x ↔ f.isPreperiodic (fun i => (x i : F))

def BoundTransfersFromSubfield : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : HomogeneousMap2 F δ) (h : HomogeneousMap2 E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      (∀ t : F, f.isPreperiodic ![t, 1] → t ∈ E) → ∀ B, h.preperiodicCountAtMost B → f.preperiodicCountAtMost B

def SubfieldCountTransferReduction : Prop := PreperiodicUnderDescent → PreperiodicScaleInvariant → BoundTransfersFromSubfield

def DescendedMapIsMatched : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : HomogeneousMap2 F δ) (c : F)
    (h : HomogeneousMap2 (IntermediateField.adjoin ℚ {t : F | f.isPreperiodic ![t, 1]}) δ),
    isSizeMinimal f → c ≠ 0 → (∀ e, (h.form e).map (algebraMap _ F) = C c * f.form e) → h.MatchedGenerated

def DescendedMatchedReduction : Prop := PreperiodicUnderDescent → ConjugateExists → LogHeightBaseChange → DescendedMapIsMatched

def ReductionStepsImplyUniform : Prop :=
  CountInvariantUnderConjugation → ExistsMinimalConjugate → CoefficientsDescendToSubfield → DescendedMapExists →
      BoundTransfersFromSubfield → DescendedMapIsMatched → PreperiodicBoundImpliesUniform

end ArithmeticCore.UniformDegreeBound2
