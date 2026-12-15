/- Reading edition
Defines local coefficient estimates, marked height base change and global polar form
bounds, then organizes their implications for pointed and uniform differential heights.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton
import P.GeometricBounds.P.PointedDifferentialStatements

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
open Genus2 (IsMonicPole SupportedIn)
open Genus2.LaurentFiltrations (CellDecomposition)
open Approximation3 (IsGenusGapAlgebra AuxiliaryBounds3 NonarchBoundedSeriesRing ConvergentLaurentAlgebra PlaneModelInjectiveNearZero AreaMeanValueInequalities FieldProperties)

def MonicPoleInverseSupport : Prop := ∀ (E : Type) [Field E] (S : Subring E) (k : ℕ) (u : E⸨X⸩), IsMonicPole k u → SupportedIn S u →
  SupportedIn S u⁻¹

def CommonDenominatorBound2 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), IsPointedSmoothFormDisk g χ v ι μ →
  IsPolarForm2 m χ η → IsSmoothFormDisk g v ι μ ∧ ∃ (y : E⸨X⸩) (a : Fin n → E) (N : ℕ), IsMonicPole (2 * g) y ∧
    SupportedIn {b | v b ≤ 1} y ∧ (∀ i, v (a i) ≤ 1) ∧ ∀ Ψ : F⸨X⸩ →+* E⸨X⸩, (∀ b : A, Ψ b.1 = ι b) →
      (∏ i, (y - algebraMap E _ (a i))) ^ N * Ψ η ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
        (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1))

def FinitePlacePolarCoeffBound : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g n m : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E)
  (η : F⸨X⸩), 0 < g → 0 < m → IsGenusGapAlgebra g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsPointedSmoothFormDisk g χ w.1 ι μ →
    IsPolarForm2 m χ η → IsIntegralForm2 m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def InfinitePlacePolarCoeffBound : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → IsGenusGapAlgebra g A →
  IsPointedSmoothFormDisk g χ (InfinitePlace.mk σ).1 ι μ → IsPolarForm2 m χ η → HasUnitMass2 m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def MarkedHeightBaseChange : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g n : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F), IsGenusGapAlgebra g A → IsGenusGapAlgebra g (extend2 A E) ∧
    ∃ χ' : Fin n → extend2 A E →ₐ[E] E, SamePoints2 χ χ' ∧
      ∀ h : ℝ, MarkedHeightLe2 g χ h → MarkedHeightLe2 g χ' (finrank F E * h)

def PolarFormBoundOfMarkedHeight : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (h : ℝ), 0 < g → 0 < m → IsGenusGapAlgebra g A → MarkedHeightLe2 g χ h →
    PolarFormsLe2 m χ (m * (h + 4 * finrank ℚ F))

def PointedDifferentialOfMarkedHeight : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → MarkedHeightAt2 g n r ε B → PointedDifferentialHeightBound g n r ε (B + 4 * r)

def UniformDifferentialOfEmptyMarking : Prop := ∀ (g r : ℕ) (ε B : ℝ), PointedDifferentialHeightBound g 0 r ε B → UniformDifferentialHeightBound g r ε B

def FinitePolarBoundFromPlaneModel : Prop := AuxiliaryBounds3 → NonarchBoundedSeriesRing → MonicPoleInverseSupport → CommonDenominatorBound2 → FinitePlacePolarCoeffBound

def InfinitePolarBoundFromPlaneModel : Prop := AuxiliaryBounds3 → ConvergentLaurentAlgebra → PlaneModelInjectiveNearZero → AreaMeanValueInequalities → CommonDenominatorBound2 → InfinitePlacePolarCoeffBound

def MarkedHeightBaseChangeFromCells : Prop := CellDecomposition → FieldProperties → MarkedHeightBaseChange

def PolarFormBoundFromLocalEstimates : Prop := FieldProperties → FinitePlacePolarCoeffBound → InfinitePlacePolarCoeffBound → PolarFormBoundOfMarkedHeight

def PointedDifferentialFromPolarBounds : Prop := MarkedHeightBaseChange → PolarFormBoundOfMarkedHeight → PointedDifferentialOfMarkedHeight

structure AuxiliaryParameterEstimates : Prop where
  denominator2 : MonicPoleInverseSupport
  clear : CommonDenominatorBound2
  pullEstimate : FinitePolarBoundFromPlaneModel
  convergenceEstimate : InfinitePolarBoundFromPlaneModel
  cellBound : MarkedHeightBaseChangeFromCells
  combinedEstimate : PolarFormBoundFromLocalEstimates
  parameterBound3 : PointedDifferentialFromPolarBounds
  remainingBound : UniformDifferentialOfEmptyMarking

theorem AuxiliaryParameterEstimates.top (h : AuxiliaryParameterEstimates) (cells : CellDecomposition) (pull : AuxiliaryBounds3) (approximation3 : NonarchBoundedSeriesRing) (convergent : ConvergentLaurentAlgebra)
    (momentData : PlaneModelInjectiveNearZero) (area_mean_value_inequalities2 : AreaMeanValueInequalities) (slot_optional_label_card_le : FieldProperties) : PointedDifferentialOfMarkedHeight ∧ UniformDifferentialOfEmptyMarking := by
  have denominator2 : MonicPoleInverseSupport := h.denominator2
  have clear : CommonDenominatorBound2 := h.clear
  have pullEstimate : FinitePlacePolarCoeffBound := h.pullEstimate pull approximation3 denominator2 clear
  have convergenceEstimate : InfinitePlacePolarCoeffBound := h.convergenceEstimate pull convergent momentData area_mean_value_inequalities2 clear
  have cellBound : MarkedHeightBaseChange := h.cellBound cells slot_optional_label_card_le
  have combinedEstimate : PolarFormBoundOfMarkedHeight := h.combinedEstimate slot_optional_label_card_le pullEstimate convergenceEstimate
  have parameterBound3 : PointedDifferentialOfMarkedHeight := h.parameterBound3 cellBound combinedEstimate
  have remainingBound : UniformDifferentialOfEmptyMarking := h.remainingBound
  exact ⟨parameterBound3, remainingBound⟩

end ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
