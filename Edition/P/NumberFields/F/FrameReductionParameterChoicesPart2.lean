/- Reading edition
Defines the auxiliary parameter regime and the lifted value contexts built from a frame
reduction, and states as propositions that these contexts are admissible and meet the
size, base and representation estimates.
-/

import P.NumberFields.F.FrameLatticeStageValueEstimatesPart2

namespace ArithmeticCore.NumberFields.SlopeEstimates
def slopeGrowthBound (m : ℕ) : ℕ := (200 * m ^ 3) ^ (6000 * m * E.combinedParameterBound 2000 m ^ 2)
end ArithmeticCore.NumberFields.SlopeEstimates

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField
open ArithmeticCore.E (FrobeniusData ParameterSet ContainsSpecialLinear2 hWMeasurable combinedParameterBound)

structure ParameterRegime (F : Type) [Field F] [NumberField F] (n Q U p j₀ : ℕ) (J t : ℝ) : Prop where
  Q_lower_bound : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ Q ^ 100 ≤ U ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (Module.finrank ℚ F)) → 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U
  size : (U : ℝ) ^ 36 * (interpolationHeightBound2 F n (U ^ 13) + t ^ 2) ≤ J ∧ degreeErrorConstant F ≤ interpolationHeightBound2 F n (U ^ 13) ∧
    1 ≤ interpolationHeightBound2 F n (U ^ 13) ∧ logRootDiscriminant F ≤ J
  level : 10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ combinedParameterBound 2000 n ≤ J ∧ Real.log J ≤ t
def quadraticErrorBound (Q r : ℕ) (J t : ℝ) : ℝ := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * t ^ 2 * r
open Classical in
def levelGrid (Q p r : ℕ) (J t : ℝ) : Finset ℝ :=
  insert (t ^ 2 + 2 * t ^ 2 * r) ((Finset.range (Q ^ 13 + 2)).biUnion fun i : ℕ =>
    (LiftParameters.preliminary_hypotheses (t ^ 2) p (quadraticErrorBound Q r J t + i * (J / (Q : ℝ) ^ 13))).biUnion fun z =>
      (Finset.range (r + 1)).image fun c : ℕ => z + 2 * t ^ 2 * c)
variable {A : LocalExpansionData} {n : ℕ}
structure Over (S₀ : FrobeniusData A.d₀ n) (S : IntervalDimensionModel A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * logRootDiscriminant A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.logP2 = S₀.logP2 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.depth5 = S₀.depth5 ∧ S.Db = S₀.Db ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
def liftContext (S : IntervalDimensionModel A n) (U r : ℕ) (J t : ℝ) : LiftParameters A n :=
  ⟨S, J, U, Real.exp (-10 * t), t ^ 2, interpolationHeightBound2 A.F n (U ^ 13), J ^ (11 / 2 : ℝ), 2 * 2 ^ r⟩
def frameValueContext (S : IntervalDimensionModel A n) (Q U j₀ : ℕ) (J t : ℝ) (G : BoundedInterpolationData A.F n (U ^ 13) (interpolationHeightBound2 A.F n (U ^ 13))) : ValueContext A n where
  S := S
  r := G.r
  s := G.s
  x := t ^ 2
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  hXAux := t ^ 2
  kernelMap := quadraticErrorBound Q G.r J t
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (liftContext S U G.r J t).ρ
  ρ₁ := (liftContext S U G.r J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure FrameReduction (S₀ : FrobeniusData A.d₀ n) (S : IntervalDimensionModel A n) (b C Q U p j₀ r : ℕ) (J t : ℝ) : Prop where
  par : ParameterRegime A.F n Q U p j₀ J t
  num : ParameterSet S₀ b J t
  hundred_le_lam : ContainsSpecialLinear2 n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = levelGrid Q p r J t
  count : 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U

def sizeGridBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q U p j₀ r : ℕ) (J t : ℝ), ParameterRegime F n Q U p j₀ J t →
  30 * (r + 1) ^ n * (p + 1) ^ n ≤ U → (∀ z ∈ levelGrid Q p r J t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (levelGrid Q p r J t).card ≤ t ^ 3
def IntervalModelExistenceOverFrobenius : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S₀ : FrobeniusData A.d₀ n) (ξ : ∀ P : Nat.Primes, WittFrameCombination (p := P) (A.A₀.res P) n),
  BoxEstimates A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, AuxiliaryEstimates (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : IntervalDimensionModel A n, Over S₀ S
def FrameReductionEstimates : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S₀ : FrobeniusData A.d₀ n) (S : IntervalDimensionModel A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  FrameReduction S₀ S b C Q U p j₀ r J t → t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    r + 1 ≤ U ∧ S.sizeLogCost ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.levelBounds3 ∧ S.levelBounds3 ≤ 24 * J ^ 5 ∧ S.translateWitt ≤ 1 / t ∧ J ^ 8 ≤ S.card ∧
    J ^ (1 / 5 : ℝ) ≤ S.depth5 ∧ (S.depth5 : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def LiftContextAdmissible : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S₀ : FrobeniusData A.d₀ n) (S : IntervalDimensionModel A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  FrameReduction S₀ S b C Q U p j₀ r J t → (liftContext S U r J t).Admissible6
def GridPointsBase : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S₀ : FrobeniusData A.d₀ n) (S : IntervalDimensionModel A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  FrameReduction S₀ S b C Q U p j₀ r J t → ∀ z ∈ levelGrid Q p r J t, (liftContext S U r J t).Base z
def FrameValueContextBounds : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S₀ : FrobeniusData A.d₀ n) (S : IntervalDimensionModel A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : BoundedInterpolationData A.F n (U ^ 13) (interpolationHeightBound2 A.F n (U ^ 13))), FrameReduction S₀ S b C Q U p j₀ G.r J t → (frameValueContext S Q U j₀ J t G).Admissible6
def FrameContextLaws : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S₀ : FrobeniusData A.d₀ n) (S : IntervalDimensionModel A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : BoundedInterpolationData A.F n (U ^ 13) (interpolationHeightBound2 A.F n (U ^ 13))), FrameReduction S₀ S b C Q U p j₀ G.r J t →
  (frameValueContext S Q U j₀ J t G).RowRepresentationExistence ∧ (frameValueContext S Q U j₀ J t G).BoundedRepresentation2

end ArithmeticCore.NumberFields.SlopeEstimates
