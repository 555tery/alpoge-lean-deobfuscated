/- Reading edition
Formulates criteria for constructing stage chains, relaxing Jacobian thickening bounds,
identifying identity segments with shifts, and transferring Witt coefficients through
block matrices.
-/

import P.Arithmetic.S.StageChainSmallTangentRelations

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

def StageCriterionFromGeneratorSets : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → HasStageChain 𝒪 𝓡 𝓕 len

def WeightBoundRelaxation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ) (Q : JetCoeffIndex K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → JacobianMultipleInThickening p m ρ θ k Q → JacobianMultipleInThickening p m ρ θ' k' Q

def IdentitySegmentEqualsShift : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : CoordinateFamily p ι S) (Q : JetCoeffIndex K (m + 1) ι), segmentPoint p m x 1 Q = shift p m x Q

def SegmentBlockMatrixTransfer : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : JetCoeffIndex K (m + 1) ι) (x : CoordinateFamily p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, WittWeightBound p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : WittMultiIndex fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, slotDegree p I i < d →
    (segmentPoint p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : WittMultiIndex fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, slotDegree p I i < d →
    (segmentPoint p m x (ν * a) Q).coeff I ∈ 𝔅 * evalSpace p K (m + 1) w (c * θ : ℕ)

end ArithmeticCore.FixedDegree2
