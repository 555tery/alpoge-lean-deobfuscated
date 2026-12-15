/- Reading edition
Defines truncated integer powers, rescaled Witt families and jets, and the hypotheses and
reduction statements for transition matrices and coefficient filtration bounds.
-/

import P.Arithmetic.W.WittSubstitutionInterfaceStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def truncatedOneAddZPow {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def rescaledWittFamily (x : CoordinateFamily p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    CoordinateFamily p ι (CoordPolynomial S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    truncatedOneAddZPow p ((δ : WittVector p _) * WittVector.map C u₁ *
      wittVariables p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + wittVariables p (fun _ : Option ι => m + 1) S (some l))

def rescaledWittJet {K : Type} [Field K] [Algebra K S] (Q : JetCoeffIndex K (m + 1) ι) (x : CoordinateFamily p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : CoordPolynomial S fun _ : Option ι => m + 1 :=
  ev K _ (rescaledWittFamily p m x u₁ e δ n) Q

def RescalingHypotheses {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : JetCoeffIndex K (m + 1) ι) (e : ι → ℤ) (x u' t : CoordinateFamily p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ weightAtMost p _ K 1 k ∧
    HasWeightedRescaling p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ isBoundedUnit p m K w c u ∧
    (∀ l, isBoundedUnit p m K w c (x l)) ∧ ∀ i, WittWeightBound p K (m + 1) w c (y i)
end Defs

def RescalingTransitionMatrixBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : JetCoeffIndex K (m + 1) ι) (e : ι → ℤ) (x u' t : CoordinateFamily p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  RescalingHypotheses p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (WittMultiIndex fun _ : Option ι => m + 1) → (WittMultiIndex fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (segmentPoint p m x v Q).coeff I =
      ∑ J ∈ (rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support, (rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ evalSpace p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      evalSpace p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ)

def RescaledActiveCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : JetCoeffIndex K (m + 1) ι) (e : ι → ℤ) (x u' t : CoordinateFamily p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  RescalingHypotheses p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → ActiveKeysBounded p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * evalSpace p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def RescaledCoeffSpanDecomposition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : JetCoeffIndex K (m + 1) ι) (e : ι → ℤ) (x u' t : CoordinateFamily p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  RescalingHypotheses p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * evalSpace p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) * (rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * evalSpace p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def RescalingTransitionReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → LinearSubstitutionCoeffFormula → RescalingTransitionMatrixBound
def RescaledActiveCoeffReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → RescaledActiveCoeffBound
def RescaledCoeffDecompositionReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → RescaledCoeffSpanDecomposition

end ArithmeticCore.FixedDegree2
