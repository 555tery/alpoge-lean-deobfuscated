/- Reading edition
Defines the linear rescaling matrix and correction family, then formulates coefficient
identities and filtration estimates sufficient for the rescaling transition matrix bound.
-/

import P.Arithmetic.W.WittJetRescalingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def rescalingLinearMatrix [DecidableEq ι] (x : CoordinateFamily p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l = l' then x l else 0

def rescalingCorrectionFamily (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : CoordinateFamily p (Option ι) (CoordPolynomial S fun _ : Option ι => m + 1) :=
  let Y := wittVariables p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * truncatedOneAddZPow p h (-e l) n - 1
end Defs

def RescalingCorrectionCoeffFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : JetCoeffIndex K (m + 1) ι) (e : ι → ℤ) (x : CoordinateFamily p ι S) (u₁ : WittVector p S)
  (I : WittMultiIndex fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (segmentPoint p m x (rescalingLinearMatrix p x u₁ e δ) Q).coeff I = ∑ J ∈ (rescaledWittJet p m Q x u₁ e δ n).support,
      (rescaledWittJet p m Q x u₁ e δ n).coeff J * (ev K _ (rescalingCorrectionFamily p m u₁ e δ n) (monomial J 1)).coeff I

def ClearedWittInverseCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    evalSpace p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def RescalingCorrectionCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : WittMultiIndex fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (rescalingCorrectionFamily p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ evalSpace p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def RescalingCorrectionFormulaReduction : Prop := WittFiltrationCriterion → RescalingCorrectionCoeffFormula
def ClearedWittInverseCoeffReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → ClearedWittInverseCoeffBound
def RescalingCorrectionBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → ClearedWittInverseCoeffBound → RescalingCorrectionCoeffBound
def RescalingTransitionAssembly : Prop :=
  PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → RescalingCorrectionCoeffFormula → RescalingCorrectionCoeffBound → RescalingTransitionMatrixBound

end ArithmeticCore.FixedDegree2
