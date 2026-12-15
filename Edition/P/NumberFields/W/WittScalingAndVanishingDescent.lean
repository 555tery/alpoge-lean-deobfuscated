/- Reading edition
Proves weighted scaling under Teichmüller multiplication and evaluation identities for
homogenization and substitution, then assembles the hypotheses needed for Witt null space
descent.
-/

import P.NumberFields.W.WeightedHomogenizationSetup
import P.Arithmetic.W.WittHomogenizationConstraintReduction

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist ackermannBound2 extendedWeight extendedWeightNat HeightNormalization scaledSubstitution scaledWeightExact HomogenizationLaws SubstitutionLaws2)

def ExactWeightScalingLaw : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n)), F ∈ scaledWeightExact p (PrimeCoordinates.PrimeFieldClosure p) n k τ N →
  ∀ (x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p) (c : PrimeCoordinates.PrimeFieldClosure p),
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => WittVector.teichmuller p (c ^ extendedWeightNat n k τ l) * x l) F =
        c ^ N * ev (PrimeCoordinates.PrimeFieldClosure p) _ x F

def HomogenizedEvaluationAtOne : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime] (E : ℕ)
  (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n)) (x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p),
      (x pairGradingTwist).coeff 0 = 1 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ x (HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ E F) = ev (PrimeCoordinates.PrimeFieldClosure p) _ x F

def ScaledSubstitutionEvaluation : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)) (x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p) (v : ResidueClosureWittVectors p), 0 < n →
    (x pairGradingTwist).coeff 0 = 1 → v * x pairGradingTwist = 1 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ x (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P) =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => v ^ ackermannBound2 n k τ l * x (Sum.inl l)) P

def HomogenizedVanishingDescent : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
  scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ) E →
  ∀ (m : ResidueClosureWittVectors p) (z' : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p), m * z' pairGradingTwist = 1 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ z' (HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ E
        (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P)) = 0 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => m ^ ackermannBound2 n k τ l * z' (Sum.inl l)) P = 0

def HomogenizationSubstitutionImplication : Prop := HomogenizationLaws → SubstitutionLaws2 → ExactWeightScalingLaw → HomogenizedEvaluationAtOne → ScaledSubstitutionEvaluation → HomogenizedVanishingDescent

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 extendedWeight HeightNormalization scaledSubstitution scaledWeightExact HomogenizationLaws SubstitutionLaws2 InversePowCoeffBounds
  WittMulSupportWeights levelExponent
  degreeBudget2 truncatedInversePow unitShiftedVariables dehomogenize6 pivotFrobeniusPow)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def wittRelationFamily4 (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)
def selectedFrobeniusPower (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n :=
  fun j _ => wittFrobeniusSubstitution p _ _ (X (u j)) ^ g j
end

def RelationDegreeWeightBounds {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R)
    (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ E i) ∧ E i ≤
      (n + 1) * k ^ 3

def NullSpaceHomogenizationTransfer : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤
    k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    RelationDegreeWeightBounds n k τ ρ E →
  ∀ i < s, ∀ P ∈ ConstantTuple2.stageSubmodule p n k (wittRelationFamily4 p n ρ) τ γ (selectedFrobeniusPower p n u g) i,
    scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ)
        (levelExponent n k γ i) ∧
    HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (levelExponent n k γ i)
        (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P) ∈
      null p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u)) (extendedVariableWeights n k τ u) (levelWeight3 k γ)
        (selectedFrobeniusPower p n (unitSlotIndex s) g) (i + 1)

def RelationCoefficientSubstitutionLaws : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
      (wittRelationFamily4 p n ρ i)).coeff j =
    (truncatedInversePow (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n (E i) *
      eval₂ (WittVector.map C) (unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n)
          (weightedHomogenize2 (s := s) (ackermannBound2 n k τ) (E i) (ρ i))).coeff j ∧
  dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn ((wittRelationFamily4 p n (extendedRelationPolys (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n)
        (weightedHomogenize2 (s := s) (ackermannBound2 n k τ) (E i) (ρ i))).coeff j

def HomogenizedRelationExactWeights : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (wittRelationFamily4 p n (extendedRelationPolys (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ scaledWeightExact p (PrimeCoordinates.PrimeFieldClosure p) n k τ
      (E i * p ^ j)

def RelationProductTransfer : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → RelationDegreeWeightBounds n k τ ρ E →
  ∀ c ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittRelationFamily4 p n ρ), ∀ A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k,
    scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (c * A) ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p)
        (extendedWeight n k τ) (degreeBudget2 n k) ∧
    HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (degreeBudget2 n k)
        (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (c * A)) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u)) * weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1
          (2 * (degreeBudget2 n k : ℝ))

def RelationProductTransferReduction : Prop := HomogenizationLaws → SubstitutionLaws2 → InversePowCoeffBounds → WittMulSupportWeights → RelationCoefficientSubstitutionLaws → HomogenizedRelationExactWeights →
    RelationProductTransfer

def SelectedFrobeniusPowerTransfer : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
      (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k,
    scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (selectedFrobeniusPower p n u g j () * A) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ) (degreeBudget2 n k) ∧
    HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (degreeBudget2 n k)
        (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (selectedFrobeniusPower p n u g j () * A)) ∈
      (Submodule.span _ {selectedFrobeniusPower p n (unitSlotIndex (ι := ι) s) g j ()} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u))) * weightAtMost p _
            (PrimeCoordinates.PrimeFieldClosure p) 1 (2 * (degreeBudget2 n k : ℝ))

def BoundedSlotBezoutIdentity : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ)
      (j : Fin s),
  ((wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n),
    α ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧ β ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧ γ ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧
    1 = pivotFrobeniusPow p _ n hn ^ a * α + wittFrobeniusSubstitution p _ _ (X (hQBound8 j () 0)) ^ G * β +
      ((wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def LevelExponentAndDegreeBounds : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ),
    0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (ackermannBound2 n k τ l : ℝ) ≤ stageCount n k * τ l + 1 ∧ ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (stageCount n k : ℝ) * γ i + n * k ≤ levelExponent n k γ i ∧ n * k + levelExponent n k γ i ≤ degreeBudget2 n k ∧
      baseWeight3 n k * levelExponent n k γ i ≤ levelWeight3 k γ i) ∧
  4 * degreeBudget2 n k + 2 * k ≤ hSecondCoord k

def NullSpaceTransferReduction : Prop := HomogenizationLaws → SubstitutionLaws2 → RelationProductTransfer → SelectedFrobeniusPowerTransfer → BoundedSlotBezoutIdentity → LevelExponentAndDegreeBounds → NullSpaceHomogenizationTransfer

def WittNullSpaceDescentReduction : Prop := NullSpaceHomogenizationTransfer → HomogenizedVanishingDescent → WittNullSpaceDescent

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open ArithmeticCore.E.PositivelyHomogeneous (HomogenizationLaws SubstitutionLaws2 InversePowCoeffBounds WittMulSupportWeights)

theorem witt_null_space_descent_of_inputs (hH : HomogenizationLaws) (hΦ : SubstitutionLaws2) (hB : InversePowCoeffBounds) (hW : WittMulSupportWeights) (hAction : RelationCoefficientSubstitutionLaws)
    (hBalance : HomogenizedRelationExactWeights)
    (hRT : RelationProductTransferReduction) (hPLe : SelectedFrobeniusPowerTransfer) (hDegreeInput9 : BoundedSlotBezoutIdentity) (hN : LevelExponentAndDegreeBounds) (hC : NullSpaceTransferReduction)
    (hSc : ExactWeightScalingLaw)
    (hHomogEval2 : HomogenizedEvaluationAtOne) (hCoeffVanish2 : ScaledSubstitutionEvaluation) (hE : HomogenizationSubstitutionImplication) (hDescent9 : WittNullSpaceDescentReduction) : WittNullSpaceDescent :=
  hDescent9 (hC hH hΦ (hRT hH hΦ hB hW hAction hBalance) hPLe hDegreeInput9 hN) (hE hH hΦ hSc hHomogEval2 hCoeffVanish2)

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory

theorem coprime_nat_is_witt_unit : CoprimeNatIsWittUnit := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end ArithmeticCore.NumberFields.PositivelyHomogeneous

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 extendedWeightNat scaledCoordWeight scaledWeightExact)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem teichmuller_weight_mul_coeff (k : ℕ) (τ : ι → ℝ) (x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p)
    (c : PrimeCoordinates.PrimeFieldClosure p) (l : ExtendedIndex2 ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ extendedWeightNat n k τ l) * x l).coeff j =
        c ^ (extendedWeightNat n k τ l * p ^ j) * (x l).coeff j := by
  rw [WittAuxiliary.teichmuller_mul_coeff2, ← pow_mul]

private theorem ev_monomial_teichmuller_scale (k : ℕ) (τ : ι → ℝ) (x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p)
    (c : PrimeCoordinates.PrimeFieldClosure p)
    (a : WittMultiIndex (fun _ : ExtendedIndex2 ι Unit s => n)) (r : PrimeCoordinates.PrimeFieldClosure p) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ extendedWeightNat n k τ l) * x l) (monomial a r) =
      c ^ scaledCoordWeight p n k τ a * ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, teichmuller_weight_mul_coeff, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (extendedWeightNat n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ scaledCoordWeight p n k τ a := by
    simp only [ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem ev_scale_of_exact_weight : ExactWeightScalingLaw := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, scaledCoordWeight p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ev_monomial_teichmuller_scale, hsupp a ha]

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist special_sets_and_minimal_closure)

private theorem prod_add_single_of_coeff_zero_eq_one {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p) (hx : (x pairGradingTwist).coeff 0 = 1) (b : WittMultiIndex (fun _ : ExtendedIndex2 ι Unit s => n))
    (e : ℕ) :
    ((b + Finsupp.single (special_sets_and_minimal_closure n hn) e).prod fun (i : CoordIndex (fun _ : ExtendedIndex2 ι Unit s => n)) (k : ℕ) =>
        (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : CoordIndex (fun _ : ExtendedIndex2 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := special_sets_and_minimal_closure n hn) (b := e) (pow_zero ((x pairGradingTwist).coeff 0))
    (h := fun (i : CoordIndex (fun _ : ExtendedIndex2 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (special_sets_and_minimal_closure (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff
      (special_sets_and_minimal_closure (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem ev_homogenized_at_one : HomogenizedEvaluationAtOne := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (special_sets_and_minimal_closure n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact prod_add_single_of_coeff_zero_eq_one hn x hx a _

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist ackermannBound2 truncatedInversePow scaledSubstitution ev_ev_eq_ev_map ev_eq_of_truncate_eq2 exists_truncate_scaled_variable_eval)

theorem ev_scaled_substitution : ScaledSubstitutionEvaluation := by
  intro ι s n k τ p _ P x v _ hx hWitness
  rw [show scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)
          (fun l => wittVariables p (fun _ : ExtendedIndex2 ι Unit s => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inl l) *
        truncatedInversePow (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n (ackermannBound2 n k τ l)) P from rfl, ev_ev_eq_ev_map]
  refine ev_eq_of_truncate_eq2 (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := exists_truncate_scaled_variable_eval (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ ackermannBound2 n k τ l * WittVector.truncate n
      (x pairGradingTwist) ^ ackermannBound2 n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, hWitness, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ ackermannBound2 n k τ l := by
    calc b = (WittVector.truncate n v ^ ackermannBound2 n k τ l * WittVector.truncate n
          (x pairGradingTwist) ^ ackermannBound2 n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ ackermannBound2 n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist ackermannBound2 extendedWeight extendedWeightNat HeightNormalization LocalModels scaledSubstitution scaledWeightExact special_sets_and_minimal_closure)

namespace HomogenizationSubstitutionImplication

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem scaled_coord_weight_le_pow_mul_bound (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : WittMultiIndex (fun _ : ExtendedIndex2 ι Unit s => n))
    (h : indexWeight p (extendedWeight n k τ) a ≤ E) : ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : ExtendedIndex2 ι Unit s, extendedWeight n k τ t = (extendedWeightNat n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [extendedWeight, extendedWeightNat]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * indexWeight p (extendedWeight (m + 1) k τ) a := by
    simp only [ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight, indexWeight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, coordWeight]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p (m + 1) k τ a ≤ p ^ m * E)

theorem graded_mem_of_support_weight_le (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n))
    (hF : ∀ a ∈ F.support, ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ a ≤ N) :
    LocalModels p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ N F ∈ scaledWeightExact p (PrimeCoordinates.PrimeFieldClosure p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ _ = N
  have h1 : ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ (Finsupp.single (special_sets_and_minimal_closure (ι := ι) (φ := Unit) (s := s) n hn)
      (N - ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ a)) =
      N - ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ a := by
    show Finsupp.weight (fun v : CoordIndex (fun _ : ExtendedIndex2 ι Unit s => n) => extendedWeightNat n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ (a + _) =
      ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ a + ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ _ from map_add _ _ _, h1]
  omega

end HomogenizationSubstitutionImplication

open HomogenizationSubstitutionImplication in
theorem selectedEndpoint : HomogenizationSubstitutionImplication := by
  intro _ _ hScale hESpec hCoeffVanish2 ι s n k hn τ p _ E P hP m z' hMulEqOne hOtherZSpec
  set c : PrimeCoordinates.PrimeFieldClosure p := (z' pairGradingTwist).coeff 0 with hcEq
  have hCoeffZeroMulC : m.coeff 0 * c = 1 := by
    rw [hcEq, ← WittVector.mul_coeff_zero, hMulEqOne, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hCoeffZeroMulC
    exact zero_ne_one hCoeffZeroMulC
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p := fun l =>
      WittVector.teichmuller p (c⁻¹ ^ extendedWeightNat n k τ l) * z' l with hx
  have hxt : (x pairGradingTwist).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show extendedWeightNat n k τ (pairGradingTwist : ExtendedIndex2 ι Unit s) = 1 from rfl, pow_one, ← hcEq, inv_mul_cancel₀ hc]
  have hW := graded_mem_of_support_weight_le (k := k) hn τ (p ^ (n - 1) * E)
    (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P)
    fun a ha => scaled_coord_weight_le_pow_mul_bound hn τ E a (((Finsupp.mem_supported (PrimeCoordinates.PrimeFieldClosure p) _).mp hP) ha)
  have h1 := hScale ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (PrimeCoordinates.PrimeFieldClosure p) _ z' (LocalModels p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * E)
      (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P)) = 0 := hOtherZSpec
  rw [h0, mul_zero] at h1
  have h2 : ev (PrimeCoordinates.PrimeFieldClosure p) _ x (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P) = 0 := by
    rw [← hESpec ι s n k hn τ p E _ x hxt]
    exact h1
  have hWitness : (WittVector.teichmuller p c * m) * x pairGradingTwist = 1 := by
    simp only [hx]
    rw [show extendedWeightNat n k τ (pairGradingTwist : ExtendedIndex2 ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' pairGradingTwist) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' pairGradingTwist) by
          ring, hcc, hMulEqOne, one_mul]
  rw [hCoeffVanish2 ι s n k τ p P x _ hn hxt hWitness] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (PrimeCoordinates.PrimeFieldClosure p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show extendedWeightNat n k τ (Sum.inl l : ExtendedIndex2 ι Unit s) = ackermannBound2 n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ ackermannBound2 n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ ackermannBound2 n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ ackermannBound2 n k τ l *
        (m ^ ackermannBound2 n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end
