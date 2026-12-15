/- Reading edition
Defines an enlarged polynomial system encoding prime power factors, its auxiliary
polynomial conditions, and reductions from prime selection to truncated counting and
approximation bounds.
-/

module
public import P.Roth.P.ParametrizedAdmissibilityBounds
public import P.Roth.B.BinaryFormGrowthBoundFramework

@[expose] public section

namespace ArithmeticCore.Roth2

def factorGroupingRadius (n d t : ℕ) : ℕ := 2 * n * (d + 1) * (t + 1)

def truncatedAuxDegreeBound (n d t : ℕ) : ℕ :=
  (factorGroupingRadius n d t ^ 2 + 1) * (rothIndexBound n d t + (d + 2 * auxiliaryDegreeParameter d t + 2) ^ 8 + 1) + 2 * factorGroupingRadius n d t ^ 2 + 7

def truncatedCountHeightBound (B : ℕ → ℕ) (n d t : ℕ) : ℕ := fullRangeConstant (logHeightThresholdConstant (B (truncatedAuxDegreeBound n d t)) (B (truncatedAuxDegreeBound n d t)) (truncatedAuxDegreeBound n d t)) d

def ridoutHeightBound (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  (d + 6) * (C (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t) + 8 * (d + 4) * (t + 1)) + 6 * (t + 1) * chernoffDimensionParameter (d + 2) t

def depthTwoHeightBound (C : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ := 2 * C 2 3 (40 * t + 39) + 8 * t + 10

end ArithmeticCore.Roth2

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

abbrev FactorSystemVar (R : ℕ) : Type := Fin 5 ⊕ (Fin R × Fin 2)

abbrev FactorRelationIdx (R : ℕ) : Type := Fin 2 ⊕ Fin R

abbrev FactorConstraintIdx (R : ℕ) : Type := Fin 2 ⊕ Fin R

def binaryVarEmbedding (R : ℕ) (i : Fin 2) : FactorSystemVar R := Sum.inl (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))

def factorRelations (F : MvPolynomial (Fin 2) ℤ) (R : ℕ) : FactorRelationIdx R → MvPolynomial (FactorSystemVar R) ℤ :=
  Sum.elim ![X (Sum.inl 2) - rename (binaryVarEmbedding R) F, X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)]
    fun e => X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))

def factorConstraintPolynomials (R : ℕ) : ℕ → FactorConstraintIdx R → MvPolynomial (FactorSystemVar R) ℤ
  | 0 => Sum.elim ![X (Sum.inl 3), 1] fun e => X (Sum.inr (e, 0))
  | _ + 1 => Sum.elim ![X (Sum.inl 0), X (Sum.inl 1)] fun _ => 1

def factorConstraintExponents (R μ K g t₀ : ℕ) : ℕ → FactorConstraintIdx R → ℕ
  | 0 => Sum.elim ![K, 0] fun e => ((e : ℕ) - μ) * (t₀ - 2)
  | _ + 1 => Sum.elim ![g, g] fun _ => 0

def leadingDivisorOfY (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ y.natAbs.primeFactors.filter
      (fun l => l ∣ m.natAbs ∧ y.natAbs.factorization l ≤ a₀.natAbs.factorization l),
    l ^ y.natAbs.factorization l

def leadingCofactorOfY (a₀ y m : ℤ) : ℕ := y.natAbs / leadingDivisorOfY a₀ y m

def coprimePartOfValue (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ leadingCofactorOfY a₀ y m), l ^ m.natAbs.factorization l

def groupedExponent2 (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r

def groupedExponent (r v : ℕ) : ℕ := v / groupedExponent2 r v

def primePowerGroup (r e : ℕ) (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ (coprimePartOfValue a₀ y m).primeFactors.filter (fun l => groupedExponent r (m.natAbs.factorization l) = e),
    l ^ groupedExponent2 r (m.natAbs.factorization l)

def factorSystemPoint (r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : FactorSystemVar (r ^ 2 + 1) → ℤ :=
  Sum.elim ![x, y, evalBinary F x y, leadingCofactorOfY (evalBinary F 1 0) y (evalBinary F x y), leadingDivisorOfY (evalBinary F 1 0) y (evalBinary F x y)]
    fun q => if q.2 = 0 then (primePowerGroup r q.1 (evalBinary F 1 0) y (evalBinary F x y) : ℤ)
      else evalBinary F x y / (primePowerGroup r q.1 (evalBinary F 1 0) y (evalBinary F x y) : ℤ) ^ (q.1 : ℕ)

def hasNonvanishingFactorAux (p : ℕ) [Fact p.Prime] (n k R K h t₀ : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : FactorSystemVar R → ℤ)
    (τ : FactorSystemVar R → ℝ) (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k
      (fun j => aeval (wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)) (factorRelations F R j)) τ (rothVanishingThresholds γ₀ γ₁)
      (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials R j f)) ^
        factorConstraintExponents R (n - 1) K (3 * h) t₀ j f) 2,
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorSystemVar R => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P ≠ 0

def uniformFactorAuxBound (n d k r K h e t₀ : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → evalBinary F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ k * (1 + Real.log (binaryCoeffNorm F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → evalBinary F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * evalBinary F x y * D →
  ∀ (lam s M : ℝ) (τ : FactorSystemVar (r ^ 2 + 1) → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ M → M ≤ d * (1 + s) →
    (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    hasNonvanishingFactorAux p n k (r ^ 2 + 1) K h t₀ F (factorSystemPoint r F x y) τ
      (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) (lam * (4 * h * (1 + s)))

def factorParameterConditions (n d k r K h e t₀ : ℕ) (κ β : ℝ) : Prop :=
  1 ≤ h ∧ 3 ≤ t₀ ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧
    2 * r ^ 2 + 7 ≤ k ∧ (r ^ 2 + 1) * (K + e) ≤ k ∧ d * (t₀ - 1) ≤ K + e ∧ 2 ≤ r ∧ 0 < β ∧
    2 * n * (d + 1) ≤ β * r ∧ 0 ≤ κ ∧ (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2)

def factorAuxExistenceFor (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ, factorParameterConditions n d (truncatedAuxDegreeBound n d t) (factorGroupingRadius n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      uniformFactorAuxBound n d (truncatedAuxDegreeBound n d t) (factorGroupingRadius n d t) K h e t₀

def binomialFactorAuxExistence : Prop := factorAuxExistenceFor ExtendedAdmissibleKappa

def balancedTruncatedCountBound (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → evalBinary F x y ≠ 0 →
    C * (1 + Real.log (binaryCoeffNorm F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ - 2 * β) * Real.log (min x y : ℝ) < truncatedLogCounting (n - 1) (evalBinary F x y)

def primeSelectionToTruncatedCount : Prop :=
  ∀ (n d k r K h e t₀ J₀ Q : ℕ) (κ β : ℝ), 3 ≤ d → factorParameterConditions n d k r K h e t₀ (κ + β) β →
    uniformFactorAuxBound n d k r K h e t₀ →
    PrimeSelectionBound (FactorSystemVar (r ^ 2 + 1)) (FactorRelationIdx (r ^ 2 + 1)) (FactorConstraintIdx (r ^ 2 + 1)) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → evalBinary F 1 0 ≠ 0 → balancedTruncatedCountBound n d κ β (logHeightThresholdConstant J₀ Q k) F

def balancedToGeneralTruncatedCount : Prop :=
  ∀ (n d C : ℕ) (κ β : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → evalBinary F 1 0 ≠ 0 → balancedTruncatedCountBound n d κ β C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → TruncatedRadicalBound n d κ β (fullRangeConstant C d) F

def truncatedCountBoundReduction : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), TruncatedRadicalBoundFor adm C → SUnitSplitBoundFor adm C

def truncatedBoundConsequence : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), SUnitSplitBoundFor adm C → SUnitValueBoundFor adm C

def truncatedBoundToRidout : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, SUnitSplitBoundFor SimpleOrSqrtKappa C → RidoutBoundWithConstant (ridoutHeightBound C)

def truncatedCountDepthTwoReduction : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, TruncatedRadicalBoundFor SimpleOrSqrtKappa C → AbcExponentBoundSeq (depthTwoHeightBound C)

def pairedTruncatedBoundConsequences : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, TruncatedRadicalBoundFor SimpleOrSqrtKappa C → SUnitSplitBoundFor SimpleOrSqrtKappa C →
  KappaTwoRadicalBoundWith chernoffDimensionParameter (fun d t => C (chernoffDimensionParameter d t) d (chernoffStepParameter t)) ∧ KappaTwoSplitBoundWith chernoffDimensionParameter (fun d t => C (chernoffDimensionParameter d t) d (chernoffStepParameter t))

def admissibilityImpliesBinomial : Prop := ∀ (n d : ℕ) (κ : ℝ), SimpleOrSqrtKappa n d κ → ExtendedAdmissibleKappa n d κ

end ArithmeticCore.Roth2
