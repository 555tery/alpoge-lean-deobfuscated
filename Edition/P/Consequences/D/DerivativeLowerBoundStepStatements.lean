/- Reading edition
Defines integer polynomial encodings of directional derivatives of torsion ℘ products, a
coefficient length, a matrix action on variables, and the chain of step propositions
assembling an auxiliary derivative lower bound.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof

open StatementData Real Module Matrix MvPolynomial
open scoped Classical

variable {p : ℕ}

abbrev TorsionValueIndex (p : ℕ) : Type := Option (Bool × (Fin 2 → ZMod 2) × (Fin 2 → ZMod p))

noncomputable def torsionValueEval (Λ : PeriodPair) : TorsionValueIndex p → ℂ
  | none => Λ.g₂ / 2
  | some (false, h, a) => Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a)
  | some (true, h, a) => Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a)

def weierstrassVarMap (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : Fin 3 → TorsionValueIndex p :=
  ![some (false, h, a), some (true, h, a), none]

noncomputable def derivativePolynomial (Q : ℕ → MvPolynomial (Fin 3) ℤ) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (a k : ℕ) [NeZero p] : MvPolynomial (TorsionValueIndex p) ℤ :=
  ∑ m : Matrix (Fin 2) (Fin 2) (ZMod p),
    (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none)) *
      ∑ r ∈ Finset.range (k + 1), C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) *
        rename (weierstrassVarMap ![1, 0] (m 0)) (Q r) * rename (weierstrassVarMap ![0, 1] (m 1)) (Q (k - r))

def varMatrixAction (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : TorsionValueIndex p → TorsionValueIndex p
  | none => none
  | some (e, h, a) => some (e, h, a ᵥ* g)

def coeffNatAbsSum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

def ShiftedTorsionNotInLattice : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a : Fin 2 → ZMod p), 3 ≤ p →
    halfPeriodAddTorsionLift Λ ![1, 0] a ∉ Λ.lattice ∧ halfPeriodAddTorsionLift Λ ![0, 1] a ∉ Λ.lattice

def DirectionalDerivLeibnizFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a : ℂ) (k : ℕ),
    3 ≤ p → torsionDirectionalDeriv Λ c ![1, a] k = ∑ m, c m * ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℂ) * a ^ (k - r) * iteratedDeriv r Λ.weierstrassP (halfPeriodAddTorsionLift Λ ![1, 0] (m 0)) *
        iteratedDeriv (k - r) Λ.weierstrassP (halfPeriodAddTorsionLift Λ ![0, 1] (m 1))

def DirectionalDerivFormulaStep : Prop := ShiftedTorsionNotInLattice → DirectionalDerivLeibnizFormula

def DerivativeAsPolynomialValue : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → (∀ r, ∀ z ∉ Λ.lattice, iteratedDeriv r Λ.weierstrassP z =
      aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] (Q r)) →
    torsionDirectionalDeriv Λ (∑ i, (b i : ℂ) • fun m => torsionSecondDerivativeSum Λ (S i m)) ![1, (a : ℕ)] k =
      aeval (torsionValueEval Λ) (derivativePolynomial Q S b a k)

def PolynomialValueStep : Prop := ShiftedTorsionNotInLattice → DirectionalDerivLeibnizFormula → DerivativeAsPolynomialValue

def CoeffNatAbsSumProperties : Prop :=
  ∀ (σ τ : Type) (f : σ → τ),
    (∀ (ι : Type) (s : Finset ι) (P : ι → MvPolynomial σ ℤ), coeffNatAbsSum (∑ i ∈ s, P i) ≤ ∑ i ∈ s, coeffNatAbsSum (P i)) ∧
    (∀ P Q : MvPolynomial σ ℤ, coeffNatAbsSum (P * Q) ≤ coeffNatAbsSum P * coeffNatAbsSum Q) ∧
    (∀ P : MvPolynomial σ ℤ, coeffNatAbsSum (rename f P) ≤ coeffNatAbsSum P) ∧
    (∀ c : ℤ, coeffNatAbsSum (C c : MvPolynomial σ ℤ) = c.natAbs) ∧ ∀ i : σ, coeffNatAbsSum (X i : MvPolynomial σ ℤ) = 1

def DerivPolynomialDegreeLengthBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    (∀ r, (Q r).totalDegree ≤ r + 1 ∧ coeffNatAbsSum (Q r) ≤ 7 ^ r * r.factorial) → N ≤ p ^ 4 →
    (∀ i, |b i| ≤ 2 ^ T) → a ≤ T → k < T →
      (derivativePolynomial Q S b a k).totalDegree ≤ T + 3 ∧
        coeffNatAbsSum (derivativePolynomial Q S b a k) ≤ 7 * p ^ 10 * (14 * T ^ 2) ^ T

def DerivPolynomialBoundStep : Prop := CoeffNatAbsSumProperties → DerivPolynomialDegreeLengthBound

def DerivPolynomialMatrixInvariant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)), IsUnit g → (∀ i m, S i (m * g) = (S i m).image (· ᵥ* g)) →
      rename (varMatrixAction g) (derivativePolynomial Q S b a k) = derivativePolynomial Q S b a k

def GaloisFixedImpliesMem : Prop :=
  ∀ (L : IntermediateField ℚ AlgebraicNumbers2) (x : AlgebraicNumbers2), (∀ σ ∈ L.fixingSubgroup, σ x = x) → x ∈ L

def DerivValueInField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicNumbers2) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    IsCompatibleTorsionData L j Λ A → (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
      ∃ γ : L, ((γ : AlgebraicNumbers2) : ℂ) = aeval (torsionValueEval Λ) (derivativePolynomial Q S b a k)

def DerivValueInFieldStep : Prop := GaloisFixedImpliesMem → DerivPolynomialMatrixInvariant → DerivValueInField

def LogHeightBudgetInequality : Prop :=
  ∀ (d p T : ℕ) (h : ℝ), 1 ≤ p → 1 ≤ T → T ≤ p ^ 2 → 0 ≤ h →
    d * Real.log (7 * p ^ 10 * (14 * T ^ 2) ^ T) + torsionHeightBound d h p / 10 * (T + 3) ≤ torsionHeightBound d h p ^ 2 * T / 10

def LowerBoundAssemblyStep : Prop :=
  WeierstrassDerivativePolynomials → PeriodAndPolynomialValueBounds → DerivativeAsPolynomialValue →
      DerivPolynomialDegreeLengthBound → DerivValueInField →
    LogHeightBudgetInequality → AuxiliaryDerivativeLowerBound

end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
