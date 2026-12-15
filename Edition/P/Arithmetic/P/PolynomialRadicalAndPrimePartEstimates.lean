/- Reading edition
Formulates radical and evaluation bounds for integer polynomials and reductions to
consecutive products and finite prime parts, including computability of the resulting
constants.
-/

module
public import P.Arithmetic.I.IndexedArithmeticInequalityFamilies
public import P.Arithmetic.P.PolynomialRadicalBoundConstants
public import P.Arithmetic.C.ConsecutivePowerfulPartProductBounds
public import P.Arithmetic.P.PolynomialValuePrimePartBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults Polynomial ArithmeticCore.ExplicitTowerInstances

def polynomialRadicalBound (R : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (R f.natDegree H j : ℝ) * (abcRadical (f.eval m).natAbs : ℝ)

def PolynomialRadicalFromFormHeight : Prop := ∀ T : ℕ → ℕ → ℕ, squarefreeFormHeightFamily T →
    polynomialRadicalBound (polyRadicalConstant T)

def RisingFactorialCoefficientBound : Prop :=
  ∀ (k i : ℕ), |(∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1) : ℤ[X])).coeff i| ≤
    ((Nat.factorial (k + 1) : ℕ) : ℤ)

def IntervalRadicalFromPolynomial : Prop :=
  RisingFactorialCoefficientBound → ∀ R : ℕ → ℕ → ℕ → ℕ, polynomialRadicalBound R →
    ConsecutiveProductRadicalBound2 (fun k j => R k (Nat.factorial (k + 1)) j + 1)

def intervalProductBound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (squarefullPart m : ℝ)) ≤ (C k j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1))

def IntervalProductFromRadicalBound : Prop :=
  PowerfulPartRadicalSquareBound → NaturalRadicalProductBound → ∀ c : ℕ → ℕ → ℕ, ConsecutiveProductRadicalBound2 c →
    intervalProductBound (intervalProductConstant c)

def polynomialEvalAbsBound : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ m : ℤ, m ≠ 0 →
    |((f.eval m : ℤ) : ℝ)| ≤ ((f.natDegree + 1) * H : ℕ) * |(m : ℝ)| ^ f.natDegree

def polynomialSPartBound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℕ) (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      (primePartOn S (f.eval m).natAbs : ℝ) ≤
        ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) * (C f.natDegree H j : ℝ) *
          |(m : ℝ)| ^ (1 + 1 / ((j : ℝ) + 1))

def polynomialSPartFromRadical : Prop :=
  RadicalMulSPartBound → polynomialEvalAbsBound → ∀ R : ℕ → ℕ → ℕ → ℕ, polynomialRadicalBound R →
    polynomialSPartBound (polySPartConstant R)

def PolynomialBoundConstantsComputable : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T →
    Computable (fun x : ℕ × ℕ × ℕ => polyRadicalConstant T x.1 x.2.1 x.2.2) ∧
      Computable₂ (intervalRadicalConstant T) ∧ Computable₂ (intervalProductConstantFromHeight T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => polySPartConstantFromHeight T x.1 x.2.1 x.2.2)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
