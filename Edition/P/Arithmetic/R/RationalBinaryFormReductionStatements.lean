/- Reading edition
Defines the binary form obtained by multiplying a homogenized integer polynomial by its
second variable and states the height and valuation comparisons needed over ℚ.
-/

module
public import P.Arithmetic.P.PowerFreeValuesAndRadicalBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial NumberField

def yHomogenization (g : ℤ[X]) : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C ((g.coeff i : ℤ) : 𝓞 ℚ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

def RationalFormHomogeneous : Prop := ∀ g : ℤ[X], (yHomogenization g).IsHomogeneous (g.natDegree + 1)

def RationalFormSquarefree : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (yHomogenization g))

def RationalFormCoeffHeightBound : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ c, ArithmeticCore.HeightElimination.logHouse ((yHomogenization g).coeff c) ≤ B

def RationalFormEvalIdentity : Prop :=
  ∀ (g : ℤ[X]) (a b : ℤ),
    ArithmeticCore.Gadget.evalBinaryForm (yHomogenization g) (a : 𝓞 ℚ) (b : 𝓞 ℚ) = ((b * ArithmeticResults.homogenizedEval2 g a b : ℤ) : 𝓞 ℚ)

def ValuationLossLeLogRadical : Prop :=
  ∀ (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 ℚ)) (a b c : ℤ), IsCoprime a b → c ≠ 0 →
    ArithmeticCore.Gadget.evalBinaryForm G (a : 𝓞 ℚ) (b : 𝓞 ℚ) = (c : 𝓞 ℚ) →
      ArithmeticCore.Gadget.normalizedValuationLoss q G (a : 𝓞 ℚ) (b : 𝓞 ℚ) ≤ Real.log (StatementData.abcRadical c.natAbs)

def CoprimeFractionHeight : Prop :=
  ∀ a b : ℤ, IsCoprime a b → b ≠ 0 →
    StatementData.ht (((a : 𝓞 ℚ) : ℚ) / ((b : 𝓞 ℚ) : ℚ)) = Real.log (max |(a : ℝ)| |(b : ℝ)|)

def RationalFieldBasicFacts : Prop := ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant ℚ = 1 ∧ ∀ b : ℤ, b ≠ 0 → (b : 𝓞 ℚ) ≠ 0

end ArithmeticCore.PolynomialValues2
