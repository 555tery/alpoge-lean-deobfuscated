/- Reading edition
Defines a normalized sum over finite places and an augmented homogenization, then states
polynomial height bounds and comparisons with binary form evaluations and valuation
losses.
-/

module
public import P.Arithmetic.P.PowerFreeValuesAndRadicalBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial NumberField IsDedekindDomain

section Field
variable {F : Type} [Field F] [NumberField F]

def polynomialLogRadical (g : (𝓞 F)[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

def augmentedHomogenization2 (g : (𝓞 F)[X]) : MvPolynomial (Fin 2) (𝓞 F) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

end Field

def NumberFieldPolynomialHeightBound (d n : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ g : (𝓞 F)[X], g.natDegree = n → (g.map (algebraMap (𝓞 F) F)).Separable → ∀ B : ℝ,
      (∀ i, ArithmeticCore.HeightElimination.logHouse (g.coeff i) ≤ B) → ∀ x : F, aeval x g ≠ 0 →
        ((n : ℝ) - 1 - δ) * StatementData.ht x ≤ polynomialLogRadical g x + ((n : ℝ) - 1 - δ) * A * (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + B)

def NumberFieldFormHomogeneous : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), (augmentedHomogenization2 g).IsHomogeneous (g.natDegree + 1)

def NumberFieldFormSquarefree : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), 1 ≤ g.natDegree → (g.map (algebraMap (𝓞 F) F)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) (augmentedHomogenization2 g))

def NumberFieldFormCoeffHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (B : ℝ), (∀ i, ArithmeticCore.HeightElimination.logHouse (g.coeff i) ≤ B) →
    ∀ c, ArithmeticCore.HeightElimination.logHouse ((augmentedHomogenization2 g).coeff c) ≤ B

def NumberFieldFormEvalIdentity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 →
    ((ArithmeticCore.Gadget.evalBinaryForm (augmentedHomogenization2 g) a b : 𝓞 F) : F) = (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g

def ValuationLossLePolynomialLogRadical : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 → aeval ((a : F) / b) g ≠ 0 →
    ArithmeticCore.Gadget.normalizedValuationLoss (g.natDegree + 1) (augmentedHomogenization2 g) a b ≤ polynomialLogRadical g ((a : F) / b)

def NumberFieldBasicFacts : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ (g : (𝓞 F)[X]) (x : F), 0 ≤ polynomialLogRadical g x) ∧ 0 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
      ∀ x : F, ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b

def LogToMultiplicativeRadicalBound : Prop :=
  ∀ (n : ℕ) (δ A : ℝ), 2 ≤ n → δ ≤ 1 → 0 ≤ A → LogRadicalHeightBound2 n δ A →
    ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
      (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * ArithmeticResults.homogenizedEval2 g a b ≠ 0 →
        Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
          (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 g a b).natAbs : ℝ)

end ArithmeticCore.PolynomialValues2
