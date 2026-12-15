/- Reading edition
Defines the input propositions for counting integral points on plane curves, including an
integer Siegel lemma, coefficient descent, genus existence, genus zero and one
subpolynomial counts, shift invariance and the final assembly implications.
-/

module
public import P.Arithmetic.B.BivariatePolynomialCurveData

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial Matrix

def CommonZeroCubicBound : Prop := ∀ (r : ℕ) (G H : ℚ[X][X]), Irreducible G → ¬ G ∣ H → totalDegreeLe G r →
  totalDegreeLe H r → {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (2 * r ^ 3 : ℕ)

def IntegerSiegelLemma : Prop := ∀ (m N : ℕ) (M : Matrix (Fin m) (Fin N) ℤ) (A : ℝ), 1 ≤ A → (∀ i k, |(M i k : ℝ)| ≤ A) →
  (∃ v : Fin N → ℚ, v ≠ 0 ∧ (M.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0) →
    ∃ w : Fin N → ℤ, w ≠ 0 ∧ M *ᵥ w = 0 ∧ ∀ k, |(w k : ℝ)| ≤ (N.factorial : ℝ) * A ^ N

def coeffDescentConstant (r : ℕ) : ℕ := 16 * r ^ 3 + ((r + 1) ^ 2).factorial + 2 * r * (r + 1) ^ 2

def CoefficientDescentOfManyBoxZeros : Prop := ∀ (r : ℕ) (G : ℚ[X][X]) (X : ℝ), Irreducible G → totalDegreeLe G r → 1 ≤ X →
  (coeffDescentConstant r : ℝ) < (boxZeros G X).ncard → ∃ c : ℚ, c ≠ 0 ∧
    integerCoeffsBounded (C (C c) * G) (coeffDescentConstant r * (X + 1) ^ coeffDescentConstant r)

def FunctionFieldModelExists : Prop := ∀ G : ℚ[X][X], Irreducible G → 0 < G.natDegree →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K), ArithmeticResults.Curves2.importedIsModel G t y

def ConstantFieldIsRational : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  absolutelyIrreducible G → ArithmeticResults.Curves2.importedIsModel G t y → ∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x

def CurveModelFromRationalConstants : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  ArithmeticResults.Curves2.importedIsModel G t y → (∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x) →
    ArithmeticResults.Curves2.IsCurveFunctionField ℚ K

def AbsIrreducibleImpliesIrreducible : Prop := ∀ G : ℚ[X][X], absolutelyIrreducible G → Irreducible G

def HigherGenusUniformIntegralBound : Prop := ∀ r : ℕ, ∃ B : ℕ, ∀ G : ℚ[X][X], Irreducible G → totalDegreeLe G r →
  (∃ g, 2 ≤ g ∧ HasFunctionFieldGenus G g) → {p : ℤ × ℤ | G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}.encard ≤ B

def GenusZeroSubpolyCount : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), totalDegreeLe G r →
    integerCoeffsBounded G (Real.exp (A * J)) → ArithmeticResults.Curves2.importedIsModel G t y →
        ArithmeticResults.Curves2.IsCurveFunctionField ℚ K →
      ArithmeticResults.Curves2.genus2 ℚ K = 0 → topFormNonvanishing G r → ((boxZeros G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def GenusOneSubpolyCount : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), totalDegreeLe G r →
    integerCoeffsBounded G (Real.exp (A * J)) → ArithmeticResults.Curves2.importedIsModel G t y →
        ArithmeticResults.Curves2.IsCurveFunctionField ℚ K →
      ArithmeticResults.Curves2.genus2 ℚ K = 1 → ((boxZeros G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def ShiftEvalFormula : Prop := ∀ (G : ℚ[X][X]) (a b x y : ℚ), (shift G a b).evalEval x y = G.evalEval (x + a) (y + b)

def ShiftPreservesDegreeBound : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (r : ℕ), totalDegreeLe G r → totalDegreeLe (shift G a b) r

def ShiftPreservesAbsIrreducible : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ), absolutelyIrreducible G → absolutelyIrreducible (shift G a b)

def ShiftPreservesGenus : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (g : ℕ), HasFunctionFieldGenus G g → HasFunctionFieldGenus (shift G a b) g

def BinaryProjectiveTriple : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (X : ℝ), absolutelyIrreducible G →
  totalDegreeLe G r → topFormNonvanishing G r → 1 ≤ X → ((boxZeros G X).ncard : ℝ) ≤ C * X ^ ε

def ShiftedBoxEpsilonBound : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  absolutelyIrreducible G → totalDegreeLe G r → (∃ g, 1 ≤ g ∧ HasFunctionFieldGenus G g) → 1 ≤ N →
    ((shiftedBoxZeros G a b N).ncard : ℝ) ≤ C * N ^ ε

def GenusExistenceReduction : Prop :=
  AbsIrreducibleImpliesIrreducible → FunctionFieldModelExists → ConstantFieldIsRational → CurveModelFromRationalConstants →
    ∀ G : ℚ[X][X], absolutelyIrreducible G → 0 < G.natDegree → ∃ g, HasFunctionFieldGenus G g

def CoefficientDescentReduction2 : Prop := CommonZeroCubicBound → IntegerSiegelLemma → CoefficientDescentOfManyBoxZeros

def HigherGenusBoundReduction : Prop := ArithmeticResults.Curves2.PlaneModelZeroCountBound → HigherGenusUniformIntegralBound

def NondegenerateEpsilonAssembly : Prop := AbsIrreducibleImpliesIrreducible → (∀ G : ℚ[X][X], absolutelyIrreducible G →
    0 < G.natDegree → ∃ g, HasFunctionFieldGenus G g) →
  CoefficientDescentOfManyBoxZeros → HigherGenusUniformIntegralBound → GenusZeroSubpolyCount → GenusOneSubpolyCount →
      BinaryProjectiveTriple

def ShiftedBoxEpsilonAssembly : Prop := AbsIrreducibleImpliesIrreducible → ShiftEvalFormula → ShiftPreservesDegreeBound →
    ShiftPreservesAbsIrreducible → ShiftPreservesGenus →
  CoefficientDescentOfManyBoxZeros → HigherGenusUniformIntegralBound → GenusOneSubpolyCount → ShiftedBoxEpsilonBound

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
