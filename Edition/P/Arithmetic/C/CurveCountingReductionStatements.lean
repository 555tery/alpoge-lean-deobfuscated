/- Reading edition
States the bridge propositions converting bivariate polynomials to two-variable
multivariate ones, and the reductions from a general integral point bound to box counts on
positive-genus or nondegenerate plane curves.
-/

module
public import P.Arithmetic.C.CurveCountingInputStatements
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

def LiesOnPolynomialCurve2 {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def IntegralPointBound (V : ℕ → ℕ) : Prop := ∀ g m : ℕ, m ≤ g → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ g) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ LiesOnPolynomialCurve2 I x) →
      (T.card : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def doublingHom (G : ℚ[X][X]) : MvPolynomial (Fin 2) ℚ :=
  G.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

def BivariateEvalCompat : Prop := ∀ (S : Type) [CommRing S] [Algebra ℚ S] (G : ℚ[X][X]) (s t : S),
  MvPolynomial.aeval ![s, t] (doublingHom G) = G.eval₂ (eval₂RingHom (algebraMap ℚ S) s) t

def BivariateTotalDegreeBound : Prop := ∀ (G : ℚ[X][X]) (r : ℕ), totalDegreeLe G r → (doublingHom G).totalDegree ≤ r

def BivariateQuotientDimLeOne : Prop := ∀ G : ℚ[X][X], G ≠ 0 →
  ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {doublingHom G}) ≤ 1

def PolynomialParameterConstant : Prop := ∀ (G : ℚ[X][X]) (g : ℕ) (p q : ℚ[X]), absolutelyIrreducible G →
    HasFunctionFieldGenus G g → 1 ≤ g →
  G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def NondegenerateNoPolynomialParam : Prop := ∀ (G : ℚ[X][X]) (r : ℕ) (p q : ℚ[X]), totalDegreeLe G r →
  topFormNonvanishing G r → G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def ShiftedBoxCurveCountBound (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  absolutelyIrreducible G → totalDegreeLe G r → (∃ e, 1 ≤ e ∧ HasFunctionFieldGenus G e) → 1 ≤ N →
    ((shiftedBoxZeros G a b N).ncard : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ)

def NondegenerateCurveCountBound (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (X : ℝ), G ≠ 0 →
  totalDegreeLe G r → topFormNonvanishing G r → 1 ≤ X → ((boxZeros G X).ncard : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def ShiftedBoxBoundReduction : Prop := ∀ V : ℕ → ℕ, IntegralPointBound V → ShiftEvalFormula → ShiftPreservesDegreeBound →
    ShiftPreservesAbsIrreducible →
  ShiftPreservesGenus → BivariateEvalCompat → BivariateTotalDegreeBound → BivariateQuotientDimLeOne →
      PolynomialParameterConstant → ShiftedBoxCurveCountBound V

def NondegenerateBoundReduction : Prop := ∀ V : ℕ → ℕ, IntegralPointBound V → BivariateEvalCompat →
    BivariateTotalDegreeBound → BivariateQuotientDimLeOne →
  NondegenerateNoPolynomialParam → NondegenerateCurveCountBound V

def ShiftedBoxEpsilonUpgrade : Prop := ∀ V : ℕ → ℕ, ShiftedBoxCurveCountBound V → ShiftedBoxEpsilonBound

def NondegenerateEpsilonUpgrade : Prop := ∀ V : ℕ → ℕ, NondegenerateCurveCountBound V → BinaryProjectiveTriple

def IntegralPointBoundOffPolynomialCurves : Prop := ∀ m r : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ r) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ LiesOnPolynomialCurve2 I x) →
      (T.card : ℝ) ≤ C * X ^ ε

def IntegralPointEpsilonUpgrade : Prop := ∀ V : ℕ → ℕ, IntegralPointBound V → IntegralPointBoundOffPolynomialCurves

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
