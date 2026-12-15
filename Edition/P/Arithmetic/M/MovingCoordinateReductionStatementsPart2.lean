/- Reading edition
Defines the moving coordinate action formula, a lower bound on parameter exponents after
differentiation, the index weight conversion, and the matrix auxiliary reduction.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialGrowthParameters
public import P.CoordinateModels.P.PerturbedEvaluationDivisibility

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def MovingCoordinatesActionFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    CoordinateFamily.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (wittShear p K m θ e) =
      WittAuxiliary.act2 (parameterMatrix θ)
        ![CoordinateFamily.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (wittVariables p (constantDepth 3 (m + 1)) K) 1 ^ e *
            CoordinateFamily.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (wittVariables p (constantDepth 3 (m + 1)) K) 2,
          CoordinateFamily.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (wittVariables p (constantDepth 3 (m + 1)) K) 0]

def MovingDerivativeExponentBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : CoordPolynomial K (constantDepth 2 (m + 1))),
    WittAuxiliary.AuxVar (fun v => parameterMatrix (θ v)) m μ₁ μ₂ T (rename (fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : WittMultiIndex (constantDepth 2 (m + 1))) (a : WittMultiIndex (constantDepth 3 (m + 1))),
      a ∈ (ev K _ (wittShear p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * SectorVanishing.wt p I ≤ a (parameterCoord m)

def IndexWeightSlotWeightFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : WittMultiIndex (constantDepth 2 (m + 1))),
    indexWeight p 1 a = (Finsupp.weight (WittAuxiliary.slotVectorWeight p) (a.mapDomain fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m

def MatrixToRootAuxiliaryExistence : Prop := ∀ q c m l : ℕ, MatrixAuxiliaryExistence 2 q c m l → NonzeroRootConstraintExists q (c + 2) m l

end ArithmeticCore.Gadget.LocalCertificateExistence
