/- Reading edition
States the component propositions on integral models, rank-preserving denominators, norm
coefficient bounds, irreducibility and nondegeneracy modulo primes, and parameter
arithmetic, and combines them to obtain the final explicit height bound.
-/

import P.Arithmetic.W.WeightedCurveDifferentialStatements

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def curveComplexity {F : Type} [Field F] [NumberField F] (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) : ℝ :=
  1 + nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β + multivariateCoeffHeightSum lam + Real.log |(discr F : ℝ)|

abbrev chartTransform {F : Type} [Field F] [NumberField F] (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (BinaryPolynomial F)[X] :=
  ParameterInputIndex.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev reduceForm {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p))
    (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (BinaryPolynomial (PrimeFieldClosure p))[X] :=
  (ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff)

def ReductionOrSmallHeightStatement (c1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ curveComplexity G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ curveComplexity G α β lam ∧
    (StatementData.ht t ≤ c1 a N d * curveComplexity G α β lam ∨
     ∃ (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (auxPoly4 : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F)
       (z : Fin 5 → 𝓞 F),
      HomogeneousMonicForm a N ParameterInputIndex ∧ WeightedCurveData a N (chartTransform ParameterInputIndex) (α₁ : F) (β₁ : F) (auxPoly4.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * curveComplexity G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ c1 a N d * curveComplexity G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ c1 a N d * curveComplexity G α β lam ∧
      (∀ m, Real.log (max 1 (house ((auxPoly4.coeff m : 𝓞 F) : F))) ≤ c1 a N d * curveComplexity G α β lam) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ c1 a N d * curveComplexity G α β lam ∧
      (∀ i, (rho2 ParameterInputIndex m0 i).totalDegree ≤ scaledPrimeThreshold a N d ∧
        (∀ m, Real.log (max 1 (house (((rho2 ParameterInputIndex m0 i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * curveComplexity G α β lam) ∧
        MvPolynomial.eval z (rho2 ParameterInputIndex m0 i) = 0) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (StatementData.ht t + c1 a N d * curveComplexity G α β lam)) ∧
      (d : ℝ) * (StatementData.ht t - c1 a N d * curveComplexity G α β lam) ≤ integerLogHeight (Algebra.norm ℤ (z 0)) ∧
      integerLogHeight (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (StatementData.ht t + c1 a N d * curveComplexity G α β lam) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0)

def RankPreservingDenominatorStatement : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
    (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
    ∃ E : ℤ, E ≠ 0 ∧ integerLogHeight E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
        (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def FullDataModPStatement (finiteness_branch_of_auxiliary_results : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (auxPoly4 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    HomogeneousMonicForm a N ParameterInputIndex → WeightedCurveData a N (chartTransform ParameterInputIndex) (α₁ : F) (β₁ : F) (auxPoly4.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((auxPoly4.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ integerLogHeight E ≤ finiteness_branch_of_auxiliary_results a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E → scaledPrimeThreshold a N d < p →
        NondegenerateCurveData a N (reduceForm σ ParameterInputIndex) (wittConstCoeff (σ α₁)) (wittConstCoeff (σ β₁)) (auxPoly4.map (wittConstCoeff.comp σ))

def AuxiliaryNonvanishingModPStatement (widthFactor : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    HomogeneousMonicForm a N ParameterInputIndex → (∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (rho2 ParameterInputIndex m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ integerLogHeight E ≤ integerLogHeight E₃ + widthFactor a N d * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
        HomogeneousMonicForm a N (ParameterInputIndex.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (normInAdjoinRoot (reduceForm σ ParameterInputIndex) (derivative (reduceForm σ ParameterInputIndex))) ≠ 0 ∧
        MvPolynomial.eval ![wittConstCoeff (σ (z 0)), wittConstCoeff (σ (z 2))] (normInAdjoinRoot (reduceForm σ ParameterInputIndex) (derivative (reduceForm σ ParameterInputIndex))) ≠ 0 ∧
        wittConstCoeff (σ (z 0)) ≠ 0 ∧ wittConstCoeff (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval (fun l => σ (z l)) (rho2 (ParameterInputIndex.map (MvPolynomial.map σ)) (σ m0) q) = 0


def resultantNorm {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

def NormMapCommutesStatement : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]), G.Monic →
    MvPolynomial.map φ (resultantNorm G H) = resultantNorm (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ))

def NormCoeffBoundStatement (cr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L → HomogeneousMonicForm a N G → H.natDegree ≤ N →
    (∀ i, (H.coeff i).totalDegree ≤ a * N) →
    (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    ∀ m, Real.log (max 1 (house (((resultantNorm G H).coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + L)

def hTDep {K : Type} [Field K] (u : K[X][X]) : K[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def wronskianBracket {K : Type} [Field K] (G u : K[X][X]) : K[X][X] := derivative G * hTDep u - hTDep G * derivative u

def IrreducibleDerivativeDivisionStatement : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
    G ∣ derivative G * wronskianBracket G u - u * wronskianBracket G (derivative G) → ∃ c : K, G ∣ u - C (C c) * derivative G

def IrreducibleModPStatement (ci : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (auxPoly4 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    HomogeneousMonicForm a N ParameterInputIndex → WeightedCurveData a N (chartTransform ParameterInputIndex) (α₁ : F) (β₁ : F) (auxPoly4.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ integerLogHeight E ≤ ci a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E → scaledPrimeThreshold a N d < p →
        Irreducible (reduceForm σ ParameterInputIndex)

def DivisorDegreeModPStatement (cg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (auxPoly4 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    HomogeneousMonicForm a N ParameterInputIndex → WeightedCurveData a N (chartTransform ParameterInputIndex) (α₁ : F) (β₁ : F) (auxPoly4.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((auxPoly4.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ integerLogHeight E ≤ cg a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E → scaledPrimeThreshold a N d < p →
        ∀ h : BinaryPolynomial (PrimeFieldClosure p), h ∣ normInAdjoinRoot (reduceForm σ ParameterInputIndex) (derivative (reduceForm σ ParameterInputIndex)) →
          h ∣ normInAdjoinRoot (reduceForm σ ParameterInputIndex) (weightedDirectionalDerivative (reduceForm σ ParameterInputIndex) (wittConstCoeff (σ α₁)) (wittConstCoeff (σ β₁)) (auxPoly4.map (wittConstCoeff.comp σ))) →
          h.totalDegree + 2 * N < a * N * (N - 1)

def IntegralModelReductionStatement (cm : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    StatementData.ht t ≤ cm a N d * curveComplexity G α β lam ∨
    ∃ (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (auxPoly4 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      HomogeneousMonicForm a N ParameterInputIndex ∧ WeightedCurveData a N (chartTransform ParameterInputIndex) (α₁ : F) (β₁ : F) (auxPoly4.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ cm a N d * curveComplexity G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ cm a N d * curveComplexity G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ cm a N d * curveComplexity G α β lam ∧
      (∀ m, Real.log (max 1 (house ((auxPoly4.coeff m : 𝓞 F) : F))) ≤ cm a N d * curveComplexity G α β lam) ∧
      MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 ∧
      MvPolynomial.eval ![1, t'] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 ∧
      (chartTransform ParameterInputIndex).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
      StatementData.ht t ≤ StatementData.ht t' + cm a N d * curveComplexity G α β lam ∧
      StatementData.ht t' ≤ StatementData.ht t + cm a N d * curveComplexity G α β lam ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def IntegralPointConstructionStatement (countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N → HomogeneousMonicForm a N ParameterInputIndex →
    (∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 →
    MvPolynomial.eval ![1, t'] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 →
    (chartTransform ParameterInputIndex).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 → (∀ w : InfinitePlace F, w t' ≤ 2) →
    ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
      (∀ i, (rho2 ParameterInputIndex m0 i).totalDegree ≤ scaledPrimeThreshold a N d ∧
        (∀ m, Real.log (max 1 (house (((rho2 ParameterInputIndex m0 i).coeff m : 𝓞 F) : F))) ≤
          countable_algebraicClosure_rat a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        MvPolynomial.eval z (rho2 ParameterInputIndex m0 i) = 0) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ countable_algebraicClosure_rat a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
        wt a l * (StatementData.ht t' + countable_algebraicClosure_rat a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * (StatementData.ht t' - countable_algebraicClosure_rat a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤ integerLogHeight (Algebra.norm ℤ (z 0)) ∧
      integerLogHeight (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (StatementData.ht t' + countable_algebraicClosure_rat a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0

def combinedFactorBound (c1 finiteness_branch_of_auxiliary_results widthFactor : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := (c1 a N d + 1) * (finiteness_branch_of_auxiliary_results a N d + widthFactor a N d + 1) * (4 * degreeBound17 a N + 4)

def ParameterArithmeticStatement (c1 finiteness_branch_of_auxiliary_results widthFactor : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
    ((combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
    (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
    lE ≤ (finiteness_branch_of_auxiliary_results a N d : ℝ) * (1 + c1 a N d * X) + widthFactor a N d * (1 + c1 a N d * X) +
      2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
    0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
    (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
    0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
    lx ≤ (10 * max a d : ℕ) * h / 5 ∧
    (d * degreeBound17 a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) + 1 / scaledPrimeThreshold a N d ≤
      (degreeBound17 a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
    lE ≤ scaledPrimeThreshold a N d * ((10 * max a d : ℕ) * h)


theorem height_bound_of_components {cm countable_algebraicClosure_rat cr cg ci c1 finiteness_branch_of_auxiliary_results widthFactor : ℕ → ℕ → ℕ → ℕ} (hm : IntegralModelReductionStatement cm) (hq : IntegralPointConstructionStatement countable_algebraicClosure_rat) (hr : NormMapCommutesStatement)
    (hs : NormCoeffBoundStatement cr)
    (hDistConeLe : IntegralModelReductionStatement cm → IntegralPointConstructionStatement countable_algebraicClosure_rat → ReductionOrSmallHeightStatement c1) (h2 : RankPreservingDenominatorStatement) (hk : IrreducibleDerivativeDivisionStatement)
    (hg : RankPreservingDenominatorStatement → NormMapCommutesStatement → NormCoeffBoundStatement cr → DivisorDegreeModPStatement cg) (hw : FactorizationDegreeBound)
    (hi : RankPreservingDenominatorStatement → NormMapCommutesStatement → NormCoeffBoundStatement cr → IrreducibleDerivativeDivisionStatement → FactorizationDegreeBound → IrreducibleModPStatement ci)
    (hCompose4 : DivisorDegreeModPStatement cg → IrreducibleModPStatement ci → FullDataModPStatement finiteness_branch_of_auxiliary_results) (h4 : ParameterArithmeticStatement c1 finiteness_branch_of_auxiliary_results widthFactor)
    (hClose4 : NormMapCommutesStatement → NormCoeffBoundStatement cr → AuxiliaryNonvanishingModPStatement widthFactor) :
    HeightBoundStatement (combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor) := by
  have h1 := hDistConeLe hm hq
  have h3 := hCompose4 (hg h2 hr hs) (hi h2 hr hs hk hw)
  have h5 := hClose4 hr hs
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hHeightLower
  obtain ⟨auxX, hX1, hXD, hCases⟩ := h1 a N d F hd G α β lam hD s t hst
  have hScaledComplexityLtHt : ((combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (J₀ + Q + 1) : ℕ) : ℝ) * curveComplexity G α β lam < StatementData.ht t := hHeightLower
  have hConstLeScaled : c1 a N d ≤ combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (J₀ + Q + 1) := by
    unfold combinedFactorBound
    calc c1 a N d ≤ c1 a N d + 1 := Nat.le_succ _
      _ ≤ (c1 a N d + 1) * ((finiteness_branch_of_auxiliary_results a N d + widthFactor a N d + 1) * (4 * degreeBound17 a N + 4) * (J₀ + Q + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hcR : (c1 a N d : ℝ) * curveComplexity G α β lam ≤ ((combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (J₀ + Q + 1) : ℕ) : ℝ) * curveComplexity G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hConstLeScaled) (by linarith)
  rcases hCases with hFirstCase | ⟨ParameterInputIndex, α₁, β₁, auxPoly4, m0, z, hRootSpec8, hDegBound20, hCoeffLogHouse, hAlphaLog, hLogBound45, hClosed4, hLowBound5, hRangeSpec, hz, hlo, affine_height_linear_forms_le_add_const, hm0, hZNonneg3,
    hPairZeroOne, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * curveComplexity G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ StatementData.ht t + c1 a N d * curveComplexity G α β lam := by linarith
  obtain ⟨E₃, hEThree, hEThreeBound, hEThreeAux⟩ := h3 a N d F hd ParameterInputIndex α₁ β₁ auxPoly4 _ hΛ hRootSpec8 hDegBound20 hPairZeroOne hCoeffLogHouse hAlphaLog hLogBound45 hClosed4
  have hLogHouseZeroLe : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ StatementData.ht t + c1 a N d * curveComplexity G α β lam := by
    simpa [wt] using hz 0
  have hLogHouseTwoLe : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ StatementData.ht t + c1 a N d * curveComplexity G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, hENonneg, hEBound, hLAux, hPair⟩ := h5 a N d F hd ParameterInputIndex m0 z E₃ _ _ hΛ hL hEThree hRootSpec8 hCoeffLogHouse hLowBound5 hLogHouseZeroLe hLogHouseTwoLe hm0 hZNonneg3 hPairZeroOne hxz
    (fun q => (hRangeSpec q).2.2)
  obtain ⟨hJPos, hJNonneg, hQLe, hQAux, hTauNonneg, hTauEstimate, hTauUpper, hTauZero, hLogX, hPrelimBound, hParameterBound⟩ :=
    h4 a N d J₀ Q hD.a1 hD.N2 auxX (curveComplexity G α β lam) (StatementData.ht t) (integerLogHeight (Algebra.norm ℤ (z 0))) (integerLogHeight E) hX1 hScaledComplexityLtHt hlo affine_height_linear_forms_le_add_const
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * StatementData.ht t = J at *
  generalize (StatementData.ht t + c1 a N d * curveComplexity G α β lam) / J = τ at *
  refine ⟨J, ParameterInputIndex, m0, z, τ, E, hJNonneg, ?_, hTauNonneg, ?_, ?_, hLogX, hPrelimBound, hENonneg, hParameterBound, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) hQLe
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (StatementData.ht t + c1 a N d * curveComplexity G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * hTauEstimate
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(hRangeSpec i).1, fun m => ?_, (hRangeSpec i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((hRangeSpec i).2.1 m) (Nat.cast_nonneg Q)) hQAux
  · intro p _ σ hPM hkp
    obtain ⟨hFirstMoment, hValRatio, hXSubNe, hx', hm', hSumZero⟩ := hPair p σ hPM
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => hPM (dvd_trans h hEBound)
    exact ⟨_, _, _, hFirstMoment, hEThreeAux p σ hp3 hkp, hValRatio, hXSubNe, hx', hm', hSumZero⟩

end ArithmeticCore.D
