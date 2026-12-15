/- Reading edition
Defines monic bivariate homogeneous curve forms, nondegeneracy data, prime thresholds and
complexity bounds, and states the auxiliary Witt-vector polynomial, embedding-product
nonvanishing and final height-bound propositions.
-/

import P.Arithmetic.N.NumberFieldCurveHeightStatements
import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section
variable {R : Type} [CommRing R]
def embedCurvePolynomial (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)
def rho2 (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![embedCurvePolynomial G, MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure HomogeneousMonicForm {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure NondegenerateCurveData {K : Type} [Field K] (a N : ℕ) (G : (BinaryPolynomial K)[X]) (α β : K) (lam : BinaryPolynomial K) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : WeightedMonicForm a N G
  lambdaHomogeneous : lam.IsHomogeneous (a - 1)
  exists_torsion_mul_eval_ne_zero : Irreducible G
  R : ∀ h : BinaryPolynomial K, h ∣ normInAdjoinRoot G (derivative G) → h ∣ normInAdjoinRoot G (weightedDirectionalDerivative G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def baseMultiplicity (a N : ℕ) : ℕ := 8 * a * N ^ 2
def degreeBound17 (a N : ℕ) : ℕ := baseMultiplicity a N * (a * N + 2) + 2 * a * (N - 1)
def hCompat8 (a N : ℕ) : ℕ := degreeBound17 a N + 100 * a ^ 2 * N ^ 4 + 5
def scaledPrimeThreshold (a N d : ℕ) : ℕ := 2 * (d + 1) * hCompat8 a N
def wt (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]
abbrev depthTwo : Fin 5 → ℕ := fun _ => 2
def wittConstCoeff {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

def AuxPolynomialModPStatement : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], hCompat8 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (PrimeFieldClosure p)))[X]) (m0 : WittVector p (PrimeFieldClosure p)) (ζ : Fin 5 → WittVector p (PrimeFieldClosure p))
    (α β : PrimeFieldClosure p) (lam : BinaryPolynomial (PrimeFieldClosure p)), HomogeneousMonicForm a N G →
    NondegenerateCurveData a N (G.map (MvPolynomial.map wittConstCoeff)) α β lam →
    MvPolynomial.eval ![0, 1] (normInAdjoinRoot (G.map (MvPolynomial.map wittConstCoeff)) (derivative (G.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 →
    MvPolynomial.eval ![wittConstCoeff (ζ 0), wittConstCoeff (ζ 2)]
      (normInAdjoinRoot (G.map (MvPolynomial.map wittConstCoeff)) (derivative (G.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 →
    wittConstCoeff (ζ 0) ≠ 0 → wittConstCoeff m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (rho2 G m0 q) = 0) →
    ∃ P : CoordPolynomial (PrimeFieldClosure p) depthTwo, P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1 (hCompat8 a N) ∧ P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) (wt a) (degreeBound17 a N) ∧
      P ∈ (Submodule.span (PrimeFieldClosure p) {wittFrobeniusSubstitution p depthTwo (PrimeFieldClosure p) (MvPolynomial.X 0) ^ (degreeBound17 a N + 1)} ⊔
          relationSpace p (PrimeFieldClosure p) 2 (hCompat8 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVariables p depthTwo (PrimeFieldClosure p)) (rho2 G m0 q))) *
        weightAtMost p depthTwo (PrimeFieldClosure p) 1 (hCompat8 a N) ∧
      ev (PrimeFieldClosure p) depthTwo ζ P ≠ 0

def EmbeddingProductNonvanishingStatement : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (epsilon6 : ℝ), 0 ≤ epsilon6 → 2 * d * hCompat8 a N ≤ k →
    (∀ i, ∃ P : CoordPolynomial (PrimeFieldClosure p) depthTwo, P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1 (hCompat8 a N) ∧ P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) (wt a) (degreeBound17 a N) ∧
      P ∈ (Submodule.span (PrimeFieldClosure p) {wittFrobeniusSubstitution p depthTwo (PrimeFieldClosure p) (MvPolynomial.X 0) ^ (degreeBound17 a N + 1)} ⊔
          relationSpace p (PrimeFieldClosure p) 2 (hCompat8 a N) (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVariables p depthTwo (PrimeFieldClosure p))
            (rho2 (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        weightAtMost p depthTwo (PrimeFieldClosure p) 1 (hCompat8 a N) ∧
      ev (PrimeFieldClosure p) depthTwo (fun l => σ i (z l)) P ≠ 0) →
    ∃ TaggedIndex ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (PrimeFieldClosure p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : Fin 5 × Fin d => 2) (PrimeFieldClosure p) (l, q.2)) (rho2 G m0 q.1))
        (fun q => (fun l => epsilon6 * wt a l) q.1) (fun _ => d * degreeBound17 a N * epsilon6)
        (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^ (fun _ : ℕ => degreeBound17 a N + 1) j) 1,
      ev (PrimeFieldClosure p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) TaggedIndex ≠ 0

def HeightBoundStatement (coeffBound6 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((coeffBound6 a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β + multivariateCoeffHeightSum lam + Real.log |(discr F : ℝ)|) < StatementData.ht t →
    ∃ (J : ℝ) (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (epsilon6 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ epsilon6 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ epsilon6 * wt a l * J ∧ epsilon6 * wt a l ≤ 1 / 5) ∧
      (∀ i, (rho2 ParameterInputIndex m0 i).totalDegree ≤ scaledPrimeThreshold a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((rho2 ParameterInputIndex m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (rho2 ParameterInputIndex m0 i) = 0) ∧
      integerLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * degreeBound17 a N * epsilon6 : ℝ) + 1 / scaledPrimeThreshold a N d ≤ (degreeBound17 a N + 1 : ℕ) * (integerLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ integerLogHeight M ≤ scaledPrimeThreshold a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M → scaledPrimeThreshold a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (bivariatePoly3 : BinaryPolynomial (PrimeFieldClosure p)), HomogeneousMonicForm a N (ParameterInputIndex.map (MvPolynomial.map σ)) ∧
          NondegenerateCurveData a N ((ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff)) α' β' bivariatePoly3 ∧
          MvPolynomial.eval ![0, 1] (normInAdjoinRoot ((ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff))
            (derivative ((ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff)))) ≠ 0 ∧
          MvPolynomial.eval ![wittConstCoeff (σ (z 0)), wittConstCoeff (σ (z 2))]
            (normInAdjoinRoot ((ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff))
              (derivative ((ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff)))) ≠ 0 ∧
          wittConstCoeff (σ (z 0)) ≠ 0 ∧ wittConstCoeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (rho2 (ParameterInputIndex.map (MvPolynomial.map σ)) (σ m0) q) = 0

end ArithmeticCore.D
