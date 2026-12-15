/- Reading edition
States projective height formulas, bounds for integral representatives and sheared
coefficients, separability and Bézout criteria, and invariance properties of normalized
prime losses.
-/

import P.Arithmetic.S.ShearedBinaryFormFactorizationData

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

def ProjectiveHeightFormula : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * StatementData.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))

def SmallIntegralRepresentatives : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ μ : 𝓞 F, μ ≠ 0 ∧ a₁ * b = μ * a ∧
    (∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤ StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, μ}) : ℝ) ≤ finrank ℚ F * onePlusLogAbsDiscriminant F

def InfinitePlaceLowerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (∀ w : InfinitePlace F, Real.log (max (w (x : F)) (w (y : F))) ≤ StatementData.ht ((x : F) / y) + onePlusLogAbsDiscriminant F) →
  ∀ w : InfinitePlace F, StatementData.ht ((x : F) / y) - finrank ℚ F * onePlusLogAbsDiscriminant F ≤ Real.log (max (w (x : F)) (w (y : F)))

def BoundedGoodShearExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ), (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ evalBinaryForm G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w ((x : F) + j * y))

def ShearIdentities : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (shearMatrix j G).IsHomogeneous q) ∧
  (∀ x y : R, evalBinaryForm (shearMatrix j G) (x + j * y) y = evalBinaryForm G x y) ∧
  evalBinaryForm (shearMatrix j G) 0 1 = evalBinaryForm G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (shearMatrix j G) = shearMatrix (f j) (map f G)) ∧
  shearMatrix (-j) (shearMatrix j G) = G

def ShearPreservesSquarefree : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (shearMatrix j G)

def ShearCoeffLogHouseBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, logHouse (G.coeff i) ≤ B) →
    ∀ i, logHouse ((shearMatrix (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)

def DehomogenizationIdentities : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R), G.IsHomogeneous q →
  (∀ i, (dehomogenizeAtFirstOne G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), dehomogenizeAtFirstOne (map f G) = (dehomogenizeAtFirstOne G).map f

def DehomogenizedDegreeAndSeparability : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ) (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → evalBinaryForm G 0 1 ≠ 0 →
    (dehomogenizeAtFirstOne G).natDegree = q ∧ (dehomogenizeAtFirstOne G).Separable

def SeparableBezoutHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F)) (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' → (∀ i, logHouse (f.coeff i) ≤ B') →
    ∃ (resultant4 : 𝓞 F) (u w : Polynomial (𝓞 F)), resultant4 ≠ 0 ∧ u * f + w * Polynomial.derivative f = Polynomial.C resultant4 ∧
      logHouse resultant4 ≤ 8 * q ^ 2 * (B' + 1)

def PowerBalancingFactors : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * onePlusLogAbsDiscriminant F ∧
    logHouse (y * ζ ^ r) ≤ logNorm2 y / finrank ℚ F + r * onePlusLogAbsDiscriminant F ∧
    logHouse α ≤ (logHouse y - logNorm2 y / finrank ℚ F) / r + finrank ℚ F * onePlusLogAbsDiscriminant F

def EvaluationRadicalBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → evalBinaryForm G x y ≠ 0 →
    logRadical (Ideal.span {evalBinaryForm G x y}) ≤
      finrank ℚ F * normalizedValuationLoss q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)

def ProjectiveLossInvariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    normalizedValuationLoss q G a₁ μ = normalizedValuationLoss q G a b

def ShearLossInvariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), normalizedValuationLoss q (shearMatrix (j : 𝓞 F) G) (x + j * y) y = normalizedValuationLoss q G x y

def HomogeneousEvalLogHouseBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, logHouse (G.coeff i) ≤ B) →
    logHouse (evalBinaryForm G x y) ≤ B + Real.log (q + 1) + q * max (logHouse x) (logHouse y)

def ProjectiveHeightFromQuotientFormula : Prop := HeightNormFormula → ProjectiveHeightFormula
def SmallRepresentativesFromHeight : Prop := MinkowskiIdealElement → ProjectiveHeightFormula → SmallIntegralRepresentatives
def PlaceLowerBoundFromHeight : Prop := ProjectiveHeightFormula → InfinitePlaceLowerBound
def SquarefreeShearFromIdentities : Prop := ShearIdentities → ShearPreservesSquarefree
def PowerBalancingFromIdealBounds : Prop := MinkowskiIdealElement → LogHouseNormProperties → PowerBalancingFactors
def ShearLossFromIdentities : Prop := ShearIdentities → ShearLossInvariance

end ArithmeticCore.Gadget
