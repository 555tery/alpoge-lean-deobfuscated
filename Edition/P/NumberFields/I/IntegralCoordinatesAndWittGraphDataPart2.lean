/- Reading edition
Defines arithmetic estimates for scaling, shearing, power decomposition, and bounded
linear combinations, together with the integral graph data they are intended to produce.
-/

import P.NumberFields.B.BinaryFormWitnessSystemPart2
import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

def logApproximationFactor (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * idealApproximationConstant F)

def fieldComplexity (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + logRootDiscriminant F

def shearedFormValue {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : witnessIndex r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (shearPolynomial j G)

def NumberFieldConstantBounds : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDiscriminant F ∧ 2 ≤ idealApproximationConstant F ∧
  logApproximationFactor F ≤ 2 * fieldComplexity F ∧ 1 ≤ fieldComplexity F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def LogNormProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ logNorm2 x ∧ logNorm2 x ≤ logHouse x ∧ logNorm2 (x * y) = logNorm2 x + logNorm2 y ∧
  (∀ k : ℕ, logNorm2 (x ^ k) = k * logNorm2 x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm2 x

def ShearThresholdBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ heightThreshold7 q r F H

def BalancedIntegralPairExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, idealApproximationConstant F * Real.exp (StatementData.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * idealApproximationConstant F * Real.exp (StatementData.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * logApproximationFactor F

def PowerScalingExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ logHouse s₀ ≤ 2 * logApproximationFactor F ∧
    r * logHouse β ≤ logHouse y - logNorm2 y + r * logApproximationFactor F ∧ logHouse (y * ζ ^ r) ≤ logNorm2 y + 2 * r * logApproximationFactor F

def BoundedPowerDecomposition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y = (∏ j, u j ^ ex r j) * y' ∧
    logHouse n₀ ≤ (r ^ 4 + 1) * logApproximationFactor F ∧ logHouse y' ≤ logHouse y + (r ^ 4 + 1) * logApproximationFactor F ∧
    (∀ j, logHouse (u j) ≤ logNorm2 y + logApproximationFactor F) ∧ logHouse (∏ j, u j ^ (ex r j - 1)) ≤ logNorm2 y + r ^ 4 * logApproximationFactor F ∧
    (1 - 2 / (r : ℝ)) * logNorm2 y - ArithmeticCore.F.logRadical (Ideal.span {y}) / finrank ℚ F ≤
      logNorm2 (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def BoundedProductRelation : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β = s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    logHouse ζ' ≤ logHouse φ + logApproximationFactor F ∧ logHouse ρ' ≤ logHouse β + logHouse s₀ + logApproximationFactor F

def BoundedLinearCombination : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logApproximationFactor F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ logHouse M ≤ 2 * logApproximationFactor F ∧ logHouse t' ≤ logHouse x + logApproximationFactor F ∧
    logHouse s' ≤ logHouse y + 3 * logApproximationFactor F

def BoundedShearedPairExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ StatementData.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (shearPolynomial j G) ≠ 0 ∧ eval ![x, y] (shearPolynomial j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      StatementData.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    logHouse x ≤ StatementData.ht ((a : F) / b) + logApproximationFactor F + Real.log (finrank ℚ F + q + 1) ∧
    logHouse y ≤ StatementData.ht ((a : F) / b) + logApproximationFactor F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logApproximationFactor F ∧
    logHouse (eval ![x, y] (shearPolynomial j G)) ≤ H + Real.log (q + 1) + q * (StatementData.ht ((a : F) / b) + logApproximationFactor F) ∧
    ArithmeticCore.F.logRadical (Ideal.span {eval ![x, y] (shearPolynomial j G)}) / finrank ℚ F ≤ binaryFormRadical q G a b + logApproximationFactor F ∧
    ∀ i, logHouse ((shearPolynomial j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure IntegralGraphData {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H h N : ℝ)
    (j : ℕ) (z : witnessIndex r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (auxiliaryPolynomialSystem r K (shearPolynomial j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (shearPolynomial j G) ≠ 0
  ySpec : shearedFormValue j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, logHouse ((shearPolynomial j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : logHouse s₀ ≤ 2 * logApproximationFactor F ∧ logHouse n₀ ≤ (r ^ 4 + 1) * logApproximationFactor F ∧ logHouse M ≤ 2 * logApproximationFactor F
  value : logHouse (shearedFormValue j G z) ≤ H + Real.log (q + 1) + q * (h + logApproximationFactor F)
  point : logHouse (z (.inl 0)) ≤ h + logApproximationFactor F + Real.log (finrank ℚ F + q + 1) ∧ logHouse (z (.inl 1)) ≤ h + logApproximationFactor F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm2 (z (.inl 0))
  unit : r * logHouse (z (.inl 2)) ≤ logHouse (shearedFormValue j G z) - logNorm2 (shearedFormValue j G z) + r * logApproximationFactor F ∧
    logHouse (z (.inl 3)) ≤ logNorm2 (shearedFormValue j G z) + 2 * r * logApproximationFactor F
  auxiliary_structure_of_components : K * logNorm2 (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * logNorm2 (shearedFormValue j G z) - N - logApproximationFactor F) ≤
    logNorm2 (z (.inl 7))
  logHouseBound2 : logHouse (z (.inl 7)) ≤ K * logHouse (z (.inl 0)) + logNorm2 (shearedFormValue j G z) + r ^ 4 * logApproximationFactor F
  sizes : logHouse (z (.inl 4)) ≤ logHouse (z (.inl 7)) + logApproximationFactor F ∧ logHouse (z (.inl 5)) ≤ logHouse (z (.inl 2)) + 3 * logApproximationFactor F ∧
    logHouse (z (.inl 6)) ≤ logHouse (shearedFormValue j G z) + (r ^ 4 + 1) * logApproximationFactor F ∧
    logHouse (z (.inl 8)) ≤ logHouse (z (.inl 1)) + 3 * logApproximationFactor F ∧ logHouse (z (.inl 9)) ≤ logHouse (z (.inl 0)) + logApproximationFactor F ∧
    ∀ i, logHouse (z (.inr i)) ≤ logNorm2 (shearedFormValue j G z) + logApproximationFactor F

def IntegralGraphDataExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ StatementData.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : witnessIndex r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    IntegralGraphData q r K G H (StatementData.ht ((a : F) / b)) (binaryFormRadical q G a b) j z s₀ n₀ M

def GraphBoundsOfIntegralData : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : witnessIndex r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H → heightThreshold7 q r F H ≤ h →
  IntegralGraphData q r K G H h N j z s₀ n₀ M →
  FactorizationDataConditions q r K (shearPolynomial j G) h N (logNorm2 (shearedFormValue j G z)) (heightThreshold7 q r F H) z s₀ n₀ M

end ArithmeticCore.NumberFields.CoordDual.Data2
