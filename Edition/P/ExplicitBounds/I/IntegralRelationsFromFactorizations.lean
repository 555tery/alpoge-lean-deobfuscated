/- Reading edition
Defines integral factorization and Bézout data, constructs a polynomial variable
assignment satisfying seven relations, and specifies admissible height and norm bounds.
-/

import P.ExplicitBounds.N.NumberFieldReductionParameters
import P.Arithmetic.H.HeightBoundEliminationSetup

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open _root_.NumberField Module
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

structure IntegralRelationData (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  lowerCoeffs : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  factorsC : Fin (r ^ 2 + 1) → 𝓞 F
  hInPolar : ℤ
  nb : ℤ
  nc : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  alphaProduct : ℤ
  betaProduct : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  hFactorEqA : (hInPolar : 𝓞 F) * a = (∏ j, lowerCoeffs j ^ ex r j) * a₂
  hFactorEqB : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  hFactorEqC : (nc : 𝓞 F) * c = (∏ j, factorsC j ^ ex r j) * c₂
  eα : ζ * α = alphaProduct
  eβ : ξ * β = betaProduct
  hBezout3 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : hInPolar ≠ 0 ∧ nb ≠ 0 ∧ nc ≠ 0 ∧ alphaProduct ≠ 0 ∧ betaProduct ≠ 0 ∧ M₀ ≠ 0

namespace IntegralRelationData

variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : IntegralRelationData F r)

def commonMultiplier : ℤ := R.alphaProduct ^ r * R.betaProduct ^ r * R.hInPolar * R.nb * R.nc

def scale_transfer_props : ℤ := R.M₀ * R.commonMultiplier

def factorProductA : 𝓞 F := ∏ j, R.lowerCoeffs j ^ ex r j

def factorProductB : 𝓞 F := ∏ j, R.ub j ^ ex r j

def factorProductC : 𝓞 F := ∏ j, R.factorsC j ^ ex r j

def scaledCofactorA : 𝓞 F := R.ζ ^ r * (R.betaProduct : 𝓞 F) ^ r * R.nb * R.nc * R.a₂

def scaledCofactorB : 𝓞 F := R.ξ ^ r * (R.alphaProduct : 𝓞 F) ^ r * R.hInPolar * R.nc * R.b₂

def scaledCofactorC : 𝓞 F := (R.alphaProduct : 𝓞 F) ^ r * (R.betaProduct : 𝓞 F) ^ r * R.hInPolar * R.nb * R.c₂

def bezoutWeightA : 𝓞 F := (R.s₀ + R.t₀) * R.scaledCofactorA

def bezoutWeightB : 𝓞 F := R.t₀ * R.scaledCofactorB

def reducedFactorProduct : 𝓞 F :=
  (∏ j, R.lowerCoeffs j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.factorsC j ^ (ex r j - 1))

private theorem cast_commonMultiplier :
    (R.commonMultiplier : 𝓞 F) = (R.alphaProduct : 𝓞 F) ^ r * (R.betaProduct : 𝓞 F) ^ r * R.hInPolar * R.nb * R.nc := by
  push_cast [commonMultiplier]; ring

private theorem alpha_pow_mul_eq_scaled_a :
    R.α ^ r * (R.factorProductA * R.scaledCofactorA) = R.commonMultiplier * R.a := by
  have hz : R.ζ ^ r * R.α ^ r = (R.alphaProduct : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  have hFactorEqA : (R.hInPolar : 𝓞 F) * R.a = R.factorProductA * R.a₂ := R.hFactorEqA
  rw [cast_commonMultiplier, scaledCofactorA]
  linear_combination (R.factorProductA * (R.betaProduct : 𝓞 F) ^ r * R.nb * R.nc * R.a₂) * hz -
    ((R.alphaProduct : 𝓞 F) ^ r * (R.betaProduct : 𝓞 F) ^ r * R.nb * R.nc) * hFactorEqA

private theorem beta_pow_mul_eq_scaled_difference :
    R.β ^ r * (R.factorProductB * R.scaledCofactorB) = R.commonMultiplier * (R.c - R.a) := by
  have hx : R.ξ ^ r * R.β ^ r = (R.betaProduct : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  have hFactorEqB : (R.nb : 𝓞 F) * (R.c - R.a) = R.factorProductB * R.b₂ := R.hFactorEqB
  rw [cast_commonMultiplier, scaledCofactorB]
  linear_combination (R.factorProductB * (R.alphaProduct : 𝓞 F) ^ r * R.hInPolar * R.nc * R.b₂) * hx -
    ((R.alphaProduct : 𝓞 F) ^ r * (R.betaProduct : 𝓞 F) ^ r * R.hInPolar * R.nc) * hFactorEqB

private theorem factorProductC_mul_eq_scaled_c : R.factorProductC * R.scaledCofactorC = R.commonMultiplier * R.c := by
  have hFactorEqC : (R.nc : 𝓞 F) * R.c = R.factorProductC * R.c₂ := R.hFactorEqC
  rw [cast_commonMultiplier, scaledCofactorC]
  linear_combination -((R.alphaProduct : 𝓞 F) ^ r * (R.betaProduct : 𝓞 F) ^ r * R.hInPolar * R.nb) * hFactorEqC

end IntegralRelationData

def relationAssignment {F : Type} [Field F] [NumberField F] {r : ℕ} (R : IntegralRelationData F r) :
    ArithmeticCore.HeightElimination.AuxVar2 r → 𝓞
    F
  | Sum.inl i => ![R.α, R.β, (R.scale_transfer_props : 𝓞 F) * R.factorProductA * R.scaledCofactorA,
      (R.scale_transfer_props : 𝓞 F) * R.factorProductB * R.scaledCofactorB, (R.scale_transfer_props : 𝓞 F) * R.commonMultiplier * R.a,
      (R.scale_transfer_props : 𝓞 F) * R.commonMultiplier * (R.c - R.a), (R.scale_transfer_props : 𝓞 F) * R.commonMultiplier * R.c,
      (R.scale_transfer_props : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.reducedFactorProduct] i
  | Sum.inr (Sum.inl i) => ![R.bezoutWeightB * R.scaledCofactorC, R.bezoutWeightA * R.scaledCofactorC,
      R.bezoutWeightB * R.scaledCofactorA - R.bezoutWeightA * R.scaledCofactorB] i
  | Sum.inr (Sum.inr vj) => ![R.lowerCoeffs, R.ub, R.factorsC] vj.1 vj.2

theorem aeval_relation_eq_zero {F : Type} [Field F] [NumberField F] {r : ℕ} (R : IntegralRelationData F r)
    (i : Fin 7) : MvPolynomial.aeval (relationAssignment R) (ArithmeticCore.HeightElimination.rel r i) = 0 := by
  have hμ : (R.scale_transfer_props : 𝓞 F) = R.M₀ * R.commonMultiplier := by push_cast [IntegralRelationData.scale_transfer_props]; rfl
  have hA := R.alpha_pow_mul_eq_scaled_a
  have hB := R.beta_pow_mul_eq_scaled_difference
  have hC := R.factorProductC_mul_eq_scaled_c
  have hM : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.hBezout3
  fin_cases i <;>
    simp [ArithmeticCore.HeightElimination.rel, ArithmeticCore.HeightElimination.scale2,
        ArithmeticCore.HeightElimination.auxiliary_structure_of_components, relationAssignment,
        IntegralRelationData.reducedFactorProduct,
        Fin.prod_univ_three,
      IntegralRelationData.bezoutWeightA, IntegralRelationData.bezoutWeightB, ← IntegralRelationData.factorProductA.eq_1,
      ← IntegralRelationData.factorProductB.eq_1, ← IntegralRelationData.factorProductC.eq_1]
  · linear_combination (R.factorProductA * R.scaledCofactorA) * hμ - (R.factorProductA * R.scaledCofactorA * R.commonMultiplier) * hM -
      (R.factorProductA * ((R.s₀ + R.t₀) * R.scaledCofactorA)) * hC +
      (R.factorProductA * ((R.s₀ + R.t₀) * R.scaledCofactorA) - R.factorProductA * R.t₀ * R.scaledCofactorA) * hB
  · linear_combination (R.factorProductB * R.scaledCofactorB) * hμ - (R.factorProductB * R.scaledCofactorB * R.commonMultiplier) * hM -
      (R.factorProductB * R.t₀ * R.scaledCofactorB) * hC +
      (R.factorProductB * R.t₀ * R.scaledCofactorB - R.factorProductB * (R.s₀ + R.t₀) * R.scaledCofactorB) * hA
  · linear_combination -(R.scale_transfer_props : 𝓞 F) * hA
  · linear_combination -(R.scale_transfer_props : 𝓞 F) * hB
  · ring
  · linear_combination (R.scale_transfer_props : 𝓞 F) * hμ - (R.scale_transfer_props * R.commonMultiplier : 𝓞 F) * hM

def factorizationBounds {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ)
    (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
      ArithmeticCore.HeightElimination.logHouse (∏ j, u j ^ k j) ≤ ArithmeticCore.HeightElimination.logHouse y + (r :
          ℝ) ^ 4 * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) ∧
    (1 - 2 / (r : ℝ)) * logNorm2 y - idealLogRadical (Ideal.span {y}) ≤
      logNorm2 (∏ j, u j ^ (ex r j - 1))

def balancingBounds {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) :
    Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
      ArithmeticCore.HeightElimination.logHouse (y * ζ ^ r) ≤ logNorm2 y /
      finrank ℚ F + r * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
    ArithmeticCore.HeightElimination.logHouse α ≤ ArithmeticCore.HeightElimination.logHouse y / r + finrank ℚ F *
        ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F

structure IntegralRelationData.AdmissibleBounds {F : Type} [Field F] [NumberField F] {r : ℕ} (R : IntegralRelationData F r)
    (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  quarterMin : ArithmeticCore.HeightElimination.logHouse R.c ≤ StatementData.ht X +
      ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F
  hLogHouseA : ArithmeticCore.HeightElimination.logHouse R.a ≤ StatementData.ht X +
      ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + (3 * finrank ℚ F + 1)
  hHouseDiff : ArithmeticCore.HeightElimination.logHouse (R.c - R.a) ≤ StatementData.ht X +
      ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + (3 * finrank ℚ F + 1) + 1
  nc : finrank ℚ F * (StatementData.ht X - (3 * finrank ℚ F + 1)) ≤ logNorm2 R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F
  radius2 : idealLogRadical (Ideal.span {R.a}) + idealLogRadical (Ideal.span {R.c - R.a}) +
          idealLogRadical (Ideal.span {R.c}) ≤ finrank ℚ F * StatementData.logarithmicRadical2 X + 3 * (finrank ℚ F *
              ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F)
  alphaProduct : factorizationBounds r R.lowerCoeffs R.hInPolar R.a
  betaProduct : factorizationBounds r R.ub R.nb (R.c - R.a)
  sc : factorizationBounds r R.factorsC R.nc R.c
  hBalanceA : balancingBounds r R.ζ R.α R.alphaProduct R.a
  hBalanceB : balancingBounds r R.ξ R.β R.betaProduct (R.c - R.a)
  hLogMUpper2 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) +
          bezoutConstant (finrank ℚ F) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F
  hHouseStart : ArithmeticCore.HeightElimination.logHouse R.s₀ ≤ finrank ℚ F *
      ArithmeticCore.HeightElimination.logHouse R.c + bezoutConstant (finrank ℚ F) *
      ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant
          F

end ArithBounds.NumberFieldReduction2
