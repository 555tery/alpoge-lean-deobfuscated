/- Reading edition
Defines integral factorization data, the associated polynomial variable assignment, and
propositions governing existence, relation vanishing, logarithmic house bounds and norm
estimates.
-/

import P.Arithmetic.A.AbcHeightStatementsAndReductions

noncomputable section
namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination MvPolynomial
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

structure AuxiliaryArithmeticData (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  hANorm2 : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  hCNorm2 : Fin (r ^ 2 + 1) → 𝓞 F
  hInPolar : ℤ
  nb : ℤ
  hNormHeight2 : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  toRatSubalgebra : ℤ
  hbStep : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  hARelation : (hInPolar : 𝓞 F) * a = (∏ j, hANorm2 j ^ ex r j) * a₂
  hIdentity5 : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  hCRelation : (hNormHeight2 : 𝓞 F) * c = (∏ j, hCNorm2 j ^ ex r j) * c₂
  eα : ζ * α = toRatSubalgebra
  eβ : ξ * β = hbStep
  hBezout3 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : hInPolar ≠ 0 ∧ nb ≠ 0 ∧ hNormHeight2 ≠ 0 ∧ toRatSubalgebra ≠ 0 ∧ hbStep ≠ 0 ∧ M₀ ≠ 0

namespace AuxiliaryArithmeticData
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxiliaryArithmeticData F r)
def M₁ : ℤ := R.toRatSubalgebra ^ r * R.hbStep ^ r * R.hInPolar * R.nb * R.hNormHeight2
def μ : ℤ := R.M₀ * R.M₁
def U : 𝓞 F := ∏ j, R.hANorm2 j ^ ex r j
def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
def W : 𝓞 F := ∏ j, R.hCNorm2 j ^ ex r j
def a₁ : 𝓞 F := R.ζ ^ r * (R.hbStep : 𝓞 F) ^ r * R.nb * R.hNormHeight2 * R.a₂
def b₁ : 𝓞 F := R.ξ ^ r * (R.toRatSubalgebra : 𝓞 F) ^ r * R.hInPolar * R.hNormHeight2 * R.b₂
def c₁ : 𝓞 F := (R.toRatSubalgebra : 𝓞 F) ^ r * (R.hbStep : 𝓞 F) ^ r * R.hInPolar * R.nb * R.c₂
def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
def t' : 𝓞 F := R.t₀ * R.b₁
def φ : 𝓞 F := (∏ j, R.hANorm2 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.hCNorm2 j ^ (ex r j - 1))
end AuxiliaryArithmeticData

def auxVarValues {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxiliaryArithmeticData F r) : AuxVar2 r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c,
      (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.hANorm2, R.ub, R.hCNorm2] vj.1 vj.2

def FactorProductHeightBounds {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * onePlusLogAbsDiscriminant F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → logHouse (∏ j, u j ^ k j) ≤ logHouse y + (r : ℝ) ^ 4 * onePlusLogAbsDiscriminant F) ∧
    (1 - 2 / (r : ℝ)) * logNorm2 y - logRadical (Ideal.span {y}) ≤ logNorm2 (∏ j, u j ^ (ex r j - 1))

def AuxiliaryElementHeightBounds {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * onePlusLogAbsDiscriminant F ∧ logHouse (y * ζ ^ r) ≤ logNorm2 y / finrank ℚ F + r * onePlusLogAbsDiscriminant F ∧
    logHouse α ≤ logHouse y / r + finrank ℚ F * onePlusLogAbsDiscriminant F

structure RelationDataBounds {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxiliaryArithmeticData F r) (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  quarterMin : logHouse R.c ≤ StatementData.ht X + onePlusLogAbsDiscriminant F
  hDistLe6 : logHouse R.a ≤ StatementData.ht X + onePlusLogAbsDiscriminant F + (3 * finrank ℚ F + 1)
  scaleK : logHouse (R.c - R.a) ≤ StatementData.ht X + onePlusLogAbsDiscriminant F + (3 * finrank ℚ F + 1) + 1
  hNormHeight2 : finrank ℚ F * (StatementData.ht X - (3 * finrank ℚ F + 1)) ≤ logNorm2 R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * onePlusLogAbsDiscriminant F
  radius2 : logRadical (Ideal.span {R.a}) + logRadical (Ideal.span {R.c - R.a}) + logRadical (Ideal.span {R.c}) ≤
    finrank ℚ F * StatementData.logarithmicRadical2 X + 3 * (finrank ℚ F * onePlusLogAbsDiscriminant F)
  toRatSubalgebra : FactorProductHeightBounds r R.hANorm2 R.hInPolar R.a
  hbStep : FactorProductHeightBounds r R.ub R.nb (R.c - R.a)
  sc : FactorProductHeightBounds r R.hCNorm2 R.hNormHeight2 R.c
  aBalance : AuxiliaryElementHeightBounds r R.ζ R.α R.toRatSubalgebra R.a
  cBalance2 : AuxiliaryElementHeightBounds r R.ξ R.β R.hbStep (R.c - R.a)
  hLogBound44 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) + cubicDegreeBound2 (finrank ℚ F) * onePlusLogAbsDiscriminant F
  hLogHouseLe7 : logHouse R.s₀ ≤ finrank ℚ F * logHouse R.c + cubicDegreeBound2 (finrank ℚ F) * onePlusLogAbsDiscriminant F

def BoundedRelationDataExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ X : F, X ≠ 0 → X ≠ 1 →
  (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) → ∃ R : AuxiliaryArithmeticData F r, RelationDataBounds R X

def RelationAssignmentVanishes : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : AuxiliaryArithmeticData F r) (i : Fin 7),
  aeval (auxVarValues R) (rel r i) = 0

def RelationAssignmentBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : AuxiliaryArithmeticData F r),
  RelationDataBounds R X → δ * StatementData.ht X - (7 * finrank ℚ F + 5) ≤ StatementData.ht X - StatementData.logarithmicRadical2 X →
  (auxParamThreshold (finrank ℚ F) r : ℝ) * onePlusLogAbsDiscriminant F ≤ StatementData.ht X →
  TranscendenceData (finrank ℚ F) r δ (StatementData.ht X) (auxParamThreshold (finrank ℚ F) r * onePlusLogAbsDiscriminant F) (auxVarValues R)

def AssignmentHouseBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (X : F) (R : AuxiliaryArithmeticData F r),
  RelationDataBounds R X → (auxParamThreshold (finrank ℚ F) r : ℝ) * onePlusLogAbsDiscriminant F ≤ StatementData.ht X →
  (∀ x, logHouse (auxVarValues R x) ≤ 10 * finrank ℚ F * StatementData.ht X) ∧
  (∀ x ∈ ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.a, AuxVar2.b, AuxVar2.c} : Set (AuxVar2 r)), logHouse (auxVarValues R x) ≤ StatementData.ht X + auxParamThreshold (finrank ℚ F) r * onePlusLogAbsDiscriminant F) ∧
  (logHouse (auxVarValues R AuxVar2.unitA) ≤ StatementData.ht X / r + auxParamThreshold (finrank ℚ F) r * onePlusLogAbsDiscriminant F ∧
    logHouse (auxVarValues R AuxVar2.unitB) ≤ StatementData.ht X / r + auxParamThreshold (finrank ℚ F) r * onePlusLogAbsDiscriminant F) ∧
  logHouse (auxVarValues R AuxVar2.m) ≤ auxParamThreshold (finrank ℚ F) r * onePlusLogAbsDiscriminant F

def AssignmentNormBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : AuxiliaryArithmeticData F r),
  RelationDataBounds R X → δ * StatementData.ht X - (7 * finrank ℚ F + 5) ≤ StatementData.ht X - StatementData.logarithmicRadical2 X →
  (auxParamThreshold (finrank ℚ F) r : ℝ) * onePlusLogAbsDiscriminant F ≤ StatementData.ht X →
  auxVarValues R AuxVar2.c ≠ 0 ∧ auxVarValues R AuxVar2.m ≠ 0 ∧
  finrank ℚ F * (StatementData.ht X - auxParamThreshold (finrank ℚ F) r * onePlusLogAbsDiscriminant F) ≤ integerLogHeight (Algebra.norm ℤ (auxVarValues R AuxVar2.c)) ∧
  finrank ℚ F * (logHouse (auxVarValues R AuxVar2.prodA) + logHouse (auxVarValues R AuxVar2.base_specialization) + StatementData.ht X * (δ - 6 / r) - auxParamThreshold (finrank ℚ F) r * onePlusLogAbsDiscriminant F) ≤
    integerLogHeight (Algebra.norm ℤ (auxVarValues R AuxVar2.energy)) ∧
  integerLogHeight (Algebra.norm ℤ (auxVarValues R AuxVar2.energy)) ≤ 10 * finrank ℚ F * StatementData.ht X

def RelationDataExistenceReduction : Prop := BoundedFractionRepresentation2 → RadicalHeightBound → Split2 → PowerTwistBound → BezoutRelationBound → BoundedRelationDataExistence
def AssignmentHouseBoundsReduction : Prop := LogHouseNormProperties → AssignmentHouseBounds
def AssignmentNormBoundsReduction : Prop := LogHouseNormProperties → AssignmentNormBounds

end ArithmeticCore.F
