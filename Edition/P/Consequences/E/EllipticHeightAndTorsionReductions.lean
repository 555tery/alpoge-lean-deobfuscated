/- Reading edition
Combines conditional determinant, local reduction, and height estimates to derive
canonical height lower bounds, uniform torsion bounds, and rank-dependent integral point
bounds from a weighted radical hypothesis.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements
public import P.Consequences.U.UniformAbcDiophantineConsequences

@[expose] public section

namespace ArithmeticResults

open StatementData Real Filter Topology WeierstrassCurve

def shortWeierstrassCurve (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def shortDiscriminantFactor (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

noncomputable def shortCurveHeight (A B : ℤ) : ℝ :=
  Real.log (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2)

abbrev ShortCurvePoint (A B : ℤ) : Type := (shortWeierstrassCurve A B).toAffine.Point

noncomputable def canonicalHeight4 {A B : ℤ} (P : ShortCurvePoint A B) : ℝ :=
  limUnder atTop (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m)

def hasIntegralX {A B : ℤ} : ShortCurvePoint A B → Prop
  | .zero => False
  | .some x _ _ => ∃ n : ℤ, x = n

def CanonicalHeightLowerBound2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
    ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P → c * shortCurveHeight A B ≤ canonicalHeight4 P

def DiscriminantHeightLowerBound2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
    ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(shortDiscriminantFactor A B : ℝ)| ≤ canonicalHeight4 P

def UniformTorsionOrderBound : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ P : ShortCurvePoint A B, IsOfFinAddOrder P →
    addOrderOf P ≤ N

def UniformTorsionCardBound : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ s : Finset (ShortCurvePoint A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def IntegralPointRankBound : Prop :=
  ∃ C : ℕ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
    ∀ G : AddSubgroup (ShortCurvePoint A B), G.FG → ∀ s : Finset (ShortCurvePoint A B),
      (∀ P ∈ s, P ∈ G ∧ hasIntegralX P) → s.card ≤ C ^ (1 + Module.finrank ℤ G)

def RadicalToCanonicalHeightBound : Prop := PrimitiveWeightedRadicalBound → CanonicalHeightLowerBound2

def RadicalToDiscriminantHeightBound : Prop := PrimitiveWeightedRadicalBound → DiscriminantHeightLowerBound2

def RadicalToTorsionOrderBound : Prop := PrimitiveWeightedRadicalBound → UniformTorsionOrderBound

def RadicalToTorsionCardBound : Prop := PrimitiveWeightedRadicalBound → UniformTorsionCardBound

def RadicalAndHeightToIntegralCount : Prop := PrimitiveWeightedRadicalBound → IntegralEllipticPointBound → IntegralPointRankBound

def CanonicalHeightConvergence : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ P : ShortCurvePoint A B,
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (canonicalHeight4 P))

def CanonicalHeightQuadraticity : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ (P : ShortCurvePoint A B) (n : ℤ),
    canonicalHeight4 (n • P) = (n : ℝ) ^ 2 * canonicalHeight4 P

def CanonicalHeightParallelogram : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ P Q : ShortCurvePoint A B,
    canonicalHeight4 (P + Q) + canonicalHeight4 (P - Q) = 2 * canonicalHeight4 P + 2 * canonicalHeight4 Q

def CanonicalNaiveHeightComparison : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ P : ShortCurvePoint A B,
    |canonicalHeight4 P - P.naiveHeight| ≤ C * shortCurveHeight A B

def CanonicalHeightZeroIffTorsion : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ P : ShortCurvePoint A B, canonicalHeight4 P = 0 ↔ IsOfFinAddOrder P

def CanonicalHeightProperties3 : Prop :=
  CanonicalHeightConvergence ∧ CanonicalHeightQuadraticity ∧ CanonicalHeightParallelogram ∧ CanonicalHeightZeroIffTorsion

def duplicationForms {R : Type} [CommRing R] (A B : ℤ) (v : Fin 2 → R) : Fin 2 → R :=
  ![v 0 ^ 4 - 2 * A * v 0 ^ 2 * v 1 ^ 2 - 8 * B * v 0 * v 1 ^ 3 + A ^ 2 * v 1 ^ 4,
    4 * v 1 * (v 0 ^ 3 + A * v 0 * v 1 ^ 2 + B * v 1 ^ 3)]

def DuplicationXRepFormula : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ P : ShortCurvePoint A B,
    ∃ t : ℚ, t ≠ 0 ∧ (2 • P).xRep = t • duplicationForms A B P.xRep

def DuplicationGcdDivisibility : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ a b : ℤ, IsCoprime a b →
    (Int.gcd (duplicationForms A B ![a, b] 0) (duplicationForms A B ![a, b] 1) : ℤ) ∣ 4 * shortDiscriminantFactor A B

def DuplicationLogNormBound : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖duplicationForms A B v‖ - 4 * Real.log ‖v‖| ≤ C * shortCurveHeight A B

noncomputable def iteratedDuplicationForms (A B : ℤ) : ℕ → Fin 2 → MvPolynomial (Fin 2) ℤ
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 1]
  | i + 1 => duplicationForms A B (iteratedDuplicationForms A B i)

noncomputable def duplicationMonomialProduct (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin j, iteratedDuplicationForms A B i 0 ^ (a i : ℕ) * iteratedDuplicationForms A B i 1 ^ (3 - (a i : ℕ))

def DuplicationProductsIndependent : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ j : ℕ,
    LinearIndependent ℚ (fun a : Fin j → Fin 4 => MvPolynomial.map (Int.castRingHom ℚ) (duplicationMonomialProduct A B j a))

noncomputable def duplicationEvaluationMatrix (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ :=
  Matrix.of fun a b => MvPolynomial.eval (v b) (duplicationMonomialProduct A B j a)

def DuplicationDeterminantNonzero : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    (∀ b, v b ≠ 0) → (∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1) →
      (duplicationEvaluationMatrix A B j v).det ≠ 0

def IndependenceToNonzeroDeterminant : Prop := DuplicationProductsIndependent → DuplicationDeterminantNonzero

def isPadicallyIntegral (p : ℕ) (q : ℚ) : Prop := 0 ≤ padicValRat p q

def vanishesModuloPrime (p : ℕ) (q : ℚ) : Prop := q = 0 ∨ 0 < padicValRat p q

def hasSingularReduction {A B : ℤ} (p : ℕ) : ShortCurvePoint A B → Prop
  | .zero => False
  | .some x y _ => isPadicallyIntegral p x ∧ vanishesModuloPrime p y ∧ vanishesModuloPrime p (3 * x ^ 2 + A)

def BadPrimeDeterminantDivisibility : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ shortDiscriminantFactor A B →
    ∀ (j : ℕ), 1 ≤ j → ∀ v : (Fin j → Fin 4) → Fin 2 → ℤ,
      (p : ℤ) ^ (4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2) ∣ (duplicationEvaluationMatrix A B j v).det

def NonsingularDuplicationGcdUnit : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P : ShortCurvePoint A B,
    ¬ hasSingularReduction p P → ∀ a b : ℤ, IsCoprime a b → (∃ t : ℚ, ![(a : ℚ), b] = t • P.xRep) →
      ¬ (p : ℤ) ∣ (Int.gcd (duplicationForms A B ![a, b] 0) (duplicationForms A B ![a, b] 1) : ℤ)

def DeterminantHeightInequality : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → ShortCurvePoint A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b => (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ shortDiscriminantFactor A B ∧
          ∀ b (i : ℕ), ¬ hasSingularReduction p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, canonicalHeight4 (P b) + C * 4 ^ j * j * shortCurveHeight A B

def DeterminantHeightReduction : Prop :=
  CanonicalHeightConvergence → DuplicationXRepFormula → DuplicationGcdDivisibility → DuplicationLogNormBound →
      DuplicationDeterminantNonzero →
    BadPrimeDeterminantDivisibility → NonsingularDuplicationGcdUnit → DeterminantHeightInequality

def NonsingularReductionClosedUnderSub : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P Q : ShortCurvePoint A B,
    ¬ hasSingularReduction p P → ¬ hasSingularReduction p Q → ¬ hasSingularReduction p (P - Q)

def FactorialMultipleNonsingular : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ shortDiscriminantFactor A B →
    ¬ (p : ℤ) ∣ A → ∀ P : ShortCurvePoint A B,
      ¬ hasSingularReduction p ((padicValInt p (shortDiscriminantFactor A B) + 2).factorial • P)

def TwelveMultipleNonsingular : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ shortDiscriminantFactor A B →
    (p : ℤ) ∣ A → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B) → ∀ P : ShortCurvePoint A B,
      ¬ hasSingularReduction p (12 • P)

def boundedValuationBadPrimes (A B : ℤ) : Finset ℕ :=
  (shortDiscriminantFactor A B).natAbs.primeFactors.filter fun p => 5 ≤ p ∧ padicValInt p (shortDiscriminantFactor A B) ≤ 56

def BadPrimeLogSumLowerBound : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
    shortCurveHeight A B / 20 - C ≤ ∑ p ∈ boundedValuationBadPrimes A B, Real.log p

def RadicalToBadPrimeLogSum : Prop := PrimitiveWeightedRadicalBound → BadPrimeLogSumLowerBound

def LargeCurveCanonicalHeightBound : Prop :=
  ∃ c J₀ : ℝ, 0 < c ∧ ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B → J₀ ≤ shortCurveHeight A B →
    ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P → c * shortCurveHeight A B ≤ canonicalHeight4 P

def LargeCurveHeightReduction : Prop :=
  CanonicalHeightQuadraticity → DeterminantHeightInequality → NonsingularReductionClosedUnderSub →
      FactorialMultipleNonsingular → TwelveMultipleNonsingular →
    BadPrimeLogSumLowerBound → LargeCurveCanonicalHeightBound

def ExtendLargeCurveHeightBound : Prop :=
  CanonicalNaiveHeightComparison → CanonicalHeightZeroIffTorsion → LargeCurveCanonicalHeightBound → CanonicalHeightLowerBound2

def CurveToDiscriminantHeightBound : Prop := CanonicalHeightLowerBound2 → DiscriminantHeightLowerBound2

def PrimitiveTorsionOrderBound : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
    ∀ P : ShortCurvePoint A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def PrimitiveTorsionOrderReduction : Prop :=
  CanonicalHeightZeroIffTorsion → DeterminantHeightInequality → NonsingularReductionClosedUnderSub →
      FactorialMultipleNonsingular → TwelveMultipleNonsingular →
    BadPrimeLogSumLowerBound → CanonicalNaiveHeightComparison → PrimitiveTorsionOrderBound

def ScalingPointEquivalence : Prop :=
  ∀ A B u : ℤ, u ≠ 0 → shortDiscriminantFactor A B ≠ 0 →
    Nonempty (ShortCurvePoint A B ≃+ ShortCurvePoint (u ^ 4 * A) (u ^ 6 * B))

def PrimitiveScalingDecomposition2 : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∃ A' B' u : ℤ, u ≠ 0 ∧ IsFourthSixthPrimitive A' B' ∧
    A = u ^ 4 * A' ∧ B = u ^ 6 * B'

def PrimitiveToGeneralTorsionOrder : Prop :=
  ScalingPointEquivalence → PrimitiveScalingDecomposition2 → PrimitiveTorsionOrderBound → UniformTorsionOrderBound

def TorsionOrderToCardinality : Prop :=
  DuplicationXRepFormula → UniformTorsionOrderBound → UniformTorsionCardBound

def IntegralPointRankReduction : Prop :=
  IntegralEllipticPointBound → CanonicalHeightLowerBound2 → CanonicalNaiveHeightComparison →
      CanonicalHeightParallelogram → CanonicalHeightQuadraticity →
    UniformTorsionCardBound → IntegralPointRankBound

theorem assemble_determinant_height_bound (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula) (hC :
    DuplicationGcdDivisibility)
    (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (hBoundD : IndependenceToNonzeroDeterminant)
    (hDLower : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hPowLe16 :
        DeterminantHeightReduction) : DeterminantHeightInequality :=
  hPowLe16 hH.1 hF hC hA (hBoundD hI) hDLower hN

theorem assemble_radical_to_canonical_height (hH : CanonicalHeightProperties3) (hComparison13 :
    CanonicalNaiveHeightComparison) (hEstimate50 : DeterminantHeightInequality)
    (hLBound : NonsingularReductionClosedUnderSub) (hLBound2 : FactorialMultipleNonsingular) (hL2 : TwelveMultipleNonsingular)
    (hS : RadicalToBadPrimeLogSum) (hE : LargeCurveHeightReduction) (hEPrime : ExtendLargeCurveHeightBound) :
    RadicalToCanonicalHeightBound :=
  fun hApproxOf => hEPrime hComparison13 hH.2.2.2 (hE hH.2.1 hEstimate50 hLBound hLBound2 hL2 (hS hApproxOf))

theorem radical_to_discriminant_height (hL : RadicalToCanonicalHeightBound) (hD : CurveToDiscriminantHeightBound) :
    RadicalToDiscriminantHeightBound :=
  fun hApproxOf => hD (hL hApproxOf)

theorem assemble_radical_to_torsion_order (hH : CanonicalHeightProperties3) (hComparison13 : CanonicalNaiveHeightComparison)
    (hEstimate50 : DeterminantHeightInequality) (hLBound : NonsingularReductionClosedUnderSub) (hLBound2 : FactorialMultipleNonsingular)
    (hL2 : TwelveMultipleNonsingular) (hS : RadicalToBadPrimeLogSum) (hT : PrimitiveTorsionOrderReduction)
    (hScale2 : ScalingPointEquivalence) (hReduced : PrimitiveScalingDecomposition2) (projectiveStar : PrimitiveToGeneralTorsionOrder) :
    RadicalToTorsionOrderBound :=
  fun hApproxOf => projectiveStar hScale2 hReduced (hT hH.2.2.2 hEstimate50 hLBound hLBound2 hL2 (hS hApproxOf) hComparison13)

theorem radical_to_torsion_cardinality (hO : RadicalToTorsionOrderBound) (hF : DuplicationXRepFormula)
    (hC : TorsionOrderToCardinality) : RadicalToTorsionCardBound :=
  fun hApproxOf => hC hF (hO hApproxOf)

theorem assemble_integral_point_rank_bound (hH : CanonicalHeightProperties3) (hComparison13 : CanonicalNaiveHeightComparison)
    (hL : RadicalToCanonicalHeightBound) (hT : RadicalToTorsionCardBound) (hI : IntegralPointRankReduction) :
    RadicalAndHeightToIntegralCount :=
  fun hApproxOf hHL => hI hHL (hL hApproxOf) hComparison13 hH.2.2.1 hH.2.1 (hT hApproxOf)

end ArithmeticResults
