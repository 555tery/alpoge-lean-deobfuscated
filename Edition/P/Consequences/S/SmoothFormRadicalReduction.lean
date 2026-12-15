/- Reading edition
Defines a generic projective pair for a homogeneous form and formulates the geometric and
arithmetic steps connecting pair heights to radical bounds and exceptional loci for unit
values.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

noncomputable section

namespace ArithmeticResults.DiscriminantIdealSquareCriterion

open StatementData MvPolynomial

def RationalFunctionField2 (m : ℕ) : Type := FractionRing (MvPolynomial (Fin m) ℚ)

instance (m : ℕ) : Field (RationalFunctionField2 m) := inferInstanceAs (Field (FractionRing _))

instance (m : ℕ) : Algebra (MvPolynomial (Fin m) ℚ) (RationalFunctionField2 m) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance (m : ℕ) : IsFractionRing (MvPolynomial (Fin m) ℚ) (RationalFunctionField2 m) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance (m : ℕ) : CharZero (RationalFunctionField2 m) :=
  (RingHom.charZero_iff (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (RationalFunctionField2 m))).1
    inferInstance

def genericCoordinates2 (m : ℕ) : Fin (m + 1) → RationalFunctionField2 m :=
  Fin.cons 1 fun i => algebraMap (MvPolynomial (Fin m) ℚ) (RationalFunctionField2 m) (X i)

def HasOnlyTrivialSingularity {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ x : Fin n → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i F) = 0) → x = 0

theorem genericCoordinates_ne_zero (m : ℕ) (b : Fin (m + 1)) : genericCoordinates2 m b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [genericCoordinates2]
  · simp only [genericCoordinates2, Fin.cons_succ, ne_eq]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact X_ne_zero i

def hypersurfacePair (m N : ℕ)
    (shiftDerivation : Module.Basis (Fin m) (RationalFunctionField2 m) (Derivation ℚ (RationalFunctionField2 m) (RationalFunctionField2 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (genericCoordinates2 m)) = ⊤)
    (hProp : aeval (genericCoordinates2 m) F ≠ 0) : Pair where
  K := RationalFunctionField2 m
  M := m
  x := genericCoordinates2 m
  x_zero := rfl
  x_ne := genericCoordinates_ne_zero m
  auxProof := hadj
  n := m
  shiftDerivation := shiftDerivation
  r := 1
  g := fun _ => F
  deg := fun _ => N
  homogeneous := fun _ => hF
  proper := ⟨0, hProp⟩

def coordinateQuotient (m e : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ) (i : Fin (m + 1)) :
    RationalFunctionField2 m :=
  genericCoordinates2 m i ^ e / aeval (genericCoordinates2 m) F

def chartEval (P : Pair) (b : Fin (P.M + 1)) (G : MvPolynomial (Fin (P.M + 1)) ℤ) : P.chart2 b :=
  aeval (fun i => (⟨P.x i / P.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : P.chart2 b)) G

def SmoothFormRadicalBound : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → HasOnlyTrivialSingularity F →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∃ c > (0 : ℝ), ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 → eval x G ≠ 0 →
        c * ((⨆ i, |x i| : ℤ) : ℝ) ^ ((N : ℝ) - n - ε) ≤ (abcRadical (eval x F).natAbs : ℝ)

def PrimitiveUnitValueExceptionalLocus : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → HasOnlyTrivialSingularity F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def PairHeightToSmoothFormRadical : Prop := PairHeightConjecture → SmoothFormRadicalBound

def PairHeightToPrimitiveUnitLocus : Prop := PairHeightConjecture → PrimitiveUnitValueExceptionalLocus

def CoordinateDerivationBasis : Prop :=
  ∀ m : ℕ, ∃ shiftDerivation : Module.Basis (Fin m) (RationalFunctionField2 m)
      (Derivation ℚ (RationalFunctionField2 m) (RationalFunctionField2 m)),
    ∀ i j : Fin m, shiftDerivation j (genericCoordinates2 m i.succ) = if i = j then 1 else 0

def GenericCoordinatesGenerateField : Prop :=
  ∀ m : ℕ, IntermediateField.adjoin ℚ (Set.range (genericCoordinates2 m)) = ⊤

def HomogeneousGenericEvalNonzero : Prop :=
  ∀ (m N : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ), F.IsHomogeneous N → F ≠ 0 →
    aeval (genericCoordinates2 m) F ≠ 0

def ChartJacobianDeterminant : Prop :=
  ∀ (m : ℕ) (shiftDerivation : Module.Basis (Fin m) (RationalFunctionField2 m)
      (Derivation ℚ (RationalFunctionField2 m) (RationalFunctionField2 m))),
    (∀ i j : Fin m, shiftDerivation j (genericCoordinates2 m i.succ) = if i = j then 1 else 0) → ∀ b : Fin (m + 1),
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (Matrix.of fun l k => shiftDerivation k (genericCoordinates2 m (b.succAbove l) / genericCoordinates2 m b)).det =
          s * (genericCoordinates2 m b)⁻¹ ^ (m + 1)

def LogDerivativeDeterminantFormula : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (m : ℕ) (D : Fin m → Derivation ℚ K K) (t : Fin m → K)
    (P : Fin m → MvPolynomial (Fin m) ℚ), (∀ i, aeval t (P i) ≠ 0) →
      (Matrix.of fun i k => D k (aeval t (P i)) / aeval t (P i)).det =
        aeval t (Matrix.of fun i l => pderiv l (P i)).det *
          (Matrix.of fun l k => D k (t l)).det / ∏ i, aeval t (P i)

def SmoothChartPartialNonvanishing : Prop :=
  ∀ (m N : ℕ) (shiftDerivation : Module.Basis (Fin m) (RationalFunctionField2 m)
      (Derivation ℚ (RationalFunctionField2 m) (RationalFunctionField2 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (genericCoordinates2 m)) = ⊤)
    (hProp : aeval (genericCoordinates2 m) F ≠ 0), HasOnlyTrivialSingularity F →
    ∀ (b : Fin (m + 1)) (q : PrimeSpectrum ((hypersurfacePair m N shiftDerivation F hF hadj hProp).chart2 b)),
      chartEval _ b F ∈ q.asIdeal →
        ∃ l : Fin m, chartEval _ b (pderiv (b.succAbove l) F) ∉ q.asIdeal

def CoordinateQuotientsAreLogForms : Prop :=
  ∀ (m N : ℕ) (shiftDerivation : Module.Basis (Fin m) (RationalFunctionField2 m)
      (Derivation ℚ (RationalFunctionField2 m) (RationalFunctionField2 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (genericCoordinates2 m)) = ⊤)
    (hProp : aeval (genericCoordinates2 m) F ≠ 0),
    (∀ i j : Fin m, shiftDerivation j (genericCoordinates2 m i.succ) = if i = j then 1 else 0) → HasOnlyTrivialSingularity F →
      m + 1 ≤ N → ∀ i : Fin (m + 1),
        (hypersurfacePair m N shiftDerivation F hF hadj hProp).IsLogForm2 1 0 (coordinateQuotient m (N - (m + 1)) F i)

def JacobianToCoordinateLogForms : Prop :=
  ChartJacobianDeterminant → LogDerivativeDeterminantFormula → SmoothChartPartialNonvanishing → CoordinateQuotientsAreLogForms

def GenericSubalgebraSpecialisation : Prop :=
  ∀ (m : ℕ) (A : Subalgebra ℚ (RationalFunctionField2 m)), A.FG →
    ∃ (G : MvPolynomial (Fin (m + 1)) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ y : Fin (m + 1) → ℤ, eval y G ≠ 0 → y 0 ≠ 0 ∧ ∃ φ : A →ₐ[ℚ] ℚ,
        ∀ (i : Fin m) (h : genericCoordinates2 m i.succ ∈ A), φ ⟨_, h⟩ = (y i.succ : ℚ) / y 0

def TruncCountEqualsLogRadical : Prop :=
  ∀ (m N : ℕ) (shiftDerivation : Module.Basis (Fin m) (RationalFunctionField2 m)
      (Derivation ℚ (RationalFunctionField2 m) (RationalFunctionField2 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (genericCoordinates2 m)) = ⊤)
    (hProp : aeval (genericCoordinates2 m) F ≠ 0) (y : Fin (m + 1) → ℤ),
    Finset.univ.gcd y = 1 → y 0 ≠ 0 → eval y F ≠ 0 →
      (hypersurfacePair m N shiftDerivation F hF hadj hProp).truncCount2 (F := ℚ)
          (fun i => (y i : ℚ) / y 0) = Real.log (abcRadical (eval y F).natAbs)

def PrimitivePowerHeightFormula : Prop :=
  ∀ (n e : ℕ) (y : Fin (n + 1) → ℤ) (s : ℚ), Finset.univ.gcd y = 1 → y 0 ≠ 0 → s ≠ 0 →
    Height.logHeight (fun i => ((y i : ℚ) / y 0) ^ e * s) = e * Real.log ((⨆ i, |y i| : ℤ) : ℝ)

def SmoothFormRadicalAssembly : Prop :=
  PairHeightConjecture → CoordinateDerivationBasis → GenericCoordinatesGenerateField → HomogeneousGenericEvalNonzero →
    CoordinateQuotientsAreLogForms → GenericSubalgebraSpecialisation → TruncCountEqualsLogRadical → PrimitivePowerHeightFormula →
      SmoothFormRadicalBound

def RadicalToPrimitiveUnitLocus : Prop := SmoothFormRadicalBound → PrimitiveUnitValueExceptionalLocus

end ArithmeticResults.DiscriminantIdealSquareCriterion
