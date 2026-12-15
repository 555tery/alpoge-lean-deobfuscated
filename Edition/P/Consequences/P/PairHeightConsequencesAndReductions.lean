/- Reading edition
Defines nondegenerate unit-equation height bounds, powerful-value and square-pattern
degeneracy statements, and a chain of implications reducing them to the pair height
conjecture via Jacobians, specialization and height estimates.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds
public import P.Consequences.N.NTermAbcApplications
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField Height IsDedekindDomain Real Module MvPolynomial StatementData

namespace Heights7

def NoVanishingSubsum3 {K : Type} [Field K] {n : ℕ} (x : Fin n → K) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, x i ≠ 0

def normalizedLogHeight2 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  logHeight (Fin.cons (α := fun _ => F) 1 x) / finrank ℚ F

def conductorHeight {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ i, v.valuation F (x i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def UnitEquationHeightBound2 (n d : ℕ) (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, ∑ i, x i = 1 →
    NoVanishingSubsum3 x → normalizedLogHeight2 x ≤ κ * conductorHeight x + A * (1 + log |(discr F : ℝ)|)

def IsGenericLineFamily {q : ℕ} (l : Fin q → Fin 3 → ℤ) : Prop :=
  (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) ∧
    ∀ s : Finset (Fin q), s.card = 4 → ∀ y : Fin 3 → ℤ, (∀ i ∈ s, l i ⬝ᵥ y = 0) → y = 0

end Heights7

open Heights7

def UnitEquationHeightConjecture : Prop := ∀ n d : ℕ, ∃ κ A : ℝ, UnitEquationHeightBound2 n d κ A

def PowerfulLinearFormsDegenerate : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 7 ≤ q → IsGenericLineFamily l →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, IsPowerful (l i ⬝ᵥ x)) → eval x G = 0

def PerfectCuboidSquaresDegenerate : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, IsSquare (a ^ 2 + b ^ 2) → IsSquare (b ^ 2 + c ^ 2) → IsSquare (a ^ 2 + c ^ 2) →
      IsSquare (a ^ 2 + b ^ 2 + c ^ 2) → eval ![a ^ 2, b ^ 2, c ^ 2] G = 0

def SquareGridValuesDegenerate : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, (∀ i j : ℤ, |i| ≤ 1 → |j| ≤ 1 → IsSquare (c + i * a + j * b)) → eval ![a, b, c] G = 0

def PairHeightImpliesUnitEquation : Prop := PairHeightConjecture → UnitEquationHeightConjecture

def PairHeightImpliesPowerfulDegenerate : Prop := PairHeightConjecture → PowerfulLinearFormsDegenerate

def PairHeightImpliesCuboidDegenerate : Prop := PairHeightConjecture → PerfectCuboidSquaresDegenerate

def PairHeightImpliesSquareGrid : Prop := PairHeightConjecture → SquareGridValuesDegenerate

namespace Heights7

def IsUnitEquationIdeal {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) : Prop :=
  P.IsPrime ∧ (∑ i, X i - 1) ∈ P ∧ ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, X i ∉ P

def IsZeroOfIdeal {K : Type} [Field K] [CharZero K] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ))
    (x : Fin n → K) : Prop :=
  ∀ p ∈ P, aeval x p = 0

def IdealHeightBound {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (H : MvPolynomial (Fin n) ℚ) (d : ℕ)
    (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, IsZeroOfIdeal P x →
    NoVanishingSubsum3 x → aeval x H ≠ 0 → normalizedLogHeight2 x ≤ κ * conductorHeight x + A * (1 + log |(discr F : ℝ)|)

def logWronskian2 {K : Type} [Field K] [CharZero K] {r : ℕ} (shiftDerivation : Basis (Fin r) K (Derivation ℚ K K))
    (u : Fin r → K) : K :=
  (Matrix.of fun i j => shiftDerivation j (u i) / u i).det

def IsGenericPairModel {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n) :
    Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = Fin.cons (α := fun _ => Q.K) 1 E ∧
    RingHom.ker (aeval E : MvPolynomial (Fin n) ℚ →ₐ[ℚ] Q.K) = P ∧ ∀ j, Q.g j = ∏ i, X i

def ExistsGenericPairModel : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsUnitEquationIdeal P →
    ∃ (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n), IsGenericPairModel P Q E hM

def LogJacobianIsLogForm : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsUnitEquationIdeal P → IsGenericPairModel P Q E hM → ∀ I : Fin Q.n → Fin n, Q.IsLogForm2 1 0 (Q.logJacobian2 (E ∘ I))

def TruncCountEqSupportHeight : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsGenericPairModel P Q E hM → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), (∀ i, x i ≠ 0) →
      Q.truncCount2 (Fin.cons (α := fun _ => F) 1 x ∘ Fin.cast (congrArg (· + 1) hM)) = conductorHeight x

def ExistsSpecializationAwayFromH : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsGenericPairModel P Q E hM → ∀ (N : ℕ) (f : Fin N → Q.K) (U : Q.SpecializationModel f),
      ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
        IsZeroOfIdeal P x → aeval x H ≠ 0 → ∃ φ : U.A →ₐ[ℚ] F,
          ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.mapped_mem_singleton_field _⟩ = Fin.cons (α := fun _ => F) 1 x i

def JacobianHeightBound : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsUnitEquationIdeal P → IsGenericPairModel P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (GeneralTypeSubfieldExists : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (GeneralTypeSubfieldExists I) = Q.logJacobian2 (E ∘ I) * aeval E G ^ e) →
      ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ (H : MvPolynomial (Fin n) ℚ) (C : ℝ), H ∉ P ∧
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, IsZeroOfIdeal P x →
          NoVanishingSubsum3 x → aeval x H ≠ 0 →
            logHeight (fun I => aeval x (GeneralTypeSubfieldExists I)) / d ≤
              conductorHeight x + ε * normalizedLogHeight2 x + C * (1 + log |(discr F : ℝ)|)

def PairHeightImpliesJacobianBound : Prop :=
  PairHeightConjecture → LogJacobianIsLogForm → TruncCountEqSupportHeight → ExistsSpecializationAwayFromH → JacobianHeightBound

def ExistsDerivationKillingSubfield : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Set K), s.Finite → IntermediateField.adjoin ℚ s = ⊤ →
    ∀ E : IntermediateField ℚ K, ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ y ∈ E, D y = 0

def PowerSumVanishingSplitsClasses : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (w x : Fin n → K), (∀ m : ℕ, 1 ≤ m → ∑ j, w j ^ m * x j = 0) →
    ∀ c : K, c ≠ 0 → ∑ j, Set.indicator {j | w j = c} x j = 0

def JacobianRatiosAlgebraic : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n r : ℕ) (x : Fin n → K) (shiftDerivation : Basis (Fin r) K (Derivation ℚ K K)),
    ∑ i, x i = 1 → NoVanishingSubsum3 x → IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ
        {y | ∃ I J : Fin r → Fin n, logWronskian2 shiftDerivation (x ∘ J) ≠ 0 ∧ y = logWronskian2 shiftDerivation (x ∘ I) / logWronskian2 shiftDerivation (x ∘ J)}) K

def DerivationFactsImplyJacobianRatios : Prop := ExistsDerivationKillingSubfield → PowerSumVanishingSplitsClasses → JacobianRatiosAlgebraic

def CommonDenominatorExists2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (E : Fin n → K) (ι : Type) [Fintype ι] (f : ι → K),
    IntermediateField.adjoin ℚ (Set.range E) = ⊤ → ∃ (G : MvPolynomial (Fin n) ℚ) (GeneralTypeSubfieldExists : ι → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 ∧ ∀ i, aeval E (GeneralTypeSubfieldExists i) = f i * aeval E G

def CoordinatesAlgebraicOverJacobians : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsGenericPairModel P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (GeneralTypeSubfieldExists : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (GeneralTypeSubfieldExists I) = Q.logJacobian2 (E ∘ I) * aeval E G ^ e) →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ {y | ∃ I J : Fin Q.n → Fin n,
        Q.logJacobian2 (E ∘ J) ≠ 0 ∧ y = Q.logJacobian2 (E ∘ I) / Q.logJacobian2 (E ∘ J)}) Q.K →
      ∀ j, ∃ (m w : ℕ) (A : Fin (m + 1) → MvPolynomial (Fin Q.n → Fin n) ℤ), (∀ t, (A t).IsHomogeneous w) ∧
        aeval (fun I => aeval E (GeneralTypeSubfieldExists I)) (A (Fin.last m)) ≠ 0 ∧
        ∑ t, aeval (fun I => aeval E (GeneralTypeSubfieldExists I)) (A t) * E j ^ (t : ℕ) = 0

def RootHeightBound2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (e : ℕ) (a : Fin (e + 1) → F) (y : F), a (Fin.last e) ≠ 0 →
    ∑ t, a t * y ^ (t : ℕ) = 0 → logHeight₁ y ≤ logHeight a + finrank ℚ F * log 2

def HomogeneousImageHeightBound : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : ℕ) (A : κ → MvPolynomial ι ℤ), (∀ t, (A t).IsHomogeneous w) →
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : ι → F),
      logHeight (fun t => aeval z (A t)) ≤ w * logHeight z + finrank ℚ F * C

def HeightLeSumCoordinateHeights : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : Fin n → F),
    logHeight (Fin.cons (α := fun _ => F) 1 x) ≤ ∑ j, logHeight₁ (x j)

def IdealHeightBoundOffLocus : Prop :=
  ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsUnitEquationIdeal P →
    ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∃ κ A : ℝ, IdealHeightBound P H d κ A

def IngredientsImplyIdealHeightBound : Prop :=
  ExistsGenericPairModel → JacobianHeightBound → JacobianRatiosAlgebraic → CommonDenominatorExists2 → CoordinatesAlgebraicOverJacobians →
    RootHeightBound2 → HomogeneousImageHeightBound → HeightLeSumCoordinateHeights → IdealHeightBoundOffLocus

def RemoveExceptionalLocus : Prop :=
  IdealHeightBoundOffLocus → ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsUnitEquationIdeal P →
    ∃ κ A : ℝ, IdealHeightBound P 1 d κ A

def IdealBoundsImplyUnitEquation : Prop :=
  (∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsUnitEquationIdeal P → ∃ κ A : ℝ, IdealHeightBound P 1 d κ A) →
    UnitEquationHeightConjecture

def UnitEquationImpliesAbc : Prop := UnitEquationHeightConjecture → NTermAbcConjecture

def tripleMinorProduct {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) (t : Fin q × Fin q × Fin q) : ℤ :=
  (Matrix.of ![l t.1, l t.2.1, l t.2.2]).det * ∏ m ∈ Finset.univ \ {t.1, t.2.1, t.2.2}, l m ⬝ᵥ x

def tripleMinorHeight {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) : ℝ :=
  logHeight (fun t => (tripleMinorProduct l x t : ℚ))

def logMaxAbs {ι : Type} [Fintype ι] (x : ι → ℤ) : ℝ := log (Finset.univ.sup fun k => (x k).natAbs : ℕ)

def LinearFormRadicalBound : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), (∀ i, l i ≠ 0) → (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → eval x G ≠ 0 →
        tripleMinorHeight l x ≤ log (abcRadical (∏ i, l i ⬝ᵥ x).natAbs) + ε * logMaxAbs x + C

def PairHeightImpliesRadicalBound : Prop := PairHeightConjecture → LinearFormRadicalBound

def IntegerVectorHeightFormula : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → ℤ), v ≠ 0 →
    logHeight (fun t => (v t : ℚ)) = logMaxAbs v - log ((Finset.univ.gcd v : ℤ) : ℝ)

def PowerfulRadicalGcdBound : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → IsGenericLineFamily l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → (∀ i, IsPowerful (l i ⬝ᵥ x)) →
      log (abcRadical (∏ i, l i ⬝ᵥ x).natAbs) + log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| - log ((Finset.univ.gcd (tripleMinorProduct l x) : ℤ) : ℝ)

def TripleMinorSizeLowerBound : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → IsGenericLineFamily l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) →
      ((q : ℝ) / 2 - 3) * logMaxAbs x - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        logMaxAbs (tripleMinorProduct l x) - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)|

def RadicalBoundsImplyPowerful : Prop :=
  LinearFormRadicalBound → IntegerVectorHeightFormula → PowerfulRadicalGcdBound → TripleMinorSizeLowerBound → PowerfulLinearFormsDegenerate

def PowerfulImpliesCuboid : Prop := PowerfulLinearFormsDegenerate → PerfectCuboidSquaresDegenerate

def PowerfulImpliesSquareGrid : Prop := PowerfulLinearFormsDegenerate → SquareGridValuesDegenerate

end Heights7

end ArithmeticResults
