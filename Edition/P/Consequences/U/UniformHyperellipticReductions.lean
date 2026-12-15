/- Reading edition
Defines superelliptic point sets, height and place-counting functionals for root
configurations, and states the reduction chain from sharp height conjectures to uniform
bounds on rational points of hyperelliptic curves.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds
public import P.Arithmetic.U.UniformPreperiodicPointBounds

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField Height IsDedekindDomain Real Module MvPolynomial StatementData

def superellipticPoints {F : Type} [Field F] (m : ℕ) (f : Polynomial F) : Set (F × F) :=
  {p | p.2 ^ m = f.eval p.1}

def UniformHyperellipticBound : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (superellipticPoints 2 f).encard ≤ B

def SplitHyperellipticBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∀ n : ℕ, 5 ≤ n → ∃ B : ℕ, ∀ f : Polynomial F, f.natDegree = n →
    Squarefree f → Multiset.card f.roots = n → (superellipticPoints 2 f).encard ≤ B

def UniformSuperellipticBound : Prop :=
  ∀ m n : ℕ, 2 ≤ m → (∃ N : ℕ, (N = n ∨ N = n + 1) ∧ m ∣ N ∧ N + 2 * m < m * N) → ∀ d : ℕ, ∃ B : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (superellipticPoints m f).encard ≤ B

def IntegralPointsBound : Prop :=
  ∃ B : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∃ k : ℕ, Int.gcd a b ∣ 6 ^ k) →
    {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b}.encard ≤ B

def SharpBoundImpliesUniform : Prop := SharpDiscriminantPairHeightBound → UniformHyperellipticBound

def PairBoundImpliesSplit : Prop := PairHeightConjecture → SplitHyperellipticBound

def SharpBoundImpliesSuperelliptic : Prop := SharpDiscriminantPairHeightBound → UniformSuperellipticBound

def SharpBoundImpliesIntegral : Prop := SharpDiscriminantPairHeightBound → IntegralPointsBound

namespace QuadraticModelGenusFormula

section Defs

variable {L : Type} [Field L] [NumberField L]

def normalizedLogHeight {ι : Type} (v : ι → L) : ℝ := logHeight v / finrank ℚ L

def rootHeightSum {N : ℕ} (e : Fin N → L) : ℝ := ∑ a, ht (e a)

def rootProduct {N : ℕ} (e : Fin N → L) (x : L) : L := ∏ a, (x - e a)

def invDiffVector {N : ℕ} (e : Fin N → L) (x : L) : Fin N → L := fun a => (x - e a)⁻¹

def pairwiseDifferenceHeight {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  normalizedLogHeight fun p : Fin N × Fin N => invDiffVector e x p.1 - invDiffVector e x p.2

def DistinctNonzeroRoots {N : ℕ} (e : Fin N → L) : Prop := Function.Injective e ∧ ∀ a, e a ≠ 0

def IsGoodPlace {N : ℕ} (e : Fin N → L) (v : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ a, v.valuation L (e a) = 1 ∧ ∀ b, a ≠ b → v.valuation L (e a - e b) = 1

def goodPlaceCollisionSum {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : IsGoodPlace e v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def badPlaceSum {N : ℕ} (e : Fin N → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ¬ IsGoodPlace e v), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def squareValueSet {N : ℕ} (e : Fin N → L) : Set L := {x | (∀ a, x ≠ e a) ∧ IsSquare (rootProduct e x)}

def affineChart2 (x : L) : Fin 2 → L := ![x, 1]

def projectiveClosurePoints (S : Set L) : Set (Fin 2 → L) := insert ![1, 0] (affineChart2 '' S)

def moebiusNormalizedRoots {N : ℕ} (e : Fin N → L) (p q r : Fin 2 → L) : Fin N → L :=
  fun a => ArithmeticCore.PreperiodicPoints.crossRatio p q r (affineChart2 (e a))

def IsMinimalHeightConfig {N : ℕ} (e : Fin N → L) (S : Set L) : Prop :=
  DistinctNonzeroRoots e ∧ S ⊆ squareValueSet e ∧ 0 ∈ S ∧ 1 ∈ S ∧
    ∀ p ∈ projectiveClosurePoints S, ∀ q ∈ projectiveClosurePoints S, ∀ r ∈ projectiveClosurePoints S,
        ArithmeticCore.PreperiodicPoints.PairwiseProjectivelyDistinct ![p, q, r] →
      rootHeightSum e ≤ rootHeightSum (moebiusNormalizedRoots e p q r)

def exceptionalPlaceSum {N k : ℕ} (e : Fin N → L) (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨ (∃ i, 1 < v.valuation L (x i)) ∨
      (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨ ∃ i a, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def configurationCoordinates {K : Type} [Field K] {N k : ℕ} (e : Fin N → K) (x : Fin k → K) : Fin (N + k + 1) → K :=
  Fin.cons (α := fun _ => K) 1 (Fin.append e x)

def VanishesOnIdeal2 {K : Type} [Field K] [CharZero K] {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (e : Fin N → K) : Prop :=
  ∀ p ∈ P, aeval e p = 0

def IsGenericPrime {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) : Prop :=
  P.IsPrime ∧ (∀ a, X a ∉ P) ∧ ∀ a b, a ≠ b → X a - X b ∉ P

def evalWithParameters {K : Type} [Field K] [CharZero K] {N k : ℕ} (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ))
    (e : Fin N → K) (x : Fin k → K) : K :=
  eval₂ (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K).toRingHom x G

def sharpError (d : ℕ) (C t : ℝ) : ℝ := t / d + C

def linearError (_d : ℕ) (C t : ℝ) : ℝ := C * (1 + t)

def UniformConfigBound : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (S : Set L), IsMinimalHeightConfig e S → S.Finite → S.encard ≤ B

def FieldConfigBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, 6 ≤ N → Even N → ∃ B : ℕ,
    ∀ (e : Fin N → L) (S : Set L), IsMinimalHeightConfig e S → S.Finite → S.encard ≤ B

def Frame : Prop := UniformConfigBound → UniformHyperellipticBound

def FieldConfigImpliesSplit : Prop := FieldConfigBound → SplitHyperellipticBound

def goodPlacePoleCount {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : IsGoodPlace e v ∧ 1 < v.valuation L x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ L

def goodPlaceCollisionCount {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : IsGoodPlace e v ∧ ∃ a, v.valuation L (x - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def SeparationLowerBound : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L), DistinctNonzeroRoots e → (∀ a, x ≠ e a) →
    pairwiseDifferenceHeight e x - log 2 ≤ normalizedLogHeight (invDiffVector e x) - goodPlacePoleCount e x

def CollisionSupportBound : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    DistinctNonzeroRoots e → (∀ a, x ≠ e a) → IsSquare (rootProduct e x) → goodPlaceCollisionCount e x ≤ 3 /
        4 * pairwiseDifferenceHeight e x

def SquareValueDifferenceHeightBound : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    DistinctNonzeroRoots e → (∀ a, x ≠ e a) → IsSquare (rootProduct e x) →
      pairwiseDifferenceHeight e x / 4 - log 2 ≤ normalizedLogHeight (invDiffVector e x) - goodPlaceCollisionSum e x

def SquareValueHeightReduction : Prop := SeparationLowerBound → CollisionSupportBound → SquareValueDifferenceHeightBound

def BadPlaceHeightBound : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L),
    DistinctNonzeroRoots e → badPlaceSum e ≤ C * (rootHeightSum e + 1)

def HeightBySeparation : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    DistinctNonzeroRoots e → (∀ a, x ≠ e a) → ht x ≤ pairwiseDifferenceHeight e x + C * (rootHeightSum e + 1)

def MoebiusHeightControl : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (η : ℝ) (p q r : L),
    DistinctNonzeroRoots e → p ≠ q → q ≠ r → p ≠ r → (∀ a, p ≠ e a ∧ q ≠ e a ∧ r ≠ e a) →
    pairwiseDifferenceHeight e p ≤ η * (rootHeightSum e + 1) → pairwiseDifferenceHeight e q ≤ η * (rootHeightSum e + 1) →
    pairwiseDifferenceHeight e r ≤ η * (rootHeightSum e + 1) →
      rootHeightSum (moebiusNormalizedRoots e (affineChart2 p) (affineChart2 q) (affineChart2 r)) ≤ C * η * (rootHeightSum e + 1) + C

def UniformSeparationLowerBound : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ c > (0 : ℝ), ∀ T : ℝ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L), IsMinimalHeightConfig e S →
      {x ∈ S | ¬ (c * (ht x + rootHeightSum e + 1) ≤ pairwiseDifferenceHeight e x ∧ T ≤ ht x + rootHeightSum e + 1)}.encard ≤ B

def BoundedFibersOfNorthcott : Prop := HeightBySeparation → MoebiusHeightControl →
    ArithmeticCore.PreperiodicPoints.BoundedHeightFiniteness2 → UniformSeparationLowerBound

def LowDiscriminantSubfield : Prop :=
  ∀ N D : ℕ, ∃ C : ℝ, ∀ R : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (z y : ℕ → L), Monotone (fun j => ht (z j)) → (∀ j, y j ^ 2 = rootProduct e (z j)) →
      ∃ i, i + R ≤ (Nat.log 2 D + 1) * R ∧ ∃ K : IntermediateField ℚ L, (∀ a, e a ∈ K) ∧
        (∀ j, i ≤ j → j < i + R → z j ∈ K ∧ y j ∈ K) ∧
          log |(discr K : ℝ)| ≤ C * (rootHeightSum e + 1 + ht (z i))

def VojtaTypeInequality (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), IsGenericPrime P → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ (e : Fin N → L) (x : Fin k → L),
        VanishesOnIdeal2 P e → DistinctNonzeroRoots e → (∀ i a, x i ≠ e a) → evalWithParameters G e x ≠ 0 →
          ∑ i, normalizedLogHeight (invDiffVector e (x i)) ≤
            exceptionalPlaceSum e x + ε * normalizedLogHeight (configurationCoordinates e x) + err d C (log |(discr L : ℝ)|)

def parameterIndex2 {N k : ℕ} (a : Fin N) : Fin (N + k + 1) := (Fin.castAdd k a).succ

def tailIndex {N k : ℕ} (i : Fin k) : Fin (N + k + 1) := (Fin.natAdd N i).succ

def configurationPolynomial (N k : ℕ) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (parameterIndex2 (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (parameterIndex2 (k := k) p.1) - X (parameterIndex2 (k := k) p.2))) *
    ∏ q : Fin k × Fin N, (X (tailIndex (N := N) q.1) - X (parameterIndex2 (k := k) q.2))

def IsGenericChartData {N k m : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K)
    (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = configurationCoordinates E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k), Q.shiftDerivation (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) (configurationPolynomial N k)

def GenericChartExists : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), IsGenericPrime P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N) (hM : Q.M = N + k)
      (hn : Q.n = m + k), IsGenericChartData P Q E Y I hM hn

def ChartUnitConditions : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsGenericPrime P → IsGenericChartData P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.UnitOff2 b q (E a)) ∧ ∀ i a, Q.UnitOff2 b q (Y i - E a)

def LogJacobianFormula : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsGenericPrime P → IsGenericChartData P Q E Y I hM hn →
      ∀ α : Fin k → Fin N, Q.logJacobian2 (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
        (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def ScaledTensorProductHeightFormula : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k N : ℕ) (c : L) (w : Fin k → Fin N → L), c ≠ 0 → (∀ i, w i ≠ 0) →
    logHeight (fun α : Fin k → Fin N => c * ∏ i, w i (α i)) = ∑ i, logHeight (w i)

def TruncCountBound : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsGenericPrime P → IsGenericChartData P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.SpecializationModel f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.mapped_mem_singleton_field _⟩ = configurationCoordinates e x i) →
        DistinctNonzeroRoots e → (∀ i a, x i ≠ e a) → Q.truncCount2 (fun i => φ ⟨Q.x i,
            U.mapped_mem_singleton_field i⟩) ≤ exceptionalPlaceSum e x

def SpecializationExists2 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsGenericPrime P → IsGenericChartData P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.SpecializationModel f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), VanishesOnIdeal2 P e →
            evalWithParameters G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.mapped_mem_singleton_field _⟩ = configurationCoordinates e x i

def SpecializationReduction : Prop :=
  GenericChartExists → ChartUnitConditions → LogJacobianFormula → ScaledTensorProductHeightFormula →
      TruncCountBound → SpecializationExists2 →
    (SharpDiscriminantPairHeightBound → VojtaTypeInequality sharpError) ∧ (PairHeightConjecture → VojtaTypeInequality linearError)

def SubfieldHeightInvariance : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (K : IntermediateField ℚ L),
    (∀ (ι : Type) [Fintype ι] (v : ι → K), normalizedLogHeight (fun i => (v i : L)) = normalizedLogHeight v) ∧
      ∀ t : K, ht (t : L) = ht t

def SubfieldDiscriminantReduction : Prop := ArithmeticCore.PreperiodicPoints.DiscriminantBoundOfGeneratorHeights →
    SubfieldHeightInvariance → LowDiscriminantSubfield

def UniformBoundOnIdealLocus : Prop :=
  ∀ (N D : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N → IsGenericPrime P → ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L),
      IsMinimalHeightConfig e S → S.Finite → VanishesOnIdeal2 P e → S.encard ≤ B

def FieldBoundOnIdealLocus : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N →
    IsGenericPrime P → ∃ B : ℕ, ∀ (e : Fin N → L) (S : Set L),
      IsMinimalHeightConfig e S → S.Finite → VanishesOnIdeal2 P e → S.encard ≤ B

def HeightAndFiberReduction : Prop := VojtaTypeInequality sharpError → SquareValueDifferenceHeightBound →
    BadPlaceHeightBound → UniformSeparationLowerBound → LowDiscriminantSubfield → SubfieldHeightInvariance →
    UniformBoundOnIdealLocus

def FieldIdealReduction : Prop := VojtaTypeInequality linearError → SquareValueDifferenceHeightBound →
    BadPlaceHeightBound → UniformSeparationLowerBound → FieldBoundOnIdealLocus

def IdealLocusToGeneral : Prop := (UniformBoundOnIdealLocus → UniformConfigBound) ∧ (FieldBoundOnIdealLocus → FieldConfigBound)

def ConditionalUniformBoundReduction : Prop :=
  Frame → SeparationLowerBound → CollisionSupportBound → SquareValueHeightReduction → BadPlaceHeightBound →
      HeightBySeparation → MoebiusHeightControl →
    ArithmeticCore.PreperiodicPoints.BoundedHeightFiniteness2 → BoundedFibersOfNorthcott →
        ArithmeticCore.PreperiodicPoints.DiscriminantBoundOfGeneratorHeights → SubfieldDiscriminantReduction →
    GenericChartExists → ChartUnitConditions → LogJacobianFormula → ScaledTensorProductHeightFormula →
        TruncCountBound → SpecializationExists2 →
    SpecializationReduction → SubfieldHeightInvariance → HeightAndFiberReduction → IdealLocusToGeneral → SharpBoundImpliesUniform

def FixedFieldMainAssembly : Prop :=
  FieldConfigImpliesSplit → SeparationLowerBound → CollisionSupportBound → SquareValueHeightReduction →
      BadPlaceHeightBound → HeightBySeparation → MoebiusHeightControl →
    ArithmeticCore.PreperiodicPoints.BoundedHeightFiniteness2 → BoundedFibersOfNorthcott →
    GenericChartExists → ChartUnitConditions → LogJacobianFormula → ScaledTensorProductHeightFormula →
        TruncCountBound → SpecializationExists2 →
    SpecializationReduction → FieldIdealReduction → IdealLocusToGeneral → PairBoundImpliesSplit

end QuadraticModelGenusFormula

end ArithmeticResults
