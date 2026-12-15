/- Reading edition
Defines reductions from the pair height conjecture to radical and gcd bounds for
polynomial values, elliptic curve denominators, S-units, and polynomial orbits.
-/

module
public import P.Consequences.U.UniformHyperellipticReductions
public import P.Consequences.G.GapPrincipleAndRadicalHeightStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField Height IsDedekindDomain Real Module MvPolynomial StatementData

def rationalHeight (x : ℚ) : ℕ := max x.num.natAbs x.den

def cubicWeierstrassCurve (f : Polynomial ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (f.coeff 2 : ℚ)
  a₃ := 0
  a₄ := (f.coeff 1 : ℚ)
  a₆ := (f.coeff 0 : ℚ)

def xCoordinate {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

def polynomialIterate (φ : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | i + 1 => φ.comp (polynomialIterate φ i)

def avoidsCriticalOrbits (φ : Polynomial ℤ) (α : ℤ) : Prop :=
  ∀ c : ℂ, Polynomial.aeval c (Polynomial.derivative φ) = 0 → ∀ k : ℕ, 1 ≤ k →
    Polynomial.aeval c (polynomialIterate φ k) ≠ (α : ℂ)

def TwoPolynomialRadicalLowerBound : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ c > (0 : ℝ),
      ∀ a b a' b' : ℤ, IsCoprime a b → IsCoprime a' b' → b ≠ 0 → b' ≠ 0 →
        homogenizedEval2 f a b ≠ 0 → homogenizedEval2 g a' b' ≠ 0 → eval ![(a / b : ℚ), (a' / b' : ℚ)] G ≠ 0 →
          c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) *
              max |(a' : ℝ)| |(b' : ℝ)| ^ ((g.natDegree : ℝ) - 1 - ε) ≤
            (abcRadical (b * homogenizedEval2 f a b * (b' * homogenizedEval2 g a' b')).natAbs : ℝ)

def EllipticDenominatorGcdBound : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y x' y' : ℚ,
      y ^ 2 = Polynomial.aeval x f → y' ^ 2 = Polynomial.aeval x' g → eval ![x, x'] G ≠ 0 →
        (Nat.gcd x.den x'.den : ℝ) ≤ C * ((rationalHeight x : ℝ) * rationalHeight x') ^ ε

def EllipticMultiplesGcdBound : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ (P : (cubicWeierstrassCurve f).toAffine.Point) (Q : (cubicWeierstrassCurve g).toAffine.Point),
      (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
        {n : ℕ | n • P ≠ 0 ∧ n • Q ≠ 0 ∧ eval ![xCoordinate (n • P), xCoordinate (n • Q)] G = 0}.Finite) →
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, n • P ≠ 0 → n • Q ≠ 0 →
        log (Nat.gcd (xCoordinate (n • P)).den (xCoordinate (n • Q)).den : ℝ) ≤ ε * (n : ℝ) ^ 2

def EllipticSUnitGcdBound : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ S : Finset ℕ, ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y u : ℚ,
      y ^ 2 = Polynomial.aeval x f → u ≠ 0 → (u.num * u.den).natAbs.primeFactors ⊆ S →
        eval ![x, u] G ≠ 0 →
          (Int.gcd x.den (u.num - u.den) : ℝ) ≤ C * ((rationalHeight x : ℝ) * rationalHeight u) ^ ε

def RationalDifferenceGcdRadicalBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x x' : ℚ, eval ![x, x'] G ≠ 0 →
    (Int.gcd (x.num - x.den) (x'.num - x'.den) : ℝ) ≤
      C * abcRadical (x.num * x.den * (x'.num * x'.den)).natAbs * ((rationalHeight x : ℝ) * rationalHeight x') ^ ε

def PolynomialOrbitGcdBound : Prop :=
  ∀ (φ ψ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ψ.natDegree = d →
    ∀ α β x₀ x₀' : ℤ, avoidsCriticalOrbits φ α → avoidsCriticalOrbits ψ β →
    (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
      {n : ℕ | eval ![(((polynomialIterate φ n).eval x₀ : ℤ) : ℚ), (((polynomialIterate ψ n).eval x₀' : ℤ) : ℚ)] G = 0}.Finite) →
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      log (Int.gcd ((polynomialIterate φ n).eval x₀ - α) ((polynomialIterate ψ n).eval x₀' - β) : ℝ) ≤ ε * (d : ℝ) ^ n

def PolynomialValueGcdAndRadicalBounds : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ a a' : ℤ,
      eval ![(a : ℚ), (a' : ℚ)] G ≠ 0 →
        (Int.gcd (f.eval a) (g.eval a') : ℝ) ≤ C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) ∧
          |((f.eval a * g.eval a' : ℤ) : ℝ)| ≤
            C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) *
              abcRadical (f.eval a * g.eval a').natAbs

def RadicalBoundOfPairHeight : Prop := PairHeightConjecture → TwoPolynomialRadicalLowerBound

def EllipticGcdOfPairHeight : Prop := PairHeightConjecture → EllipticDenominatorGcdBound

def MultiplesGcdOfPairHeight : Prop := PairHeightConjecture → EllipticMultiplesGcdBound

def EllipticSUnitGcdOfPairHeight : Prop := PairHeightConjecture → EllipticSUnitGcdBound

def RationalGcdOfPairHeight : Prop := PairHeightConjecture → RationalDifferenceGcdRadicalBound

def OrbitGcdOfPairHeight : Prop := PairHeightConjecture → PolynomialOrbitGcdBound

def PolynomialBoundsOfPairHeight : Prop := PairHeightConjecture → PolynomialValueGcdAndRadicalBounds

namespace PairHeightReductions2

open QuadraticModelGenusFormula

section Defs

def rootDifferenceProduct3 (N k : ℕ) (S : Fin k → Finset (Fin N)) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (parameterIndex2 (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (parameterIndex2 (k := k) p.1) - X (parameterIndex2 (k := k) p.2))) *
    ∏ i : Fin k, ∏ a ∈ S i, (X (tailIndex (N := N) i) - X (parameterIndex2 (k := k) a))

variable {L : Type} [Field L]

def restrictedReciprocalDifferences {N : ℕ} (A : Finset (Fin N)) (e : Fin N → L) (x : L) : Fin N → L :=
  fun a => if a ∈ A then (x - e a)⁻¹ else 0

def rootDifferenceLogRadical [NumberField L] {N k : ℕ} (S : Fin k → Finset (Fin N)) (e : Fin N → L)
    (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨
      (∃ i, 1 < v.valuation L (x i)) ∨ (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨
      ∃ i, ∃ a ∈ S i, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def isRootDifferencePairModel {N k m : ℕ} (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = configurationCoordinates E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k),
      Q.shiftDerivation (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) F

def GenericProductNonvanishing : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (K : Type) [Field K] [CharZero K]
    (E : Fin N → K) (Y : Fin k → K) (I : Fin m → Fin N), IsGenericPrime P →
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K) = P →
    AlgebraicIndependent ℚ (Fin.append (E ∘ I) Y) →
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) →
      aeval (configurationCoordinates E Y) (configurationPolynomial N k) ≠ 0 ∧
        ∀ S : Fin k → Finset (Fin N), aeval (configurationCoordinates E Y) (rootDifferenceProduct3 N k S) ≠ 0

def RootDifferencePairExists : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)), IsGenericPrime P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N)
      (hM : Q.M = N + k) (hn : Q.n = m + k), isRootDifferencePairModel (rootDifferenceProduct3 N k S) P Q E Y I hM hn

def RootDifferencePairOfGenericChart : Prop := GenericChartExists → GenericProductNonvanishing → RootDifferencePairExists

def RootAndDifferenceUnitsOff : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsGenericPrime P → isRootDifferencePairModel (rootDifferenceProduct3 N k S) P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.UnitOff2 b q (E a)) ∧ ∀ i, ∀ a ∈ S i, Q.UnitOff2 b q (Y i - E a)

def RootDifferenceLogJacobian : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsGenericPrime P → isRootDifferencePairModel F P Q E Y I hM hn →
      ∀ α : Fin k → Fin N,
        Q.logJacobian2 (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
          (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def RootJacobianOfGeneralFormula : Prop := LogJacobianFormula → GenericProductNonvanishing → RootDifferenceLogJacobian

def RootDifferenceSpecialization : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsGenericPrime P → isRootDifferencePairModel F P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.SpecializationModel f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), VanishesOnIdeal2 P e →
            evalWithParameters G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.mapped_mem_singleton_field _⟩ = configurationCoordinates e x i

def RootSpecializationOfGeneralCase : Prop := SpecializationExists2 → GenericProductNonvanishing → RootDifferenceSpecialization

def TruncatedCountLeRootRadical : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsGenericPrime P → isRootDifferencePairModel (rootDifferenceProduct3 N k S) P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.SpecializationModel f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.mapped_mem_singleton_field _⟩ = configurationCoordinates e x i) →
        DistinctNonzeroRoots e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
          Q.truncCount2 (fun i => φ ⟨Q.x i, U.mapped_mem_singleton_field i⟩) ≤ rootDifferenceLogRadical S e x

def ReciprocalDifferenceHeightBound (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), IsGenericPrime P →
    ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d →
        ∀ (e : Fin N → L) (x : Fin k → L), VanishesOnIdeal2 P e → DistinctNonzeroRoots e →
          (∀ i, ∀ a ∈ S i, x i ≠ e a) → evalWithParameters G e x ≠ 0 →
            ∑ i, normalizedLogHeight (restrictedReciprocalDifferences (S i) e (x i)) ≤
              rootDifferenceLogRadical S e x + ε * normalizedLogHeight (configurationCoordinates e x) + err d C (log |(discr L : ℝ)|)

def ReciprocalBoundsOfPairEstimates : Prop :=
  RootDifferencePairExists → RootAndDifferenceUnitsOff → RootDifferenceLogJacobian → ScaledTensorProductHeightFormula →
      TruncatedCountLeRootRadical →
    RootDifferenceSpecialization →
      (SharpDiscriminantPairHeightBound → ReciprocalDifferenceHeightBound sharpError) ∧ (PairHeightConjecture →
          ReciprocalDifferenceHeightBound linearError)

def ReciprocalHeightLowerBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    Set.InjOn e A → ∃ C : ℝ, ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x - C ≤ normalizedLogHeight (restrictedReciprocalDifferences A e x)

def SpecializedPointHeightUpperBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L), ∃ C : ℝ,
    ∀ x : Fin k → L, normalizedLogHeight (configurationCoordinates e x) ≤ ∑ i, ht (x i) + C

def RootRadicalLePolynomialRadical : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L) (S : Fin k → Finset (Fin N))
    (F : Fin k → Polynomial ℤ), DistinctNonzeroRoots e → (∀ i, F i ≠ 0) →
    (∀ i, ∀ a ∈ S i, Polynomial.aeval (e a) (F i) = 0) → ∃ C : ℝ,
      ∀ a b : Fin k → ℤ, (∀ i, b i ≠ 0) → (∀ i, IsCoprime (a i) (b i)) →
        (∀ i, homogenizedEval2 (F i) (a i) (b i) ≠ 0) →
          rootDifferenceLogRadical S e (fun i => (a i : L) / b i) ≤
            log (abcRadical (∏ i, b i * homogenizedEval2 (F i) (a i) (b i)).natAbs) + C

def RationalNonvanishingDescent : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (G : MvPolynomial (Fin k) L), G ≠ 0 →
    ∃ G' : MvPolynomial (Fin k) ℚ, G' ≠ 0 ∧
      ∀ x : Fin k → ℚ, eval x G' ≠ 0 → eval (fun i => (x i : L)) G ≠ 0

def RationalCastHeightFormula : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : ℚ), ht (x : L) = log (rationalHeight x : ℝ)

def CommonShiftedRootData : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable →
    ∃ (c : ℤ) (L : Type) (_ : Field L) (_ : NumberField L) (N : ℕ) (e : Fin N → L)
      (A B : Finset (Fin N)), DistinctNonzeroRoots e ∧ A.card = f.natDegree ∧ B.card = g.natDegree ∧
      (∀ a ∈ A, Polynomial.aeval (e a) (f.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      (∀ a ∈ B, Polynomial.aeval (e a) (g.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      ∀ a b : ℤ, homogenizedEval2 (f.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = homogenizedEval2 f a b ∧
        homogenizedEval2 (g.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = homogenizedEval2 g a b

def RadicalBoundOfReciprocalHeights : Prop :=
  ReciprocalDifferenceHeightBound linearError → ReciprocalHeightLowerBound → SpecializedPointHeightUpperBound →
      RootRadicalLePolynomialRadical →
    RationalNonvanishingDescent → RationalCastHeightFormula → CommonShiftedRootData → TwoPolynomialRadicalLowerBound

def IntegerRadicalGcdInequalities : Prop :=
  ∀ u v : ℤ, u ≠ 0 → v ≠ 0 →
    abcRadical (u * v).natAbs * Int.gcd u v ≤ (u * v).natAbs ∧
      abcRadical (u * v).natAbs ≤ abcRadical u.natAbs * abcRadical v.natAbs ∧
      abcRadical (u ^ 2).natAbs = abcRadical u.natAbs ∧ abcRadical u.natAbs ≤ u.natAbs

def CubicSquareFactorHeightBound : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → ∃ C : ℝ, ∀ x y : ℚ,
    y ^ 2 = Polynomial.aeval x f → ∃ b w : ℤ, (x.den : ℤ) = b ^ 2 ∧
      homogenizedEval2 f x.num x.den = w ^ 2 ∧ |((b * w : ℤ) : ℝ)| ≤ C * (rationalHeight x : ℝ) ^ 2

def EllipticGcdOfRadicalBound : Prop :=
  TwoPolynomialRadicalLowerBound → IntegerRadicalGcdInequalities → CubicSquareFactorHeightBound → EllipticDenominatorGcdBound

def EllipticMultipleHeightBound : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ P : (cubicWeierstrassCurve f).toAffine.Point, ∃ C : ℝ, ∀ n : ℕ,
      log (rationalHeight (xCoordinate (n • P)) : ℝ) ≤ C * ((n : ℝ) ^ 2 + 1)

def MultiplesGcdOfDenominatorBound : Prop :=
  EllipticDenominatorGcdBound → EllipticMultipleHeightBound → EllipticMultiplesGcdBound

def EllipticSUnitGcdOfRadicalBound : Prop :=
  TwoPolynomialRadicalLowerBound → IntegerRadicalGcdInequalities → CubicSquareFactorHeightBound → EllipticSUnitGcdBound

def RationalGcdOfRadicalBound : Prop := TwoPolynomialRadicalLowerBound → IntegerRadicalGcdInequalities → RationalDifferenceGcdRadicalBound

def IterateFiberSeparabilityAndDegree : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ α : ℤ, avoidsCriticalOrbits φ α →
    ∀ i : ℕ, 1 ≤ i →
      ((polynomialIterate φ i - Polynomial.C α).map (Int.castRingHom ℚ)).Separable ∧
        (polynomialIterate φ i - Polynomial.C α).natDegree = d ^ i

def PolynomialOrbitHeightBound : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ x₀ : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    log (max |(((polynomialIterate φ n).eval x₀ : ℤ) : ℝ)| 1) ≤ C * (d : ℝ) ^ n

def OrbitGcdOfRadicalBound : Prop :=
  TwoPolynomialRadicalLowerBound → IntegerRadicalGcdInequalities → IterateFiberSeparabilityAndDegree →
      PolynomialOrbitHeightBound → PolynomialOrbitGcdBound

def PolynomialBoundsOfRadicalBound : Prop := TwoPolynomialRadicalLowerBound → IntegerRadicalGcdInequalities →
    PolynomialValueGcdAndRadicalBounds

end PairHeightReductions2

end ArithmeticResults
