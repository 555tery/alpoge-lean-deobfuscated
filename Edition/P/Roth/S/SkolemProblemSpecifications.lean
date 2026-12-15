/- Reading edition
Defines specification predicates and modular reduction interfaces for the Skolem zero
problem on integer linear recurrences, covering exponential-polynomial representations,
house bounds, residue-class zero periodicity, trailing-zero reductions, and computability.
-/

module
public import P.Roth.R.RecurrenceZeroPeriodicityConstants

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

def UniformZeroPeriodicity (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicStrictlyAfter (reverseStateRecurrenceTerm N c u0) (P N) (B N M)

def ExistsSkolemBound : Prop := ∃ B : ℕ → ℕ → ℕ, FirstZeroWithinBound B

def SkolemPeriodicBoundFromAux (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ExponentialPolynomialZeroBounds A → GeneratorDiscriminantBounds C → UniformZeroPeriodicity skolemResiduePeriod (zeroPeriodicityCutoff A C)

def SkolemBoundFromAux (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ExponentialPolynomialZeroBounds A → GeneratorDiscriminantBounds C → FirstZeroWithinBound (zeroSearchCutoff A C)

def SkolemBoundExistsFromAux : Prop := ComputableExponentialZeroBounds → ComputableGeneratorDiscriminantBounds → ComputableRecurrenceZeroBound

def SkolemDecidableFromAux : Prop := ComputableExponentialZeroBounds → ComputableGeneratorDiscriminantBounds → SkolemZeroExistenceDecidable

def SkolemZeroSetFromAux : Prop := ComputableExponentialZeroBounds → ComputableGeneratorDiscriminantBounds → ComputableSkolemZeroDescription

def ExpPolySumUniquenessSpec : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
    Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
    (∀ k < N, exponentialPolynomialValue α P k = 0) → ∀ i, P i = 0

def PolyExpRecurrenceSolutionSpec : Prop :=
  ∀ (F : Type) [Field F] (N : ℕ) (c : Fin N → ℤ) (a : F) (m : ℕ), a ≠ 0 →
    (X - C a) ^ m ∣ (reverseStateCharacteristicPolynomial N c).map (Int.castRingHom F) →
    ∀ j < m, SatisfiesReverseStateRecurrence N c (fun k => (k : F) ^ j * a ^ k)

def RecSeqCharAndUniquenessSpec : Prop :=
  (∀ (N : ℕ) (c u0 : Fin N → ℤ),
      (∀ k : Fin N, reverseStateRecurrenceTerm N c u0 k = u0 k) ∧ SatisfiesReverseStateRecurrence N c (reverseStateRecurrenceTerm N c u0)) ∧
    ∀ (R : Type) [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s t : ℕ → R),
      SatisfiesReverseStateRecurrence N c s → SatisfiesReverseStateRecurrence N c t → (∀ k < N, s k = t k) → s = t

def CharRootIntegralHouseBoundSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c : Fin N → ℤ), (∀ i, |c i| ≤ M) →
    ∀ x : K, aeval x (reverseStateCharacteristicPolynomial N c) = 0 → IsIntegralWithHouseBound (M + 1) x

def ExpPolyInterpolationSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (m : Fin n → ℕ)
    (b : Fin N → ℤ), Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, IsIntegralWithHouseBound (M + 1) (α i)) → ∑ i, m i = N → (∀ k, |b k| ≤ M) →
    ∃ (D : K) (P : Fin n → K[X]), D ≠ 0 ∧ IsIntegralWithHouseBound (polyCoeffBound N M) D ∧
      (∀ i, (P i).degree < m i) ∧
      (∀ i j, IsIntegralWithHouseBound (polyCoeffBound N M) ((P i).coeff j)) ∧
      ∀ k : Fin N, D * (b k : K) = exponentialPolynomialValue α P k

def ExpPolyInterpolationFromUnique : Prop := ExpPolySumUniquenessSpec → ExpPolyInterpolationSpec

def RecSeqExpPolyReprSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c u0 : Fin (N + 1) → ℤ),
    c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    Multiset.card ((reverseStateCharacteristicPolynomial (N + 1) c).map (Int.castRingHom K)).roots = N + 1 →
    ∃ (n : ℕ) (α : Fin n → K) (D : K) (P : Fin n → K[X]), n ≤ N + 1 ∧ Function.Injective α ∧
      (∀ i, α i ≠ 0) ∧ (∀ i, IsIntegralWithHouseBound (M + 1) (α i)) ∧
      (∀ x : K, aeval x (reverseStateCharacteristicPolynomial (N + 1) c) = 0 → ∃ i, α i = x) ∧ D ≠ 0 ∧
      IsIntegralWithHouseBound (polyCoeffBound (N + 1) M) D ∧ (∀ i, (P i).natDegree < N + 1) ∧
      (∀ i j, IsIntegralWithHouseBound (polyCoeffBound (N + 1) M) ((P i).coeff j)) ∧
      ∀ k, D * (reverseStateRecurrenceTerm (N + 1) c u0 k : K) = exponentialPolynomialValue α P k

def RecSeqExpPolyReprReduction : Prop :=
  PolyExpRecurrenceSolutionSpec → RecSeqCharAndUniquenessSpec → CharRootIntegralHouseBoundSpec → ExpPolyInterpolationSpec → RecSeqExpPolyReprSpec

def IntRootHouseBoundSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : ℝ) (Q : K[X]), Q ≠ 0 → 1 ≤ R →
    (∀ j, IsIntegralWithHouseBound R (Q.coeff j)) → ∀ k : ℤ, Q.eval (k : K) = 0 → |(k : ℝ)| ≤ R + 1

def FormHeightLeLogHouseSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ) (x : Fin n → K), 1 ≤ R →
    (∀ j, IsIntegralWithHouseBound R (x j)) → formHeight2 x ≤ Real.log R

def ExpPolyNondegenSubseqSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M L R n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) → (∀ i, IsIntegralWithHouseBound (M + 1) (α i)) →
    (∀ i, (P i).natDegree < N) → (∀ i j, IsIntegralWithHouseBound R ((P i).coeff j)) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) → ∀ r < L,
    ∃ (n' : ℕ) (β : Fin n' → K) (Q : Fin n' → K[X]), n' ≤ n ∧ hasNondegenerateBases β ∧
      (∀ s, Q s ≠ 0) ∧ (∀ s, (Q s).natDegree < N) ∧
      (∀ s, IsIntegralWithHouseBound (((M + 1) ^ L : ℕ) : ℝ) (β s)) ∧
      (∀ s j, IsIntegralWithHouseBound (zeroSetConst N M L R) ((Q s).coeff j)) ∧
      ∀ m, exponentialPolynomialValue α P (L * m + r) = exponentialPolynomialValue β Q m

def ExpPolyResidueZeroCollapseSpec (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    Module.finrank ℚ K ≤ N.factorial → n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, IsIntegralWithHouseBound (M + 1) (α i)) → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
    (∀ i, (P i).natDegree < N) →
    (∀ i j, IsIntegralWithHouseBound (polyCoeffBound N M) ((P i).coeff j)) →
    ∀ r m, r < skolemResiduePeriod N → levelBound A C N M < m →
      exponentialPolynomialValue α P (skolemResiduePeriod N * m + r) = 0 →
      ∀ m', exponentialPolynomialValue α P (skolemResiduePeriod N * m' + r) = 0

def ExpPolyResidueCollapseReduction : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), IntRootHouseBoundSpec → FormHeightLeLogHouseSpec →
    ExpPolyNondegenSubseqSpec → ExponentialPolynomialZeroBounds A → GeneratorDiscriminantBounds C → ExpPolyResidueZeroCollapseSpec A C

def LastNonzeroRecZerosPeriodicSpec (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) →
    (∀ i, |u0 i| ≤ M) →
    ZerosPeriodicStrictlyAfter (reverseStateRecurrenceTerm (N + 1) c u0) (skolemResiduePeriod (N + 1))
      (skolemResiduePeriod (N + 1) * (levelBound A C (N + 1) M + 1))

def LastNonzeroZerosPeriodicReduction : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), RecSeqExpPolyReprSpec → ExpPolyResidueZeroCollapseSpec A C →
    LastNonzeroRecZerosPeriodicSpec A C

def RecSeqTrailingZeroShiftSpec : Prop :=
  ∀ (N : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) = 0 → ∀ k,
    reverseStateRecurrenceTerm (N + 1) c u0 (k + 1) = reverseStateRecurrenceTerm N (fun i => c i.castSucc) (fun i => u0 i.succ) k

def SkolemPeriodicZeroBoundReduction : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), RecSeqTrailingZeroShiftSpec → LastNonzeroRecZerosPeriodicSpec A C →
    UniformZeroPeriodicity skolemResiduePeriod (zeroPeriodicityCutoff A C)

def SkolemBoundOfPeriodicZerosSpec : Prop :=
  ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), UniformZeroPeriodicity P B → FirstZeroWithinBound fun N M => B N M + P N

def SkolemBoundsComputableSpec : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ => C q.1 q.2) →
    Computable skolemResiduePeriod ∧ Computable₂ (zeroPeriodicityCutoff A C) ∧
      Computable₂ (zeroSearchCutoff A C)

def RecSeqListComputableSpec : Prop :=
  Computable fun q : (List ℤ × List ℤ) × ℕ => paddedSkolemSequence q.1.1 q.1.2 q.2

def SkolemDecidableOfBoundSpec : Prop :=
  RecSeqListComputableSpec → ∀ B : ℕ → ℕ → ℕ, Computable₂ B → FirstZeroWithinBound B → SkolemZeroExistenceDecidable

def SkolemZeroSetOfPeriodicSpec : Prop :=
  RecSeqListComputableSpec → ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), Computable P → Computable₂ B →
    UniformZeroPeriodicity P B → ComputableSkolemZeroDescription

end ArithmeticCore.Roth2.Subspace2
