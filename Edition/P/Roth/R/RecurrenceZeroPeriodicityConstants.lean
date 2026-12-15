/- Reading edition
Defines periodicity of the zero predicate strictly beyond a cutoff. The first-zero search
bound adds one period to the cutoff, leaving room for every residue class.
-/

module
public import P.Roth.I.IntegerRecurrenceZeroComputability
public import P.Roth.S.SimpleRecurrencePositivitySpecs

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

def reverseStateCharacteristicPolynomial (N : ℕ) (c : Fin N → ℤ) : ℤ[X] :=
  X ^ N - ∑ i : Fin N, C (c i) * X ^ (Fin.rev i : ℕ)

def SatisfiesReverseStateRecurrence {R : Type*} [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s : ℕ → R) : Prop :=
  ∀ k, s (k + N) = ∑ i : Fin N, (c i : R) * s (k + (Fin.rev i : ℕ))

def exponentialPolynomialValue {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def IsIntegralWithHouseBound {K : Type*} [Field K] (R : ℝ) (x : K) : Prop :=
  IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R

def ZerosPeriodicStrictlyAfter (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def skolemResiduePeriod (N : ℕ) : ℕ := (torsionBound2 N.factorial).factorial

def polyCoeffBound (N M : ℕ) : ℕ := N.factorial * (N ^ N * (M + 1) ^ N) ^ N

def zeroSetConst (N M L R : ℕ) : ℕ := N ^ 2 * (M + 1) ^ L * (2 * L) ^ N * R

def zeroThreshold (N M : ℕ) : ℕ :=
  zeroSetConst N M (skolemResiduePeriod N) (polyCoeffBound N M)

def sumConstA (A : ℕ → ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), A n N d

def sumConstC (C : ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), C n d

def levelBound (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  sumConstA A N * (1 + skolemResiduePeriod N * (M + 1) + N * zeroThreshold N M +
    sumConstC C N * (M + 2)) + zeroThreshold N M + 1

def zeroPeriodicityCutoff (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  ∑ N' ∈ Finset.range (N + 1), skolemResiduePeriod N' * (levelBound A C N' M + 1) + N

def zeroSearchCutoff (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  zeroPeriodicityCutoff A C N M + skolemResiduePeriod N

end ArithmeticCore.Roth2.Subspace2
