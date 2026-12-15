/- Reading edition
Defines homogeneous ideal membership bounds and their monic variants, together with the
substitution, resultant, grid avoidance and division statements needed for induction.
-/

module
public import Mathlib

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

open MvPolynomial

def HomogeneousIdealBound (q m N : ℕ) : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin q) K),
    (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Ideal.span (Set.range f)

def MonicHomogeneousIdealBound (q m N : ℕ) : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin (q + 1)) K),
    (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin (q + 1) → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
    (∃ a, (f a).coeff (Finsupp.single 0 m) = 1) →
    ∀ g : MvPolynomial (Fin (q + 1)) K, g.IsHomogeneous N → g ∈ Ideal.span (Set.range f)

def linearSubstitution3 {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => ∑ j, C (A i j) * X j

def firstVariableResultant {K : Type} [Field K] {q : ℕ} (m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K) : MvPolynomial (Fin q) K :=
  (finSuccEquiv K q f).resultant (finSuccEquiv K q g) m m

def ZeroVariableIdealBound : Prop := ∀ m, HomogeneousIdealBound 0 m 1

def DegreeZeroGeneratorIdealBound : Prop := ∀ q N, HomogeneousIdealBound (q + 1) 0 N

def HomogeneousIdealDegreeMonotonicity : Prop :=
  ∀ (K : Type) [Field K] (q N N' : ℕ) (J : Ideal (MvPolynomial (Fin q) K)), N ≤ N' →
    (∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ J) →
    ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N' → g ∈ J

def LinearSubstitutionProperties : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K),
    linearSubstitution3 B (linearSubstitution3 A f) = linearSubstitution3 (A * B) f ∧ linearSubstitution3 1 f = f ∧
    (∀ m, f.IsHomogeneous m → (linearSubstitution3 A f).IsHomogeneous m) ∧
    (∀ (L : Type) [Field L] [Algebra K L] (t : Fin n → L),
      aeval t (linearSubstitution3 A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f) ∧
    (∀ (m : ℕ) (h : 0 < n), f.IsHomogeneous m →
      (linearSubstitution3 A f).coeff (Finsupp.single ⟨0, h⟩ m) = eval (fun i => A i ⟨0, h⟩) f)

def IdealBoundFromMonicCase : Prop := LinearSubstitutionProperties → ∀ q m N, MonicHomogeneousIdealBound q m N → HomogeneousIdealBound (q + 1) m N

def ResultantIdealMembership : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), 0 < m → f.IsHomogeneous m →
    g.IsHomogeneous m → rename Fin.succ (firstVariableResultant m f g) ∈ Ideal.span {f, g}

def ResultantHomogeneity : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), f.IsHomogeneous m →
    g.IsHomogeneous m → (firstVariableResultant m f g).IsHomogeneous (m * m)

def ResultantCommonRootLifting : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [IsAlgClosed L] [Algebra K L] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K),
    0 < m → f.IsHomogeneous m → f.coeff (Finsupp.single 0 m) = 1 → g.IsHomogeneous m → ∀ t : Fin q → L,
    aeval t (firstVariableResultant m f g) = 0 → ∃ T : L, aeval (Fin.cons T t) f = 0 ∧ aeval (Fin.cons T t) g = 0

def GridHyperplaneAvoidance : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (ι : Type) [Fintype ι] (m : ℕ) (s : Fin (m + 1) ↪ K)
    (c : Finset (ι → L)), c.card ≤ m → 0 ∉ c → ∃ u : ι → Fin (m + 1), ∀ w ∈ c, ∑ a, algebraMap K L (s (u a)) * w a ≠ 0

def HomogeneousMonicDivision : Prop :=
  ∀ (K : Type) [Field K] (q m D : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), 0 < m → m ≤ D → f.IsHomogeneous m →
    f.coeff (Finsupp.single 0 m) = 1 → g.IsHomogeneous D →
    ∃ (h : MvPolynomial (Fin (q + 1)) K) (r : Fin m → MvPolynomial (Fin q) K), (∀ j, (r j).IsHomogeneous (D - j)) ∧
      g = h * f + ∑ j : Fin m, X 0 ^ (j : ℕ) * rename Fin.succ (r j)

def MonicIdealBoundInductionStep : Prop :=
  HomogeneousIdealDegreeMonotonicity → ResultantIdealMembership → ResultantHomogeneity → ResultantCommonRootLifting → GridHyperplaneAvoidance → HomogeneousMonicDivision →
    ∀ q m N, 0 < m → 0 < N → HomogeneousIdealBound q (m ^ 2) N → MonicHomogeneousIdealBound q m (N + m - 1)

end ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
