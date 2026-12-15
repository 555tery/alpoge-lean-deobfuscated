/- Reading edition
Defines approximate Witt inverses and truncated binomial powers, then specifies their
coordinate identities, weight bounds, and an elimination conclusion involving two signed
minors.
-/

module
public import P.Roth.S.SubspacePolynomialPresentation
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def teichmullerCofactor (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def wittBinomialFactor (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff 0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def TeichmullerCofactorIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S), ∀ j < n,
    (y * teichmullerCofactor p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

def ApproxInverseExactWeightSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) (m n : ℕ) (l : ι), ∀ j ≤ m,
    (teichmullerCofactor p n (wittVariables p (fun _ : ι => m + 1) K l)).coeff j ∈
      exactWeight p (fun _ : ι => m + 1) K 1 ((n - 1 : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1))

def WittPowerTruncatedFactorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r → ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p (u.coeff 0) ^ (r - m) * wittBinomialFactor p r m u).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittLinearCombinationFamily (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => m + 1) (a b) * wittVariables p (fun _ : ι => m + 1) K (y b i)

def signedMaximalMinor4 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (skipIndex j i)) : MvPolynomial ι K))
end Bin

def importedKappa2 (m ThetaConjugation : ℕ) : ℕ := (2 * ThetaConjugation + 2) ^ 4 ^ m + (m + 1) * ThetaConjugation
def minorRelationWeightBound (N m ThetaConjugation : ℕ) : ℕ := 4 * N * (m + 1) * (importedKappa2 m ThetaConjugation +
    ThetaConjugation + 1)

def SignedMinorEliminationSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N m ThetaConjugation : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → importedKappa2 m ThetaConjugation < p →
  ∀ (P₀ : CoordPolynomial K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ exactWeight p (fun _ : Fin N =>
      m + 1) K 1 γ → γ ≤ ThetaConjugation →
  ∀ (hNLeMul3 : Submodule K (CoordPolynomial K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : WittMultiIndex fun _ : Fin N => m + 1), indexWeight p 1 I ≤ 4 * m →
      ev K (fun _ : Fin N => m + 1) (wittLinearCombinationFamily p K m N y a) (D p K I P₀) ∈ hNLeMul3) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ importedKappa2 m ThetaConjugation ∧
      wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (aeval ![signedMaximalMinor4 K y j₁, signedMaximalMinor4 K y j₂] h) ∈
        hNLeMul3 * weightAtMost p (fun _ : ι => m + 1) K 1 (minorRelationWeightBound N m ThetaConjugation)

end ArithmeticCore.Roth2.Subspace2
