/- Reading edition
Defines coefficient extraction retaining two Witt slots and specifies weight bounds,
signed minor identities, and evaluation formulas for coefficients of minimal complementary
weight.
-/

module
public import P.Roth.W.WittCofactorsAndMinorElimination
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import Q.AdditionalResults.W.WittAuxiliaryPolynomialSetup

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittCofactor {N : ℕ} (m : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : WittVector p (CoordPolynomial K fun _ : ι => m + 1) :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => wittVariables p (fun _ : ι => m + 1) K (y b (skipIndex j i)))

def wittSolutionFamily (σ : Type) (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (CoordPolynomial K fun _ : ι => m + 1))) :
    CoordinateFamily p (Fin N) (MvPolynomial σ (CoordPolynomial K fun _ : ι => m + 1)) :=
  fun i => ∑ b, a b * WittVector.map (C : CoordPolynomial K (fun _ : ι => m + 1) →+* _) (wittVariables p (fun _ : ι => m + 1) K (y b i))
end Defs

section Two
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

def pairVariableEmbedding (v : CoordIndex fun _ : Fin 2 => m + 1) : CoordIndex fun _ : Fin N => m + 1 :=
  ⟨(![j₁, j₂] v.1.1, v.1.2), v.2⟩

variable (p : ℕ)

def offPairCoordWeight (v : CoordIndex fun _ : Fin N => m + 1) : ℕ := if v.1.1 = j₁ ∨ v.1.1 = j₂ then 0 else p ^ v.1.2

def offPairWeight (a : WittMultiIndex fun _ : Fin N => m + 1) : ℕ := Finsupp.weight (offPairCoordWeight m j₁ j₂ p) a

variable (K : Type) [Field K]

def pairVariableSplit :
    CoordPolynomial K (fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (CoordIndex fun _ : Fin N =>
        m + 1) (CoordPolynomial K fun _ : Fin 2 => m + 1) :=
  aeval fun v => if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩) else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v

def pairSplitCoeff (b : WittMultiIndex fun _ : Fin N => m + 1) (P : CoordPolynomial K fun _ : Fin N =>
    m + 1) : CoordPolynomial K fun _ : Fin 2 => m + 1 :=
  (pairVariableSplit m j₁ j₂ K P).coeff b
end Two

def PolynomialCombinationWeightSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι) (Q : CoordPolynomial K fun _ : Fin N => m + 1) (γ : ℝ) (hNLeMul3 :
        Submodule K (CoordPolynomial K fun _ : ι => m + 1)),
    Q ∈ weightAtMost p (fun _ : Fin N => m + 1) K 1 γ →
    (∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (wittLinearCombinationFamily p K m N y a) Q ∈ hNLeMul3) →
  ∀ (σ : Type) (c : ℕ) (a : Fin (N - 1) → WittVector p (MvPolynomial σ (CoordPolynomial K fun _ : ι => m + 1))),
    (∀ b, ∀ j ≤ m, ∀ β, ((a b).coeff j).coeff β ∈
      (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * (p : ℤ) ^ j)) →
  ∀ β, (ev K (fun _ : Fin N => m + 1) (wittSolutionFamily p K σ m N y a) Q).coeff β ∈
    hNLeMul3 * weightAtMost p (fun _ : ι => m + 1) K 1 (c * γ)

def WittMinorCofactorSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι), 2 ≤ N → Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) →
    (∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (wittVariables p (fun _ : ι => m + 1) K l)) ∧
    (∀ j, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
        ((N - 1 : ℕ) : ℤ) m (wittCofactor p K m y j)) ∧
    (∀ j, wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMaximalMinor4 K y j) = ((wittCofactor p K m y j).coeff 0) ^ p ^ m) ∧
    ∀ j₁ j : Fin N, j ≠ j₁ → ∃ c : Fin (N - 1) → WittVector p (CoordPolynomial K fun _ : ι => m + 1),
      (∀ b, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * wittVariables p (fun _ : ι => m + 1) K (y b i) = if i = j then wittCofactor p K m y j₁ else 0) ∧
      (∑ b, c b * wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(wittCofactor p K m y j).coeff 0

def MinimalWeightDerivativeCoeffSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (N m : ℕ) (j₁ j₂ : Fin N),
    j₁ ≠ j₂ → ∀ (P : CoordPolynomial K fun _ : Fin N => m + 1) (b : WittMultiIndex fun _ : Fin N => m + 1),
    (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
    (∀ a ∈ P.support, offPairWeight m j₁ j₂ p b ≤ offPairWeight m j₁ j₂ p a) →
  ∀ (u : Fin 2 → WittVector p S) (t : S) (z : CoordinateFamily p (Fin N) (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S)),
    WittVector.map constantCoeff (z j₁) = u 0 → z j₂ = WittVector.map C (u 1) →
    (∀ v : CoordIndex (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) →
  ∀ I : WittMultiIndex fun _ : Fin 2 => m + 1,
    (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (pairVariableEmbedding m j₁ j₂) I) P)).coeff b =
      t ^ ((m + 1) * offPairWeight m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (D p K I (pairSplitCoeff m j₁ j₂ K b P))


def TwoSlotCoefficientWeightSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
  ∀ P : CoordPolynomial K fun _ : Fin N => m + 1,
    (∀ (b : WittMultiIndex fun _ : Fin N => m + 1) (γ : ℝ), (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
      P ∈ exactWeight p (fun _ : Fin N => m + 1) K 1 γ →
      pairSplitCoeff m j₁ j₂ K b P ∈
        exactWeight p (fun _ : Fin 2 => m + 1) K 1 (γ - (offPairWeight m j₁ j₂ p b : ℝ) * p / (p : ℝ) ^ (m + 1))) ∧
    (P ≠ 0 → ∃ b : WittMultiIndex fun _ : Fin N => m + 1, (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ∧
      (∀ a ∈ P.support, offPairWeight m j₁ j₂ p b ≤ offPairWeight m j₁ j₂ p a) ∧ pairSplitCoeff m j₁ j₂ K b P ≠ 0)

end ArithmeticCore.Roth2.Subspace2
