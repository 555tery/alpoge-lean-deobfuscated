/- Reading edition
Defines explicit bounds and reductions connecting Noether normalization and algebraic
dependence to Bézout identities, uniform solvability certificates, and solutions of
bounded height.
-/

module
public import P.Vojta.A.ArithmeticHeightConjectureForms

@[expose] public section

noncomputable section
namespace ArithmeticCore.HeightGrowth
open MvPolynomial StatementData ArithmeticCore.V.Vojta
open Fintype (card)

def bezoutDegreeBound (M g : ℕ) : ℕ := (M + 2) * (g + 1) ^ (M + 2)

def certificateBound (M g : ℕ) : ℕ := (g + M + 3) ^ (4 * (M + 2) ^ 3)

def exceptionalRelationBound2 (M g : ℕ) : ℕ := certificateBound (M + 1) (certificateBound M g)

def NoetherNormalization2 : Prop := ∀ (K A ι : Type) [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
  (z : ι → A), Algebra.adjoin K (Set.range z) = ⊤ → ∃ (n : ℕ) (ψ : Fin n → A), AlgebraicIndependent K ψ ∧
    (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) A

def AlgebraicDependenceBound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (g : ℕ) (f : Option ι → MvPolynomial ι K), 0 < g →
  (∀ o, (f o).totalDegree ≤ g) → ∃ W : MvPolynomial (Option ι) K, W ≠ 0 ∧
    W.totalDegree ≤ (card ι + 1) * g ^ card ι ∧ aeval f W = 0

def EffectiveNullstellensatz : Prop := ∀ (K ι κ : Type) [Field K] [Infinite K] [Fintype ι] [Fintype κ] (g : ℕ)
  (f : κ → MvPolynomial ι K), (∀ i, (f i).totalDegree ≤ g) → (∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) →
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ bezoutDegreeBound (card ι) g) ∧ ∑ i, h i * f i = 1

def HasCommonZeroAt {γ ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω) : Prop :=
  ∃ y : ι → Ω, ∀ i, aeval (Sum.elim c y) (Y i) = 0

def ConstructibleSolvability : Prop := ∀ (γ ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω), card ι ≤ M → (∀ i, Bounded2 g (Y i)) →
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), Bounded2 (certificateBound M g - 1) μ ∧ aeval c μ ≠ 0 ∧
      (∀ r ∈ R, Bounded2 (certificateBound M g) r ∧ aeval c r = 0) ∧
      ∀ (Ω' : Type) [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω'] (c' : γ → Ω'), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        (HasCommonZeroAt Y c' ↔ HasCommonZeroAt Y c)

def SmallHeightSolutionExists : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [NumberField F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, Bounded2 g (Y i)) →
  HasCommonZeroAt Y (algebraMap F (AlgebraicClosure F) ∘ c) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (y : ι → E), Module.finrank F E ≤ certificateBound M g ^ M ∧ (∀ l, ht (y l) ≤ certificateBound M g ^ 3 * (1 + ∑ j, ht (c j))) ∧
      ∀ i, aeval (Sum.elim (algebraMap F E ∘ c) y) (Y i) = 0

def HeightTransfer2 : Prop := ∀ (σ γ ι κ κ' : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Fintype κ'] (M g : ℕ)
  (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card γ ≤ M → card ι ≤ M →
  (∀ i, Bounded2 g (V i)) → (∀ i, Bounded2 g (Y i)) →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), AlgebraicIndependent ℚ t →
    (∀ i, aeval (Sum.elim t c) (V i) = 0) → HasCommonZeroAt Y c) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), (∀ i, aeval (Sum.elim t c) (V i) = 0) →
    Exceptional2 (exceptionalRelationBound2 M g) t ∨ HasCommonZeroAt Y c

def NullstellensatzFromDependence : Prop := NoetherNormalization2 → AlgebraicDependenceBound → EffectiveNullstellensatz
def CertificateFromNullstellensatz : Prop := EffectiveNullstellensatz → ConstructibleSolvability
def ConstructibleImpliesSmallSolution : Prop := ConstructibleSolvability → SmallHeightSolutionExists
def ConstructibleImpliesHeightTransfer : Prop := ConstructibleSolvability → HeightTransfer2

end ArithmeticCore.HeightGrowth
