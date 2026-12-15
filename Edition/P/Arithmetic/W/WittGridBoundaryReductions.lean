/- Reading edition
Defines bounded Witt polynomial representations and reduction statements connecting
specialization on algebraic models to height estimates for transcendence basis
coordinates.
-/

import P.Vojta.A.AuxiliaryTowerCriterionAssembly
import P.Vojta.D.DifferentialModelAssembly

noncomputable section
namespace ArithmeticCore.GridBoundary
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData V
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open ArithmeticCore.UniformSelection.Core (ImportedModel)

def normalizedWittEval {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (β : WittVector p S)
    (R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n) (z : CoordinateFamily p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (PrimeFieldClosure p) _ z R

def boundedFrobeniusRepresentation {γ σ ν ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (PrimeFieldClosure p), VanishesOnIdeal I c →
    ∃ (m : ℕ) (A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n) (R : Fin m → φ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n)
      (h : MvPolynomial σ (PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R i f ∈ weightAtMost p _ _ 1 k) ∧
      ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S) (Θ : WittVector p S)
        (β : φ → WittVector p S) (Z : φ → CoordinateFamily p ζ S), let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
        (evaluationHom2 c' x 𝒜.D).coeff 0 ≠ 0 → evalCoeffPoly c' x Θ 𝒜.W = 0 →
        (∀ f i, evaluationHom2 c' x 𝒜.D * Z f i = evalCoeffPoly c' x Θ (𝒜.z f i)) →
        (∀ f, evaluationHom2 c' x 𝒜.D * β f = evalCoeffPoly c' x Θ (𝒜.β f)) →
        ∃ q : Fin m → S, (∀ i f, q i = normalizedWittEval (β f) (R i f) (Z f)) ∧
          ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ h) =
            ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i

def periodBoundForDegrees (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.Unramified2 I → boundedFrobeniusRepresentation 𝒜 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.SmallHeightRelationBound I d e δ C
def linearPeriodBoundReduction2 : Prop := PrimeSelectionBoundExists → periodBoundForDegrees (· = 1)
def generalPeriodBoundFromLinear : Prop := periodBoundForDegrees (· = 1) → periodBoundForDegrees fun _ => True

def modelVanishingTransfer : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)), ModelRelationsHold 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeFieldClosure p)) (Q : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n), VanishesOnIdeal I c →
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S),
      WittConstruction.IsPoint2 𝓜 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ v → ev (PrimeFieldClosure p) _ v Q = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S),
      WittConstruction.IsPoint2 𝓜 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ v → ev (PrimeFieldClosure p) _ v Q = 0

def modelHomogeneousWitnesses {γ Φ B ψ ζ : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (β : ψ → Φ) (z : ψ → ζ → Option Φ)
    (p : ℕ) [Fact p.Prime] (n k : ℕ) (c : γ → WittVector p (PrimeFieldClosure p)) : Prop :=
  ∃ (m : ℕ) (R : Fin m → ψ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n), (∀ i f, R i f ∈ weightAtMost p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S),
      WittConstruction.IsPoint2 𝓜 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ v →
      ∃ q : Fin m → S, (∀ i f, q i = normalizedWittEval (v (β f)) (R i f) fun j => (z f j).elim 0 v) ∧
        (Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T) → q ≠ 0)

def modelFrobeniusRepresentation : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype Φ] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n : ℕ),
  ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (PrimeFieldClosure p), VanishesOnIdeal I c → modelHomogeneousWitnesses 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ weightAtMost p _ _ 1 e ∧ ∀ f, R i f ∈ weightAtMost p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S),
          WittConstruction.IsPoint2 𝓜 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = normalizedWittEval (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (PrimeFieldClosure p) _ T (wittFrobeniusSubstitution p (fun _ : Fin s => n) _ h) = ∑ i, ev (PrimeFieldClosure p) _ T (A i) * q i
def modelRepresentationReduction : Prop :=
  modelVanishingTransfer → WittConstruction.GeometricLiftBound → WittConstruction.HomogeneousClearing → WittConstruction.EliminationBounds → modelFrobeniusRepresentation

def specializedHomogeneousWitnesses (X : DerivationFrame) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  ∃ (S G : Finset X.K), (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (PrimeFieldClosure p),
    ∃ (m : ℕ) (R : Fin m → ψ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n), (∀ i f, R i f ∈ weightAtMost p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeFieldClosure p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ G, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = normalizedWittEval (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def gridBoundaryHeightStatement : Prop := ∀ (X : DerivationFrame) (ψ ζ : Type) [Fintype ψ] [Fintype ζ] (β : ψ → X.K) (z : ψ → ζ → X.K)
  (n k : ℕ), 0 < n → (∀ f, β f ≠ 0) → specializedHomogeneousWitnesses X β z n k →
    ∃ S G : Finset X.K, (∀ y ∈ S, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E], finrank ℚ E = d → ∀ (y : RationalPoint2 X.K E) (J : ℝ) (a : InfinitePlace E → ψ)
        (b : FinitePlace E → ψ), (∀ g ∈ G, g ∈ y.A) → 1 + Real.log |(discr E : ℝ)| ≤ ρ * J →
        (∀ g ∈ S, ht (y.val g) ≤ ρ * J) → (∀ g ∈ G, ht (y.val g) ≤ C * J) →
        (∀ (w : FinitePlace E) j, w (y.val (z (b w) j)) ≤ 1) → (∀ (w : InfinitePlace E) j, w (y.val (z (a w) j)) ≤ 1) →
        δ * J ≤ negativeLocalLogSum (fun f => y.val (β f)) a b → HasBoundedRelation e (r * J) fun i => y.val (X.T i)
def existsUniversalModel : Prop := ∀ (X : DerivationFrame) (γ : Type) (c : γ → X.K) (G : Finset X.K), 0 < X.s →
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ImportedModel γ X.s Φ Unit) (ϑ : X.K)
    (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A) (hWitness : ∀ f, v f ∈ A),
    ModelRelationsHold 𝓜 (Derivations2.differenceChartEquations c) ∧ HasCoordinateWitnesses 𝓜 (Derivations2.differenceChartEquations c) ∧ WittConstruction.IsPoint2 𝓜 c X.T ϑ v ∧
    (∀ g ∈ G, g = 0 ∨ ∃ f, v f = g) ∧
    ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), VanishesOnIdeal (Derivations2.differenceChartEquations c) c' →
      WittConstruction.IsPoint2 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, hWitness f⟩ = v' f
def gridBoundaryHeightReduction : Prop :=
  existsUniversalModel → modelFrobeniusRepresentation → AuxiliaryTower.selectedPlaceHeightBound → (periodBoundForDegrees fun _ => True) → gridBoundaryHeightStatement

end ArithmeticCore.GridBoundary
