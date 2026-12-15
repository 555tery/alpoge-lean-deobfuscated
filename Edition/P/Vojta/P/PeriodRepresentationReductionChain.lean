/- Reading edition
Defines unramified and Witt coordinate period representations with bounded relations and
small height statements, and chains independence, covering, model and field transfer steps
into the final transfer and height results.
-/

module
public import P.Vojta.P.PairHeightConjectureReduction
public import P.Arithmetic.W.WittCertificateAuxiliaryPolynomialCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.V
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData
open ArithmeticCore.UniformSelection.Core (ImportedModel)

def evaluationHom2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def evalCoeffPoly {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (evaluationHom2 c x) Θ

def VanishesOnIdeal {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop := ∀ g ∈ I, aeval c g = 0

def HasBoundedRelation {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def negativeLocalLogSum {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure PeriodRepresentation (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace PeriodRepresentation
variable {γ σ ν ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)

def Unramified2 (I : Ideal (MvPolynomial γ ℤ)) : Prop := ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  VanishesOnIdeal I c → evaluationHom2 c x 𝒜.D ≠ 0 → evalCoeffPoly c x Θ 𝒜.W = 0 → evalCoeffPoly c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def CoordDual (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (f : φ)
    (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S) (Θ β : WittVector p S)
    (Z : CoordinateFamily p ζ S), let c' := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)
    (evaluationHom2 c' x 𝒜.D).coeff 0 ≠ 0 → evalCoeffPoly c' x Θ 𝒜.W = 0 →
    (∀ i, evaluationHom2 c' x 𝒜.D * Z i = evalCoeffPoly c' x Θ (𝒜.z f i)) → evaluationHom2 c' x 𝒜.D * β = evalCoeffPoly c' x Θ (𝒜.β f) →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _ Z R

def HasBoundedCoordDualDecomposition (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p), VanishesOnIdeal I c →
    ∃ (m : ℕ) (Q A : Fin m → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (R : Fin m → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => n)
      (h : MvPolynomial σ (PrimeCoordinates.PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R i f ∈ weightAtMost p _ _ 1 k ∧ 𝒜.CoordDual p n c f (Q i) (R i f)

def SmallHeightRelationBound (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → evaluationHom2 c t 𝒜.D ≠ 0 → evalCoeffPoly c t ϑ 𝒜.W = 0 → (∀ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalCoeffPoly c t ϑ (𝒜.z (b w) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalCoeffPoly c t ϑ (𝒜.z (a v) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
      δ * J ≤ negativeLocalLogSum (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b →
      HasBoundedRelation e (r * J) fun l => t (.inl l)
end PeriodRepresentation

def RepresentationRelationsHold (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.Unramified2 I → 𝒜.HasBoundedCoordDualDecomposition I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.SmallHeightRelationBound I d e δ C

def ModelRelationsHold {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), VanishesOnIdeal I c →
    IsUnit (evaluationHom2 c T 𝓜.dl) → evalCoeffPoly c T Θ 𝓜.W = 0 → (∀ f, evaluationHom2 c T 𝓜.dl * v f = evalCoeffPoly c T Θ (𝓜.el f)) →
    IsUnit (evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.twistedBlock 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, evaluationHom2 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * evaluationHom2 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * evaluationHom2 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.twistedBlock β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.twistedBlock (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def HasCoordinateWitnesses {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), VanishesOnIdeal I c →
    IsUnit (evaluationHom2 c T 𝓜.dl) → evalCoeffPoly c T Θ 𝓜.W = 0 → (∀ f, evaluationHom2 c T 𝓜.dl * v f = evalCoeffPoly c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * evaluationHom2 c T 𝓜.dl = 1 ∧ v e * evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W) = 1

def SmallAuxPolynomialOfPlaceLogJacobianSum (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 → (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ placeLogSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            HasBoundedRelation e (r * J) t

def TrivialCaseReduction : Prop := PrimeSelectionBoundExists → RepresentationRelationsHold (· = 1)
def MainTheorem : Prop := RepresentationRelationsHold (· = 1) → RepresentationRelationsHold fun _ => True
def ModelReductionStep : Prop := (RepresentationRelationsHold fun _ => True) → SmallAuxPolynomialOfPlaceLogJacobianSum Set.univ
def FieldTransferStep : Prop := ∀ 𝒟, SmallAuxPolynomialOfPlaceLogJacobianSum 𝒟 → TransferCertificate 𝒟

theorem transfer_gate_of_reduction_steps (independence : TrivialCaseReduction) (cover : MainTheorem) (model : ModelReductionStep) (field : FieldTransferStep) :
    TransferAllDegreesGate := fun arg2 => field _ (model (cover (independence arg2)))

theorem pair_height_of_uniform_pair_height (h : UniformModelPairHeightConjecture) : PairHeightConjecture := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := h P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d
  ⟨U, C, hC⟩

end ArithmeticCore.V
