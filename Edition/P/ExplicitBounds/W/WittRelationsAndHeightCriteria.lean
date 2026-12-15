/- Reading edition
Defines polynomial specialization, Witt coordinate identities, and criteria for deriving
polynomial relations of bounded degree and coefficient height over number fields.
-/

import P.ExplicitBounds.L.LogJacobianSpecializationStatements
import P.ExplicitBounds.W.WittLiftsAndLocalTowerCriteria

noncomputable section

namespace ArithBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module Construction6
open _root_.StatementData (ht)

def evalParamsAndVars {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def evalAtRoot {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (evalParamsAndVars c x) Θ

def vanishesOnIdeal {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) :
    Prop :=
  ∀ g ∈ I, aeval c g = 0

def hasSmallHeightRelation {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧
    eval t H = 0

def negativeLocalLogSum {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) : ℝ :=
  -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) +
    ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure MonicEquationData (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace MonicEquationData

variable {γ σ ν ζ φ : Type} (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ)

def hasSimpleRootsOffDenominator (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S), vanishesOnIdeal I c →
    evalParamsAndVars c x 𝒜.D ≠ 0 → evalAtRoot c x Θ 𝒜.W = 0 →
    evalAtRoot c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def wittEvaluationIdentity (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (f : φ)
    (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ =>
        n) (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S)
    (Θ β : WittVector p S) (Z : CoordinateFamily p ζ S),
    let c' := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)
    (evalParamsAndVars c' x 𝒜.D).coeff 0 ≠ 0 → evalAtRoot c' x Θ 𝒜.W = 0 →
    (∀ i, evalParamsAndVars c' x 𝒜.D * Z i = evalAtRoot c' x Θ (𝒜.z f i)) →
    evalParamsAndVars c' x 𝒜.D * β = evalAtRoot c' x Θ (𝒜.β f) →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      β.coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _ Z R

def hasBoundedWittRelations (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p),
    vanishesOnIdeal I c →
    ∃ (m : ℕ) (Q A : Fin m → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n)
      (R : Fin m → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ =>
          n) (h : MvPolynomial σ (PrimeCoordinates.PrimeFieldClosure p)),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R i f ∈ weightAtMost p _ _ 1 k ∧ 𝒜.wittEvaluationIdentity p n c f (Q i) (R i f)

def smallHeightRelationCriterion (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishesOnIdeal I c →
      (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J → evalParamsAndVars c t 𝒜.D ≠ 0 →
      evalAtRoot c t ϑ 𝒜.W = 0 → (∀ f, evalAtRoot c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (evalAtRoot c t ϑ (𝒜.z (b w) i) / evalParamsAndVars c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (evalAtRoot c t ϑ (𝒜.z (a v) i) / evalParamsAndVars c t 𝒜.D) ≤ 1) →
      δ * J ≤ negativeLocalLogSum (fun f => evalAtRoot c t ϑ (𝒜.β f) / evalParamsAndVars c t 𝒜.D) a b →
      hasSmallHeightRelation e (r * J) fun l => t (.inl l)

end MonicEquationData

def heightCriterionFromWittRelations (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ),
    q 𝒜.W.natDegree → 0 < n → 𝒜.hasSimpleRootsOffDenominator I → 𝒜.hasBoundedWittRelations I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.smallHeightRelationCriterion I d e δ C

def satisfiesFrameIdentities {γ Φ B : Type} {s : ℕ} (𝓜 : FrameSpecialization γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    vanishesOnIdeal I c →
    IsUnit (evalParamsAndVars c T 𝓜.dl) → evalAtRoot c T Θ 𝓜.W = 0 →
    (∀ f, evalParamsAndVars c T 𝓜.dl * v f = evalAtRoot c T Θ (𝓜.el f)) →
    IsUnit (evalAtRoot c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.twistedBlock 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, evalParamsAndVars c (𝓜.parentCoords v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * evalParamsAndVars c (𝓜.parentCoords v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          evalParamsAndVars c (𝓜.parentCoords v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.twistedBlock β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.twistedBlock (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def hasRootAndInverseRepresentatives {γ Φ B : Type} {s : ℕ} (𝓜 : FrameSpecialization γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    vanishesOnIdeal I c → IsUnit (evalParamsAndVars c T 𝓜.dl) → evalAtRoot c T Θ 𝓜.W = 0 →
    (∀ f, evalParamsAndVars c T 𝓜.dl * v f = evalAtRoot c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * evalParamsAndVars c T 𝓜.dl = 1 ∧
      v e * evalAtRoot c T Θ (Polynomial.derivative 𝓜.W) = 1

def uniformFrameHeightCriterion (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : FrameSpecialization γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)), 0 < s → satisfiesFrameIdentities 𝓜 I → hasRootAndInverseRepresentatives 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishesOnIdeal I c →
          (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) →
          evalParamsAndVars c t 𝓜.dl ≠ 0 → evalAtRoot c t ϑ 𝓜.W = 0 →
          (∀ f, evalParamsAndVars c t 𝓜.dl * v f = evalAtRoot c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              ArithmeticCore.V.localHeightSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            hasSmallHeightRelation e (r * J) t

def reductionToFrameHeightCriterion : Prop := ∀ 𝒟, uniformFrameHeightCriterion 𝒟 → SmallHeightPolynomialRelation2 𝒟

end ArithBounds
