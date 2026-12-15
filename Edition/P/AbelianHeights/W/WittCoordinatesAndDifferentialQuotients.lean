/- Reading edition
Defines separating transcendence bases, Cartier operator axioms, Witt polynomial
coordinates and quotient spaces encoding first Witt coordinate values and their partial
derivatives.
-/

module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

section Field

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def IsSeparatingTranscendenceBasis {ι : Type} (x : ι → K) : Prop :=
  IsTranscendenceBasis k x ∧ Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K


def pBasisExpansion {R : Type} [CommRing R] (p : ℕ) {g : ℕ} (x : Fin g → R)
    (c : (Fin g → Fin p) → R) : R :=
  ∑ a, c a ^ p * ∏ j, x j ^ (a j : ℕ)

variable (p : ℕ) (K)

structure IsCartierOperator (C : Ω[K⁄k] →+ Ω[K⁄k]) : Prop where
  pLinear : ∀ (f : K) (ω : Ω[K⁄k]), C (f ^ p • ω) = f • C ω
  map_exact : ∀ f : K, C (KaehlerDifferential.D k K f) = 0
  cartierD : ∀ f : K,
    C (f ^ (p - 1) • KaehlerDifferential.D k K f) = KaehlerDifferential.D k K f

end Field

section BasicSection

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (σ : Type)

def twoCoordinateWittVariable (j : σ) : WittVector p (MvPolynomial (σ × Fin 2) k) :=
  WittVector.mk p fun n => if n = 0 then X (j, 0) else if n = 1 then X (j, 1) else 0

variable {σ}

def wittCoordinatePolynomial (F : MvPolynomial σ (WittVector p k)) (n : ℕ) : MvPolynomial (σ × Fin 2) k :=
  (eval₂ (WittVector.map (C : k →+* MvPolynomial (σ × Fin 2) k)) (twoCoordinateWittVariable p k σ) F).coeff n

def correctedWittPartial (j : σ) (P : MvPolynomial (σ × Fin 2) k) : MvPolynomial (σ × Fin 2) k :=
  pderiv (j, 0) P - X (j, 0) ^ (p - 1) * pderiv (j, 1) P

def renameToZerothCoordinate (P : MvPolynomial σ k) : MvPolynomial (σ × Fin 2) k :=
  rename (fun j => (j, (0 : Fin 2))) P

def wittConstantCoeffReduction (F : MvPolynomial σ (WittVector p k)) : MvPolynomial σ k :=
  map (WittVector.constantCoeff : WittVector p k →+* k) F

end BasicSection


section Module

variable (p : ℕ) [Fact p.Prime] (k : Type) {K σ κ : Type} [Field k] [Field K] [Algebra k K]

def zeroExtendedPoint (ξ : σ → K) : σ × Fin 2 → K := fun v => if v.2 = 0 then ξ v.1 else 0

def wittFirstCoordinateLinearization (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K × (σ → K) :=
  (aeval (zeroExtendedPoint ξ) (wittCoordinatePolynomial p k F 1),
    fun j => aeval (zeroExtendedPoint ξ) (pderiv (j, 1) (wittCoordinatePolynomial p k F 1)))

def wittRelationSpan (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Submodule K (K × (σ → K)) :=
  Submodule.span K (Set.range fun i => wittFirstCoordinateLinearization p k ξ (G i))

abbrev WittRelationQuotient (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (K × (σ → K)) ⧸ wittRelationSpan p k ξ G

def scalarToWittQuotient (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    K →ₗ[K] WittRelationQuotient p k ξ G :=
  (wittRelationSpan p k ξ G).mkQ ∘ₗ LinearMap.inl K K (σ → K)

def wittPolynomialClass (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k))
    (F : MvPolynomial σ (WittVector p k)) : WittRelationQuotient p k ξ G :=
  Submodule.Quotient.mk (wittFirstCoordinateLinearization p k ξ F)

abbrev WittGradientQuotient (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (σ → K) ⧸ (wittRelationSpan p k ξ G).map (LinearMap.snd K K (σ → K))

def wittGradientProjection (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    WittRelationQuotient p k ξ G →ₗ[K] WittGradientQuotient p k ξ G :=
  Submodule.mapQ _ _ (LinearMap.snd K K (σ → K)) (Submodule.le_comap_map _ _)

def residueGradient2 (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : σ → K :=
  fun j => aeval ξ (pderiv j (wittConstantCoeffReduction p k F))

def evalWittReduction (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K :=
  aeval ξ (wittConstantCoeffReduction p k F)

structure IsRegularPresentation [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Prop where
  adjoinTop : IntermediateField.adjoin k (Set.range ξ) = ⊤
  vanishes2 : ∀ i, evalWittReduction p k ξ (G i) = 0
  independent : LinearIndependent K fun i => residueGradient2 p k ξ (G i)
  relations : ∀ b : σ → K, ∑ j, b j • KaehlerDifferential.D k K (ξ j) = 0 ↔
    b ∈ Submodule.span K (Set.range fun i => residueGradient2 p k ξ (G i))

variable [Fintype σ]

def correctedWittDifferential (ξ : σ → K) (v : K × (σ → K)) : Ω[K⁄k] × (σ → Ω[K⁄k]) :=
  (KaehlerDifferential.D k K v.1 - ∑ j, (v.2 j * ξ j ^ (p - 1)) • KaehlerDifferential.D k K (ξ j),
    fun j => KaehlerDifferential.D k K (v.2 j))

end Module

end ArithmeticCore.AbelianHeights2
