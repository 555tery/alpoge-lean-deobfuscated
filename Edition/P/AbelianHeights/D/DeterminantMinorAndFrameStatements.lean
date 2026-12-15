/- Reading edition
States Prop-level claims about Laplace-type minor vanishing, invariance of coefficient
minors modulo regular evaluations, rank bounds forcing minors to vanish, frame-change
invariance and polynomial identity over infinite fields.
-/

module
public import P.AbelianHeights.P.PDerivationChartStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

def DifferentialReductionData.FormData.FormRankAtMost {g n n' : ℕ} {ι B S R K J L : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : DifferentialReductionData g n n' ι B S R K}
    (μ : 𝒟.FormData J L) (r : ℕ) : Prop :=
  ∀ (z : Fin (r + 1) → 𝒟.poleBoundedSubmodule2 n) (γ : Fin (r + 1) → L),
    (Matrix.of fun i j => μ.form (γ i) (𝒟.derivVector (z j))).det = 0

def laplaceMinorVanishing : Prop :=
  ∀ (A κ η : Type) [CommRing A] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (j : η ↪ κ) (M : Matrix κ κ A),
    (∀ ρ : η → κ, (M.submatrix ρ j).det = 0) → M.det = 0

def coefficientMinorModSpan : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : DifferentialReductionData g n n' ι B S R K)
    (μ : 𝒟.FormData J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), μ.FormRankAtMost r →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.evalForm2 y (𝒟.derivVector z))) →
      μ.formDeterminant y β γ u = μ.formDeterminant y β γ u'

def laplaceImpliesMinorInvariance : Prop := laplaceMinorVanishing → coefficientMinorModSpan

def rankBoundImpliesMinorsVanish : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : DifferentialReductionData g n n' ι B S R K) (μ : 𝒟.FormData J L),
    Module.rank R (𝒟.poleBoundedSubmodule2 n) ≤ r + 1 → μ.FormRankAtMost r

def DeterminantTransformationLaw : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : DifferentialReductionData g n n' ι B S R K)
    (TargetDatum : DifferentialReductionData g n n' ι B' S' R' K') (φ : 𝒟.Morphism2 TargetDatum) (μ : 𝒟.FormData J L)
    (μ' : TargetDatum.FormData J L) (u v : R') (f : σ → B) (W : B) (F : JacobianCoordinates ℤ f W) (δ : B → R)
    (basePoint9 : Fin g → 𝒟.forms2) (ϖ : σ → Fin g → 𝒟.forms2) (δ' : B → R') (basePoint10 : Fin g → TargetDatum.forms2)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ'.FormRankAtMost r →
    μ.FormsCompatible μ' φ u v → IsPDerivation p 𝒟.base 1 δ → 𝒟.hasWittPair p F δ basePoint9 ϖ →
    IsPDerivation p (φ.onBase2.comp 𝒟.base) 1 δ' → φ.FrobeniusFrameCondition p 1 δ' basePoint10 →
      eval₂ φ.onBase2 (fun i => δ' (f i)) (μ.polynomial β γ basePoint9 ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.onBase2 (𝒟.base W) ^ (p * g) *
          μ'.formDeterminant (RingHom.id R') β γ fun a => μ'.evalForm2 (RingHom.id R') (basePoint10 a)

def wedgeEvaluationAssembly : Prop := JacobianDeltaCorrection → FrameTwistDecomposition → MinorMatrixScaling → coefficientMinorModSpan → DeterminantTransformationLaw

def frameChangeInvariance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : DifferentialReductionData g n n' ι B S R K) (μ : 𝒟.FormData J L)
    (f f' : σ → B) (W W' : B) (F : JacobianCoordinates ℤ f W) (F' : JacobianCoordinates ℤ f' W') (δ : B → R)
    (basePoint9 weight7 : Fin g → 𝒟.forms2) (ϖ basePoint10 : σ → Fin g → 𝒟.forms2) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ.FormRankAtMost r →
    IsPDerivation p 𝒟.base 1 δ → 𝒟.hasWittPair p F δ basePoint9 ϖ → 𝒟.hasWittPair p F' δ weight7 basePoint10 →
    IsPDerivation p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * eval₂ y (fun i => η (f i)) (μ.polynomial β γ basePoint9 ϖ) =
        y (𝒟.base W) ^ (p * g) * eval₂ y (fun i => η (f' i)) (μ.polynomial β γ weight7 basePoint10)

def frameInvarianceAssembly : Prop :=
  JacobianDeltaCorrection → FrameTwistDecomposition → MinorMatrixScaling → coefficientMinorModSpan → frameChangeInvariance

def polyEqOfEvalEqInfinite : Prop :=
  ∀ (k G σ : Type) [Field k] [Infinite k] [CommRing G] [Algebra k G] (P Q : MvPolynomial σ G),
    (∀ t : σ → k, eval (fun i => algebraMap k G (t i)) P = eval (fun i => algebraMap k G (t i)) Q)
      → P = Q

def TranslationInvarianceSpecializes : Prop :=
  ∀ (k T σ : Type) [Field k] [Infinite k] [CommRing T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T), (∀ z : k, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def TranslationInvarianceReduction : Prop := polyEqOfEvalEqInfinite → TranslationInvarianceSpecializes

end ArithmeticCore.AbelianHeights2.SlotRelation
