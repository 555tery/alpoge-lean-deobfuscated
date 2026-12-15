/- Reading edition
States the chart-level properties of p-derivations, including germ lifts, cotangent
coefficient decompositions, frame transport, projection functionals, minor invariance and
generic nonvanishing, each paired with its reduction.
-/

module
public import P.AbelianHeights.A.AlgebraicInputStatements
public import P.AbelianHeights.D.DifferentialDatumMorphismsAndMinors

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

def PDerivationExtends : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : DifferentialReductionData g n n' ι B S R K) (ε : R)
    (δ : B → R), IsPDerivation p 𝒟.base ε δ → ∀ c, ∃ δ' : S → K, IsPDerivation p 𝒟.red (algebraMap R K ε) δ' ∧
      (∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) ∧
      ∀ v ∈ 𝒟.baseAlg c, δ' v ∈ 𝒟.chart2 c

def DerivationExtensionReduction : Prop := SmoothPDerivationLift → PDerivationExtends

def CotangentCoefficientExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] [CharP A p]
    (𝒟 : DifferentialReductionData g n n' ι B S R K) (π : S →+* A) (h : S → A), IsPDerivation p π 0 h →
    (∀ b, h (algebraMap B S b) = 0) → ∃ γ : Fin g → A,
      (∀ v, h v = ∑ a, π (𝒟.baseDeriv a v) ^ p * γ a) ∧
      ∀ a (m : ℕ) (u v : Fin m → S),
        (∀ b, ∑ i, u i * 𝒟.baseDeriv b (v i) = if a = b then 1 else 0) →
          γ a = ∑ i, π (u i) ^ p * h (v i)

def CotangentCoefficientReduction : Prop := KaehlerFactorization → CotangentCoefficientExistence

def GermDeltaExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : DifferentialReductionData g n n' ι B S R K) (ε : R)
    (δ : B → R), IsPDerivation p 𝒟.base ε δ → ∃ δ' : S → K, 𝒟.IsCompatiblePDerivationLift p ε δ δ'

def GermDeltaReduction : Prop := PDerivationExtends → CotangentCoefficientExistence → GermDeltaExistence

def WittRelationsFromDelta : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : DifferentialReductionData g n n' ι B S R K) (ε : R)
    (δ : B → R) (δ' : S → K), 𝒟.IsCompatiblePDerivationLift p ε δ δ' → ∃ ϖ : Fin g → 𝒟.forms2, 𝒟.FrobeniusFrameCondition p ε δ ϖ

def WittRelationsReduction : Prop := DerivationCarryFormula → CotangentCoefficientExistence → WittRelationsFromDelta

def FrameTwistDecomposition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K B' S' R' K' I : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP K' p] [Fintype I]
    (𝒟 : DifferentialReductionData g n n' ι B S R K) (TargetDatum : DifferentialReductionData g n n' ι B' S' R' K') (φ : 𝒟.Morphism2 TargetDatum)
    (ε : I → R) (δ : I → B → R) (ϖ : I → Fin g → 𝒟.forms2) (ε' : R') (δ' : B → R')
    (basePoint10 : Fin g → TargetDatum.forms2) (t : I → R') (w : R'),
    (∀ i, 𝒟.FrobeniusFrameCondition p (ε i) (δ i) (ϖ i)) → φ.FrobeniusFrameCondition p ε' δ' basePoint10 →
    w * ε' = ∑ i, t i * φ.onBase2 (ε i) →
    (∀ b, w * δ' b = ∑ i, t i * φ.onBase2 (δ i b)) →
      ∀ a, ∃ z : TargetDatum.poleBoundedSubmodule2 n, w • ∑ c, φ.matrix c a ^ p • basePoint10 c =
        ∑ i, t i • φ.push (ϖ i a) + TargetDatum.derivVector z

def FrameTwistReduction : Prop := CotangentCoefficientExistence → FrameTwistDecomposition

def DerivationSpanInChart : Prop :=
  ∀ (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] (𝒟 : DifferentialReductionData g n n' ι B S R K) (E : Derivation R K K) (c : ι),
    (∀ z ∈ 𝒟.chart2 c, E z ∈ 𝒟.chart2 c) →
      ∃ l : Fin g → K, (∀ a, l a ∈ 𝒟.chart2 c) ∧ ∀ z, E z = ∑ a, l a * 𝒟.field a z

def ProjectionFunctionalExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : DifferentialReductionData g n n' ι B S R K),
    ∃ Ψ : Fin g → 𝒟.forms2 →ₗ[R] 𝒟.chart2 𝒟.origin, (∀ b z, Ψ b (𝒟.derivVector z) = 0) ∧
      ∀ ε δ ϖ, 𝒟.FrobeniusFrameCondition p ε δ ϖ → ∀ a b,
        Ψ b (ϖ a) = algebraMap R _ (if a = b then ε else 0)

def ProjectionFunctionalReduction : Prop := PthIterateDerivation → IteratedDerivationIdentity → DerivationSpanInChart → ProjectionFunctionalExistence

def MinorMatrixScaling : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : DifferentialReductionData g n n' ι B S R K) (μ : 𝒟.FormData J L)
    (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A)
    (N : Matrix (Fin g) (Fin g) A),
    μ.formDeterminant y β γ (fun a => ∑ c, N c a • u c) = N.det * μ.formDeterminant y β γ u

def MinorSpanInvariance : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : DifferentialReductionData g n n' ι B S R K)
    (μ : 𝒟.FormData J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), Module.rank R (𝒟.poleBoundedSubmodule2 n) ≤ r + 1 →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.evalForm2 y (𝒟.derivVector z))) →
      μ.formDeterminant y β γ u = μ.formDeterminant y β γ u'

def MinorSpanInvarianceReduction : Prop := DependentColumnsDetZero → MinorSpanInvariance

def GenericMinorNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] [Fintype L] [Fintype σ]
    [Field A] (𝒟 : DifferentialReductionData g n n' ι B S R K) (μ : 𝒟.FormData J L) (ε : R) (δ₀ : B → R)
    (δ : σ → B → R) (basePoint9 : Fin g → 𝒟.forms2) (ϖ : σ → Fin g → 𝒟.forms2) (y : R →+* A) (t : σ → A)
    (e : 𝒟.chart2 𝒟.origin →+* A) (β : Fin r → J), μ.HasDualBasis → 𝒟.FrobeniusFrameCondition p ε δ₀ basePoint9 →
    (∀ s, 𝒟.FrobeniusFrameCondition p 0 (δ s) (ϖ s)) → y ε ≠ 0 → (∀ a, e (algebraMap R _ a) = y a) →
    LinearIndependent A (fun b => μ.evalForm2 y (𝒟.derivVector (μ.func (β b)))) →
      ∃ γ, MvPolynomial.eval₂ y t (μ.polynomial β γ basePoint9 ϖ) ≠ 0

def GenericMinorReduction : Prop := ProjectionFunctionalExistence → IndependentMinorExistence → GenericMinorNonvanishing

def JacobianDeltaCorrection : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B R σ : Type) [CommRing B] [CommRing R] [CharP R p] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) (F : JacobianCoordinates ℤ f W) (π : B →+* R) (δ : B → R),
    IsPDerivation p π 1 δ →
      IsPDerivation p π (π W ^ p) (F.correctedDelta p π δ) ∧ (∀ i, IsPDerivation p π 0 (F.partialFrobenius p π i)) ∧
      (∀ j, F.correctedDelta p π δ (f j) = 0) ∧
      (∀ i j, F.partialFrobenius p π i (f j) = if i = j then π W ^ p else 0) ∧
      ∀ (A : Type) [CommRing A] [CharP A p] (x : R →+* A) (ε : A) (δ' : B → A),
        IsPDerivation p (x.comp π) ε δ' → ∀ b, x (π W) ^ p * δ' b =
          ε * x (F.correctedDelta p π δ b) + ∑ i, δ' (f i) * x (F.partialFrobenius p π i b)

def JacobianDeltaCorrectionReduction : Prop := KaehlerFactorization → JacobianDeltaCorrection

def TwistedDeltaTransport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : DifferentialReductionData g n n' ι B S R K)
    (Γ : 𝒟.Grading3) (φ : 𝒟.Morphism2 𝒟) (t : Rˣ) (z : R) (δ : B → R) (ϖ : Fin g → 𝒟.forms2),
    (∀ d, ∀ v ∈ Γ.degree d, φ.onFun (𝒟.red v) = ((t ^ d : Rˣ) : R) • 𝒟.red v) →
    𝒟.FrobeniusFrameCondition p 1 δ ϖ → ∃ δ' : B → R, IsPDerivation p (φ.onBase2.comp 𝒟.base) 1 δ' ∧
      (∀ b ∈ Γ.baseDegree 1, δ' b = (t : R) ^ p * δ b + z * 𝒟.base b ^ p) ∧ φ.FrobeniusFrameCondition p 1 δ' ϖ

def TwistedDeltaTransportReduction : Prop := WittLiftRingExists → DerivationCarryFormula → TwistedDeltaTransport

def LatticeDescription : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [IsDomain R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : DifferentialReductionData g n n' ι B S R K)
    (TargetDatum : DifferentialReductionData g n n' ι B' S' R' K') (φ : 𝒟.Morphism2 TargetDatum) (μ : 𝒟.FormData J L)
    (μ' : TargetDatum.FormData J L) (u v : R') (f : σ → B) (W : B) (F : JacobianCoordinates ℤ f W) (δ : B → R)
    (basePoint9 : Fin g → 𝒟.forms2) (ϖ : σ → Fin g → 𝒟.forms2) (δ' : B → R') (basePoint10 : Fin g → TargetDatum.forms2)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R' (TargetDatum.poleBoundedSubmodule2 n) ≤ r + 1 →
    μ.FormsCompatible μ' φ u v → IsPDerivation p 𝒟.base 1 δ → 𝒟.hasWittPair p F δ basePoint9 ϖ →
    IsPDerivation p (φ.onBase2.comp 𝒟.base) 1 δ' → φ.FrobeniusFrameCondition p 1 δ' basePoint10 →
      MvPolynomial.eval₂ φ.onBase2 (fun i => δ' (f i)) (μ.polynomial β γ basePoint9 ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.onBase2 (𝒟.base W) ^ (p * g) *
          μ'.formDeterminant (RingHom.id R') β γ fun a => μ'.evalForm2 (RingHom.id R') (basePoint10 a)

def ClassValueMatchReduction : Prop := JacobianDeltaCorrection → FrameTwistDecomposition → MinorMatrixScaling → MinorSpanInvariance → LatticeDescription

def FrameChangeAgreement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [IsDomain R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : DifferentialReductionData g n n' ι B S R K) (μ : 𝒟.FormData J L)
    (f f' : σ → B) (W W' : B) (F : JacobianCoordinates ℤ f W) (F' : JacobianCoordinates ℤ f' W') (δ : B → R)
    (basePoint9 weight7 : Fin g → 𝒟.forms2) (ϖ basePoint10 : σ → Fin g → 𝒟.forms2) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R (𝒟.poleBoundedSubmodule2 n) ≤ r + 1 →
    IsPDerivation p 𝒟.base 1 δ → 𝒟.hasWittPair p F δ basePoint9 ϖ → 𝒟.hasWittPair p F' δ weight7 basePoint10 →
    IsPDerivation p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * MvPolynomial.eval₂ y (fun i => η (f i)) (μ.polynomial β γ basePoint9 ϖ) =
        y (𝒟.base W) ^ (p * g) *
          MvPolynomial.eval₂ y (fun i => η (f' i)) (μ.polynomial β γ weight7 basePoint10)

def FrameChangeAgreementReduction : Prop := JacobianDeltaCorrection → FrameTwistDecomposition → MinorMatrixScaling → MinorSpanInvariance → FrameChangeAgreement

end ArithmeticCore.AbelianHeights2.SlotRelation
