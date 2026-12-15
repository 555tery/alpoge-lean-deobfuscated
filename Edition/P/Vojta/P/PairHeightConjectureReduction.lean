/- Reading edition
Defines the logarithmic Jacobian determinant, place sums, derivation frames, and transfer
statements, then combines prime selection, dual derivations, contraction, and transfer
gates to derive the pair height conjecture and its uniform version.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds
public import P.AdditionalResults.U.UniformNumberFieldAbcStatements
public import P.Arithmetic.E.ExposureRuleSystemsAndValuations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V
open NumberField Height Module StatementData

def logJacobianDet {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det

structure RationalPoint2 (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def RationalPoint2.val {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def placeLogSum {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure DerivationFrame : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  finiteSet : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] DerivationFrame.field DerivationFrame.charZero

def PrimeSelectionBoundExists : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ J₀ Q : ℕ, NumberFieldPrimeSelectionBound d ι κ n s k J₀ Q

def DualDerivationsExist : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
  IsTranscendenceBasis κ T →
    ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

def JacobianContractionBound : Prop := ∀ (X : DerivationFrame) (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (shiftDerivation : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
  (∀ a, logJacobianDet shiftDerivation (u a) ≠ 0) →
    ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : RationalPoint2 X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (logJacobianDet X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (logJacobianDet shiftDerivation (u a)))) ≤ N * μ * w (z.val (logJacobianDet X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (logJacobianDet shiftDerivation (u a)))) ≤ μ * w (z.val (logJacobianDet X.D (ι ∘ u a ∘ e))))

def TransferCertificate (𝒟 : Set ℕ) : Prop := ∀ (X : DerivationFrame), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, logJacobianDet X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : RationalPoint2 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def LogJacobianHeightBound3 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.logJacobian2 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : RationalPoint2 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def PairHeightBoundOnDegrees (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm2 m k (f i)) →
  ∀ ε > 0, ∃ U : P.SpecializationModel f, ∀ d ∈ 𝒟, ∃ C : ℝ, P.SpecializationHeightBound m k U d ε fun L => C * (1 + L)

def TransferPerDegreeGate : Prop := PrimeSelectionBoundExists → ∀ d, TransferCertificate {d}
def TransferAllDegreesGate : Prop := PrimeSelectionBoundExists → TransferCertificate Set.univ
def TowerHeightBound : Prop := DualDerivationsExist → JacobianContractionBound → ∀ 𝒟, TransferCertificate 𝒟 → LogJacobianHeightBound3 𝒟 fun C L => C * (1 + L)
def HeightToPairBoundStep : Prop := ∀ 𝒟, (LogJacobianHeightBound3 𝒟 fun C L => C * (1 + L)) → PairHeightBoundOnDegrees 𝒟
def AdditiveErrorToSharpBound : Prop := (∀ d, LogJacobianHeightBound3 {d} fun C L => L + C) → SharpDiscriminantPairHeightBound
def PairConjectureToConductor : Prop := PairHeightConjecture → UnboundedSpecializationConductor
def PairConjectureConsequence : Prop := PairHeightConjecture → GeneralizedAbcConjecture
def ConductorConsequence : Prop := UnboundedSpecializationConductor → HypersurfaceNonDensity
def CombinedConsequences : Prop := (PairHeightConjecture → Uniform3) ∧ (SharpDiscriminantPairHeightBound → UniformNumberFieldAbc)

theorem pair_height_conjecture_of_ingredients (hBase47 : PrimeSelectionBoundExists) (dual : DualDerivationsExist) (contraction : JacobianContractionBound) (gate : TransferPerDegreeGate)
    (sectionFamily_exists : TowerHeightBound) (toChartAtlas : HeightToPairBoundStep) : PairHeightConjecture := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := toChartAtlas _ (sectionFamily_exists dual contraction _ (gate hBase47 d)) P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d rfl
  ⟨U, C, hC⟩

theorem uniform_result_of_ingredients (hBase47 : PrimeSelectionBoundExists) (dual : DualDerivationsExist) (contraction : JacobianContractionBound) (gate : TransferAllDegreesGate)
    (sectionFamily_exists : TowerHeightBound) (toChartAtlas : HeightToPairBoundStep) : UniformModelPairHeightConjecture := fun P m k N f hf ε hε =>
  let ⟨U, hU⟩ := toChartAtlas _ (sectionFamily_exists dual contraction _ (gate hBase47)) P m k N f hf ε hε
  ⟨U, fun d => hU d trivial⟩

end ArithmeticCore.V
