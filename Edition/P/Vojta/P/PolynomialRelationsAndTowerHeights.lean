/- Reading edition
Defines conditions excluding exceptional specializations and combines height comparisons,
generic derivation frames and induction on algebraic dependence to derive the tower height
bound.
-/

module
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.SmallHeight
open NumberField Height Module StatementData MvPolynomial

structure Frames2 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  jacobian_det_ne_zero2 : ∀ β, P.logJacobian2 (u β) ≠ 0

attribute [instance] Frames2.fintype

def scale_transfer_props (P : Pair) {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def IsOpenLocusPoint {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def FiberTranscendenceDegreeLt {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), IsOpenLocusPoint I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def Dominates2 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace Frames2
variable {P : Pair} (𝒰 : Frames2 P)

abbrev Index2 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.Index2 → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.logJacobian2 (𝒰.u β))

def IsExceptionalPoint (ε ρ : ℝ) {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F) : Prop :=
  1 + Real.log |(discr F : ℝ)| ≤ ρ * scale_transfer_props P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    placeLogSum (fun β => z.val (P.logJacobian2 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b

def ExcludesExceptionalPoints (𝒟 : Set ℕ) (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index2) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.Index2) ℤ) : Prop :=
  ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (z : RationalPoint2 P.K F) (c : γ → F), (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * scale_transfer_props P z) →
      IsOpenLocusPoint I h c (fun i => z.val (𝒰.gen i)) → ¬ 𝒰.IsExceptionalPoint ε ρ z

def FiberExclusionBound (𝒟 : Set ℕ) (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index2) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.Index2) ℤ),
    FiberTranscendenceDegreeLt I h s → 𝒰.ExcludesExceptionalPoints 𝒟 ε I h
end Frames2

def GeneratedFieldHeightBound : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (E : Finset K),
  (∀ f ∈ E, f ∈ IntermediateField.adjoin ℚ (Set.range y)) → ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K F), (∀ g ∈ G, g ∈ z.A) →
      ∀ f ∈ E, ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def HeightProductStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
  ∀ i, logHeight₁ (y i) ≤ logHeight y

def PlaceLogJacobianBound : Prop := ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
  (a : InfinitePlace F → B) (b : FinitePlace F → B), placeLogSum j u a b ≤ ∑ β, logHeight₁ (j β)

def numberFieldTransferStatement : Prop := ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
  [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F) (N : ℕ),
  ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
  (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β', (∀ i', ∃ i, u' β' i' = u β i) ∧
    w (ψ * j β) ≤ N * μ * w (j' β') ∧ (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
  ∀ a b, ∃ a' b', placeLogSum j u a b ≤ placeLogSum j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def OpenLocusPointLifting : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) (v : τ → K),
  IntermediateField.adjoin ℚ (Set.range v) = ⊤ → ∀ G : Finset K, ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧
    ∀ (F : Type) [Field F] (v' : τ → F), (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
      ∃ z : RationalPoint2 K F, (∀ g ∈ G, g ∈ z.A) ∧ ∀ i, z.val (v i) = v' i

def OpenLocusAlgebraicityTransfer : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ τ' : Type) [Finite τ] (v : τ → K) (T : τ' → τ),
  (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v ∘ T))) (v i)) →
    ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧ ∀ (L : Type) [Field L] [CharZero L] (v' : τ → L),
      (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
        ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ T))) (v' i)

def AlgebraicDependenceTransfer : Prop := ∀ (κ L : Type) [Field κ] [Field L] [Algebra κ L] (s : ℕ) (t y : Fin s → L),
  ¬ AlgebraicIndependent κ t → (∀ i, IsAlgebraic (IntermediateField.adjoin κ (Set.range t)) (y i)) →
    ¬ AlgebraicIndependent κ y

def GenericDerivationFrameExistence : Prop := ∀ (K₀ : Type) [Field K₀] [CharZero K₀] (γ σ : Type) [Finite γ] [Finite σ] (e : σ → K₀),
  IntermediateField.adjoin ℚ (Set.range e) = ⊤ → ∀ I : Ideal (MvPolynomial (γ ⊕ σ) ℤ), I.IsPrime → Dominates2 I e →
    ∃ (X : DerivationFrame) (c : γ → X.K) (ι : K₀ →+* X.K) (T : Fin X.s → σ),
      X.κ = IntermediateField.adjoin ℚ (Set.range c) ∧ X.T = ι ∘ e ∘ T ∧
      IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ e))) = ⊤ ∧
      ∀ f, aeval (Sum.elim c (ι ∘ e)) f = 0 ↔ f ∈ I

def SmallHeightPolynomialRelation (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : DerivationFrame) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ d ∈ 𝒟, ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z₀ : RationalPoint2 P.K F) (z : RationalPoint2 X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * scale_transfer_props P z₀) → 𝒰.IsExceptionalPoint ε ρ z₀ →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ η * scale_transfer_props P z₀) ∧
            eval (fun i => z.val (X.T i)) H = 0

def PrimeFiberExclusionStep (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  𝒰.FiberExclusionBound 𝒟 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index2) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.Index2) ℤ), I.IsPrime → Dominates2 I 𝒰.gen → h ∉ I → FiberTranscendenceDegreeLt I h (s + 1) →
      ∃ h' ∉ I, 𝒰.ExcludesExceptionalPoints 𝒟 ε I h'

def AllFiberExclusionBounds (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, 𝒰.FiberExclusionBound 𝒟 ε s

def GenericFrameFromDualDerivations : Prop := DualDerivationsExist → GenericDerivationFrameExistence

def SmallRelationFromTransfer : Prop := GeneratedFieldHeightBound → HeightProductStatement → numberFieldTransferStatement → JacobianContractionBound →
  ∀ 𝒟, TransferCertificate 𝒟 → SmallHeightPolynomialRelation 𝒟

def PrimeExclusionFromSmallRelation : Prop := OpenLocusPointLifting → OpenLocusAlgebraicityTransfer → AlgebraicDependenceTransfer → GenericDerivationFrameExistence →
  ∀ 𝒟, SmallHeightPolynomialRelation 𝒟 → PrimeFiberExclusionStep 𝒟

def FiberExclusionInduction : Prop := ∀ 𝒟, PrimeFiberExclusionStep 𝒟 → AllFiberExclusionBounds 𝒟

def JacobianHeightFromFiberExclusion : Prop := GeneratedFieldHeightBound → HeightProductStatement → PlaceLogJacobianBound →
  ∀ 𝒟, AllFiberExclusionBounds 𝒟 → LogJacobianHeightBound3 𝒟 fun C L => C * (1 + L)

theorem tower_height_bound (independence : GeneratedFieldHeightBound) (coordinate : HeightProductStatement) (le : PlaceLogJacobianBound)
    (compare : numberFieldTransferStatement) (point : OpenLocusPointLifting) (logDeriv6 : OpenLocusAlgebraicityTransfer)
    (exchange : AlgebraicDependenceTransfer) (generic2 : GenericFrameFromDualDerivations) (relation : SmallRelationFromTransfer)
    (part : PrimeExclusionFromSmallRelation) (all : FiberExclusionInduction) (final : JacobianHeightFromFiberExclusion) : TowerHeightBound :=
  fun dual contraction 𝒟 gate => final independence coordinate le 𝒟 (all 𝒟
    (part point logDeriv6 exchange (generic2 dual) 𝒟 (relation independence coordinate compare contraction 𝒟 gate)))

end ArithmeticCore.V.SmallHeight
