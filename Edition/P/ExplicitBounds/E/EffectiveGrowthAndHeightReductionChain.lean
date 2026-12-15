/- Reading edition
Defines growth functions and intermediate bounds linking prime selection, frame
specialization, regular system reduction and tangent estimates to a collection of
effective arithmetic bounds.
-/

import P.ExplicitBounds.D.DiophantineHeightStatements
import P.ExplicitBounds.W.WittRelationsAndHeightCriteria
import P.Arithmetic.U.UniformArithmeticVanishingBounds
import P.Vojta.E.EffectiveAlgebraicSizeReductions
import P.Vojta.D.DiophantineHeightBoundStatements
import P.Vojta.G.GrowthIterationAndJumpClosurePart2

noncomputable section

namespace ArithBounds.EffectiveChain

open _root_.StatementData _root_.NumberField Height MvPolynomial Module

def uniformPrimeSelectionBound2 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
      ArithmeticCore.NumberFieldPrimeSelectionBound d ι κ n s k (G k) (G k)

def frameSpecializationBounded (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : Construction6.FrameSpecialization γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ ArithmeticCore.V.Vojta.Bounded2 g 𝓜.dl ∧
    ArithmeticCore.V.Vojta.UnivariateCoefficientBound g 𝓜.W ∧ (∀ f, ArithmeticCore.V.Vojta.UnivariateCoefficientBound g (𝓜.el f)) ∧
      ∀ β, ArithmeticCore.V.Vojta.Bounded2 g (𝓜.P β)

def _root_.ArithmeticCore.V.Vojta.FrameDegreeBound (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Construction6.FrameSpecialization γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ) (δ C : ℝ), 0 < s → satisfiesFrameIdentities 𝓜 I →
    hasRootAndInverseRepresentatives 𝓜 I → frameSpecializationBounded g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) →
          ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → evalParamsAndVars c t 𝓜.dl ≠ 0 →
          evalAtRoot c t ϑ 𝓜.W = 0 → (∀ f, evalParamsAndVars c t 𝓜.dl * v f =
              evalAtRoot c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              ArithmeticCore.V.localHeightSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            ArithBounds.hasSmallHeightRelation e (r * J) t

structure TwoStageSystem (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] TwoStageSystem.fintype

def TwoStageSystem.isBounded2 {σ : Type} (S : TwoStageSystem σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, ArithmeticCore.V.Vojta.Bounded2 g (S.H j)) ∧ ∀ i, ArithmeticCore.V.Vojta.Bounded2 g (S.R i)

def TwoStageSystem.isRegularAt {σ F : Type} [Fintype σ] [Field F] (S : TwoStageSystem σ) (c : S.γ → F)
    (t : σ → F) : Prop :=
  ArithmeticCore.V.Vojta.IsRegularSystemAt S.U S.H c ∧
    ArithmeticCore.V.Vojta.IsRegularSystemAt S.T
      (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def TwoStageSystem.freeCoordinates {σ F : Type} (S : TwoStageSystem σ) (c : S.γ → F) (t : σ → F) :
    S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def hasLargeLogJacobianSum (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] (x : ι → F) (v : σ → ι → F) : Prop :=
  ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
    (∀ w, ArithmeticCore.V.Vojta.tangentLogMinor x v (a w) ≠ 0) ∧ (∀ w, ArithmeticCore.V.Vojta.tangentLogMinor x v (b w) ≠ 0) ∧
      (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        ArithmeticCore.V.localHeightSum (ArithmeticCore.V.Vojta.tangentLogMinor x v) (fun I s => x (I s)) a b

def ReductionTrichotomy (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : TwoStageSystem σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, ArithmeticCore.V.Vojta.Bounded2 g (ρ i)) → S.isBounded2 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
      1 ≤ g' * r → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), ArithmeticCore.V.Vojta.IsRegularSystemWithTangentFrame ρ x v →
        S.isRegularAt c (x ∘ .inl) → hasLargeLogJacobianSum g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        ArithmeticCore.V.Vojta.HasSmallPolynomialRelation (G g) (x ∘ .inl) ∨
          ArithmeticCore.V.Vojta.HasSmallPolynomialRelation (G g) (S.freeCoordinates c (x ∘ .inl)) ∨
          ArithBounds.hasSmallHeightRelation (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def _root_.ArithmeticCore.V.Vojta.RankReductionStep2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : TwoStageSystem σ) (c : S.γ → F)
    (t : σ → F), Fintype.card σ ≤ g → S.isBounded2 g → S.isRegularAt c t →
    (ArithmeticCore.V.Vojta.HasSmallPolynomialRelation g (S.freeCoordinates c t) → ∃ (S' : TwoStageSystem σ) (c' : S'.γ → F),
      S'.isBounded2 (G g) ∧ S'.isRegularAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (ArithBounds.hasSmallHeightRelation g r fun i : S.T => t i) → ∃ (S' : TwoStageSystem σ) (c' : S'.γ → F),
      S'.isBounded2 (G g) ∧ S'.isRegularAt c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
        S'.T.card < S.T.card

def largeJacobianExceptionBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, ArithmeticCore.V.Vojta.Bounded2 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      ArithmeticCore.V.Vojta.IsRegularSystemWithTangentFrame ρ x v → hasLargeLogJacobianSum g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
      ArithmeticCore.V.Vojta.HasSmallPolynomialRelation (G g) (x ∘ .inl)

def _root_.ArithmeticCore.V.Vojta.QuotientHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
    ArithmeticCore.V.Vojta.QuotOfSize2 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def tangentUniquenessAndQuotientBounds (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, ArithmeticCore.V.Vojta.Bounded2 g (ρ i)) →
        ArithmeticCore.V.Vojta.IsRegularSystemWithTangentFrame ρ x v →
    (∀ v', ArithmeticCore.V.Vojta.IsRegularSystemWithTangentFrame ρ x v' → v' = v) ∧ (∀ s l,
        ArithmeticCore.V.Vojta.QuotOfSize2 (G g) x (v s l)) ∧
      ∀ I, ArithmeticCore.V.Vojta.QuotOfSize2 (G g) x (ArithmeticCore.V.Vojta.tangentLogMinor x v I)

def _root_.ArithmeticCore.V.Vojta.shiftedGrowth (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def _root_.ArithmeticCore.V.Vojta.ImportedBoundsHold (G : ℕ → ℕ) : Prop :=
  tangentDeterminantBound G (ArithmeticCore.V.Vojta.shiftedGrowth G) ∧ Arithmetic4.EliminationBound G
      (ArithmeticCore.V.Vojta.shiftedGrowth G) ∧
    unitSumHeightBound G (ArithmeticCore.V.Vojta.shiftedGrowth G) ∧
    radicalExceptionBound G G ∧ hypersurfaceHeightBound G (ArithmeticCore.V.Vojta.shiftedGrowth G) ∧
      periodRepresentationBound2 G (ArithmeticCore.V.Vojta.shiftedGrowth G)

def initialGrowthBound (B growthBound2 : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (growthBound2 j) + 1) * (growthBound2 j + 1)

def sevenJumpBound (B growthBound2 : ℕ → ℕ) : ℕ → ℕ := ArithmeticCore.V.Vojta.diagonal3^[7] (initialGrowthBound B growthBound2)

def initialGrowthAndPrimeSelection : Prop :=
  ∀ B growthBound2 : ℕ → ℕ, ArithmeticCore.uniformIntegerVanishing B → ArithmeticCore.numberFieldVanishingReduction growthBound2 →
    ArithmeticCore.V.Vojta.Good (initialGrowthBound B growthBound2) ∧ uniformPrimeSelectionBound2 (initialGrowthBound B growthBound2)

def liftImpliesSystemReduction : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → ArithmeticCore.V.Vojta.RankReductionStep2 G'

def threeLiftsImplyBoxEstimates : Prop := ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 3 G G' →
    ArithmeticCore.V.Vojta.IsBounded3.BoxEstimates G'

def primeSelectionToFrameBound : Prop := ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 3 G G' → uniformPrimeSelectionBound2 G →
    ArithmeticCore.V.Vojta.FrameDegreeBound G'

def boxAndFrameToRelationBound : Prop :=
  ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 1 G G' →
      ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.IsBounded3.BoxEstimates →
    ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.FrameDegreeBound → ReductionTrichotomy G'

def systemReductionToExceptionBound : Prop :=
  ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 2 G G' → ArithmeticCore.V.Vojta.RankReductionStep2 G →
      ReductionTrichotomy G → largeJacobianExceptionBound G'

def boxAndExceptionToArithmeticBounds : Prop :=
  ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 1 G G' →
      ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.IsBounded3.BoxEstimates →
    ArithmeticCore.V.Vojta.HoldsAbove G largeJacobianExceptionBound → ArithmeticCore.V.Vojta.ImportedBoundsHold G'

def computableBoundsReduction : Prop :=
  ArithmeticCore.V.Vojta.GrowthAmplificationComputable → ∀ B growthBound2 : ℕ → ℕ, Computable B → Computable growthBound2 →
    ArithmeticCore.V.Vojta.ImportedBoundsHold (sevenJumpBound B growthBound2) →
      Computable (sevenJumpBound B growthBound2) ∧ Arithmetic4.IsEffective

section OrderedLevels

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem IteratedBounds.at {i : ℕ} (h : ArithmeticCore.V.Vojta.HoldsAbove G^[99 ^ i] P) (hG : ArithmeticCore.V.Vojta.Good G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.projective_bound_le_discr_factor hij)

theorem IteratedBounds.next {i : ℕ} (h : ArithmeticCore.V.Vojta.HoldsAbove G^[99 ^ i] P) (hG : ArithmeticCore.V.Vojta.Good G)
    (hi : i ≤ 99 := by norm_num) : ArithmeticCore.V.Vojta.HoldsAbove (ArithmeticCore.V.Vojta.diagonal3 G)^[99 ^ 0] P :=
  fun _ h' => h _ fun b => (hG.power_iterate_le_diagonal hi b).trans (h' b)

theorem EffectiveForm2.holds_above_next_iterate_of_lift (hG : ArithmeticCore.V.Vojta.Good G) (i : ℕ)
    (h : ∀ G', ArithmeticCore.V.Vojta.Lift G^[99 ^ i] G' → P G') : ArithmeticCore.V.Vojta.HoldsAbove G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.lift_of_next_power_iterate_le i h')

theorem EffectiveForm2.holds_above_of_single_iterated_lift (hG : ArithmeticCore.V.Vojta.Good G)
    (h : ∀ G', ArithmeticCore.V.Vojta.IteratedLift 1 G^[99 ^ 0] G' → P G') :
    ArithmeticCore.V.Vojta.HoldsAbove (ArithmeticCore.V.Vojta.diagonal3 G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

end OrderedLevels

end ArithBounds.EffectiveChain
