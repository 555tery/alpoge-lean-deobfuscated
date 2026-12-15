/- Reading edition
Defines the propositional statements of a quantitative descent argument, covering
universal coefficient polynomials, block height splitting, maximal transcendence states,
relation-driven state extension, and the final assembly yielding a point-or-tangent height
bound.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
open NumberField Height MvPolynomial Module HeightFunctions

def supportCoeffs {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) : (Σ i, (ρ i).support) → F :=
  fun p => (ρ p.1).coeff p.2

def universalRelation3 {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) (i : ι) :
    MvPolynomial ((Σ i, (ρ i).support) ⊕ τ) ℤ :=
  ∑ α : (ρ i).support, X (.inl ⟨i, α⟩) * monomial (Finsupp.mapDomain Sum.inr α.1) 1

def UniversalPolySizeBound : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F),
  Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 → (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) →
    Fintype.card ((Σ i, (ρ i).support) ⊕ τ) ≤ expandedSystemSize n ∧ ∀ i, Small2 Sum.isLeft (expandedSystemSize n) (universalRelation3 ρ i)

def UniversalPolyEvalDeriv : Prop := ∀ (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F) (z : τ → F)
  (w : (Σ i, (ρ i).support) ⊕ τ → F) (i : ι),
  aeval (Sum.elim (supportCoeffs ρ) z) (universalRelation3 ρ i) = eval z (ρ i) ∧
    ((∀ k, w (.inl k) = 0) → ∑ l, w l * aeval (Sum.elim (supportCoeffs ρ) z) (pderiv l (universalRelation3 ρ i)) =
      ∑ l, w (.inr l) * eval z (pderiv l (ρ i)))

def BlockLogHeightSplit : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [Field F] [NumberField F] (c : κ → F) (z : τ → F)
  (Λ : Set τ), blockLogHeight Sum.isLeft (Sum.elim c z) true = logHeight c ∧
    blockLogHeight Sum.isLeft (Sum.elim c z) false = logHeight z ∧
    blockRadical Sum.isLeft (Sum.inr '' Λ) (Sum.elim c z) = blockRadical (fun _ => ()) Λ z

def BlockLogHeightSumBound : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (D : Finset (κ ⊕ τ)) (q : ℕ), (Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) →
    ∑ s : {s // s ∉ D}, blockLogHeight Sum.isLeft (Sum.elim c z) (Sum.isLeft s.1) ≤
      Fintype.card κ * logHeight c + (q + 1) * logHeight z

def BlockSplitImpliesSumBound : Prop := BlockLogHeightSplit → BlockLogHeightSumBound

def universalRelation2 : Prop := (∀ e U j, U ≤ iteratedTagCoordMap e U j) ∧ (∀ e U j j', j ≤ j' → iteratedTagCoordMap e U j ≤ iteratedTagCoordMap e U j') ∧
  (∀ a b, a ≤ b → isolatedPointHeightFactor a ≤ isolatedPointHeightFactor b) ∧
  (∀ e (B : ℕ → ℕ → ℕ) n d j, j ≤ expandedSystemSize n → B (iteratedTagCoordMap e (expandedSystemSize n) j) d ≤ lift e B n d) ∧
  ∀ n, n + 3 ≤ expandedSystemSize n

def MaximalStateExists : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (e : ℕ → ℕ)
  (U : ℕ), ∃ (j : ℕ) (S : NonsingularRelationSystem β x (iteratedTagCoordMap e U j)), S.D.card = j ∧
    ∀ S' : NonsingularRelationSystem β x (iteratedTagCoordMap e U (j + 1)), S'.D.card ≠ j + 1

def StateExtensionFromRelation : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (N E : ℕ) (S : NonsingularRelationSystem β x N) (v : τ → τ → F) (H : MvPolynomial τ ℤ), S.Dual v → H ≠ 0 → Small2 β E H →
    (∀ l ∈ H.vars, l ∉ S.D) → aeval x H = 0 → ∃ s, s ∉ S.D ∧ ∃ S' : NonsingularRelationSystem β x (N + (E + 1) ^ (E + 1)), S'.D = insert s S.D

def RelationExtensionImpliesStateStep : Prop := RelationExtension → existsSimpleVanishingRelation → StateExtensionFromRelation

def MaximalStateConsequences : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (e : ℕ → ℕ) (U j : ℕ) (S : NonsingularRelationSystem β x (iteratedTagCoordMap e U j)) (v : τ → τ → F) (ι : Type)
  (ρ : ι → MvPolynomial τ ℤ), S.Dual v → S.D.card = j → (∀ S' : NonsingularRelationSystem β x (iteratedTagCoordMap e U (j + 1)), S'.D.card ≠ j + 1) →
    (∀ i, Small2 β U (ρ i)) → (∀ i, aeval x (ρ i) = 0) →
    (∀ s ∉ S.D, β s = false → ∀ i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) ∧
      ¬ ∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ Small2 β (e (iteratedTagCoordMap e U j)) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0

def StepImpliesMaximalConsequences : Prop := RelationExtension → StateExtensionFromRelation → MaximalStateConsequences

def PointOrTangentAssembly : Prop := DualDerivationsExist → VerticalTangentProperties → stateBoundFromWeightedMinorBound → WeightedCopyReduction → IsolatedPointHeightBound → UniversalPolySizeBound →
  UniversalPolyEvalDeriv → BlockLogHeightSplit → BlockLogHeightSumBound → universalRelation2 → MaximalStateExists → MaximalStateConsequences →
  ∀ baseProp 𝒟 e B C, weightedMinorHeightBound baseProp 𝒟 e B C → pointOrTangentHeightBound baseProp 𝒟 e B C

end ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
