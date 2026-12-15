/- Reading edition
States the field-theoretic steps of an effective chain, including a bounded transcendence
presentation, specialisation of regular systems, derivation closure, primitive elements
with minimal equations, and height control under specialisation.
-/

import P.ExplicitBounds.L.LogJacobianIntegralityStatements
import P.ExplicitBounds.E.EffectiveGrowthAndHeightReductionChain
import P.ExplicitBounds.F.FrameSpecializationPrinciples
import P.Vojta.D.DiophantineHeightBoundStatements

noncomputable section

namespace ArithBounds.EffectiveChain.Field

open _root_.StatementData NumberField Height MvPolynomial Module
open Fintype (card)
open ArithBounds.FrameSpecialization (IsMinimalAtRoot integerRelationIdeal)

structure BoundedPresentation (g : ℕ) (X : TranscendenceDerivationData) {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = ArithmeticCore.V.Vojta.gen c
  top : ArithmeticCore.V.Vojta.gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, ArithmeticCore.V.Vojta.AlgOfSize2 g y (c j)) ∧ (∀ l, ArithmeticCore.V.Vojta.AlgOfSize2 g y (w l)) ∧
    ∀ i, ArithmeticCore.V.Vojta.AlgOfSize2 g y (X.T i)

def _root_.ArithmeticCore.V.Vojta.Field.SmallAlgSet (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop :=
  S.card ≤ g ∧ ∀ x ∈ S, ArithmeticCore.V.Vojta.AlgOfSize2 g y x

variable (G : ℕ → ℕ)

def RegularSystemGenericLift : Prop :=
  ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (x : ι → F), ArithmeticCore.V.Vojta.IsRegularSystemAt T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K),
      ArithmeticCore.V.Vojta.gen w = ⊤ ∧ ArithmeticCore.V.Vojta.Specialises2 w x ∧ (∀ i ∉ T, aeval w (ρ i) = 0) ∧
        AlgebraicIndependent ℚ fun t : T => w t

def RegularSystemOfSpecialisation : Prop :=
  ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (w : ι → K) (x : ι → F), ArithmeticCore.V.Vojta.Specialises2 w x → (∀ i ∉ T, aeval w (ρ i) = 0) →
      ArithmeticCore.V.Vojta.IsRegularSystemAt T ρ x → ArithmeticCore.V.Vojta.IsRegularSystemAt T ρ w

def _root_.ArithmeticCore.V.Vojta.Field.FieldModelReduction : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : TwoStageSystem σ) (x : σ ⊕ ν → F)
    (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, ArithmeticCore.V.Vojta.Bounded2 g (ρ i)) → S.isBounded2 g →
        ArithmeticCore.V.Vojta.IsRegularSystemWithTangentFrame ρ x v →
        S.isRegularAt c (x ∘ .inl) →
      ∃ (X : TranscendenceDerivationData) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T),
        (∀ i, X.T i = x' (.inl (T i))) ∧
          BoundedPresentation (G g) X (S.freeCoordinates c' (x' ∘ .inl)) c' x' ∧
          ArithmeticCore.V.Vojta.Specialises2 (Sum.elim c' x') (Sum.elim c x) ∧ ∀ i, aeval x' (ρ i) = 0

def TangentBasisExists : Prop :=
  ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), ArithmeticCore.V.Vojta.gen x = ⊤ →
      (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
        AlgebraicIndependent ℚ (x ∘ .inl) →
          ∃ derivBasis : Basis σ K (Derivation ℚ K K), ArithmeticCore.V.Vojta.IsRegularSystemWithTangentFrame ρ x fun s l =>
              derivBasis s (x l)

def _root_.ArithmeticCore.V.Vojta.Field.SpecialisationExists : Prop :=
  ∀ (E : ArithmeticCore.V.Vojta.IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K),
    E.StructuralData g w → ArithmeticCore.V.Vojta.gen w = ⊤ → ArithmeticCore.V.Vojta.Field.SmallAlgSet g E.y 𝒢 →
      ∃ h : MvPolynomial ι ℤ, ArithmeticCore.V.Vojta.Bounded2 (G g) h ∧ aeval w h ≠ 0 ∧
      ∀ (F : Type) [Field F] (w' : ι → F), ArithmeticCore.V.Vojta.Specialises2 w w' → aeval w' h ≠ 0 →
        ∃ z : ArithmeticCore.V.RationalPoint2 E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def GeneratorHeightControl : Prop :=
  ∀ (E : ArithmeticCore.V.Vojta.IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
    E.StructuralData g w → ArithmeticCore.V.Vojta.Field.SmallAlgSet g E.y S → (∀ f ∈ S,
        f ∈ ArithmeticCore.V.Vojta.gen w) → ∃ 𝒢 : Finset E.K,
        ArithmeticCore.V.Vojta.Field.SmallAlgSet (G g) E.y 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : ArithmeticCore.V.RationalPoint2 E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def DerivationClosure : Prop :=
  ∀ (g : ℕ) (X : TranscendenceDerivationData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K),
      BoundedPresentation g X y c w →
      (∀ j, ArithmeticCore.V.Vojta.AlgOfSize2 g y (D (c j))) → (∀ i, ArithmeticCore.V.Vojta.AlgOfSize2 g y (D (X.T i))) →
        ∀ x, ArithmeticCore.V.Vojta.AlgOfSize2 g y x → ArithmeticCore.V.Vojta.AlgOfSize2 (G g) y (D x)

def ExplicitAlgebraicity : Prop :=
  ∀ (g : ℕ) (X : TranscendenceDerivationData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), BoundedPresentation g X y c w →
      ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), ArithmeticCore.V.Vojta.AlgOfSize2 (G g) y ϑ ∧
        ArithmeticCore.V.Vojta.UnivariateCoefficientBound (G g) W ∧ W.Monic ∧ evalAtRoot c X.T ϑ W = 0 ∧
        evalAtRoot c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧
        IsMinimalAtRoot c X.T ϑ W ∧
        ∀ g' ≥ g, ∀ x : X.K, ArithmeticCore.V.Vojta.AlgOfSize2 g' y x → ∃ q a,
          ArithmeticCore.V.Vojta.Bounded2 (G g') q ∧ ArithmeticCore.V.Vojta.UnivariateCoefficientBound (G g') a ∧
          evalParamsAndVars c X.T q ≠ 0 ∧ evalParamsAndVars c X.T q * x = evalAtRoot c X.T ϑ a

def JacobianImplicitRelation : Prop :=
  ∀ (g : ℕ) (X : TranscendenceDerivationData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), BoundedPresentation g X y c w →
      ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
        (∀ i, ArithmeticCore.V.Vojta.AlgOfSize2 g y (η i) ∧ ArithmeticCore.V.Vojta.AlgOfSize2 g y (η' i)) →
        logWronskian X.D η ≠ 0 → logWronskian X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) →
          ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, ArithmeticCore.V.Vojta.Bounded2 (G g) P ∧
            evalParamsAndVars c (fun o => o.elim (η' i₀) η) P = 0 ∧
            evalParamsAndVars c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
            evalParamsAndVars c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
            logWronskian X.D η' * η' i₀ * evalParamsAndVars c
                (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
              -(logWronskian X.D η * η i₀ *
                evalParamsAndVars c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def FrameTreeExists : Prop :=
  ∀ (X : TranscendenceDerivationData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, logWronskian X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K)
      (root : B') (par : B' → B') (rk : B' → ℕ) (pos : B' → Fin X.s),
      card B' ≤ 1 + (X.s + 1) * card B ∧ (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧
        η root = X.T ∧ logWronskian X.D X.T * ∏ i, X.T i = 1 ∧
        (∀ β, logWronskian X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
        (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def FrameTreeRealisation : Prop :=
  ∀ (g : ℕ) (X : TranscendenceDerivationData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), BoundedPresentation g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, ArithmeticCore.V.Vojta.AlgOfSize2 g y (ξ β i)) → (∀ β, logWronskian X.D (ξ β) ≠ 0) →
        ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : Construction6.FrameSpecialization γ X.s Φ B')
          (ϑ : X.K) (v : Φ → X.K), frameSpecializationBounded (G g) 𝓜 ∧ ArithmeticCore.V.Vojta.AlgOfSize2 (G g) y ϑ ∧
          (∀ f, ArithmeticCore.V.Vojta.AlgOfSize2 (G g) y (v f)) ∧ satisfiesFrameIdentities 𝓜 (integerRelationIdeal c) ∧
          hasRootAndInverseRepresentatives 𝓜 (integerRelationIdeal c) ∧ evalParamsAndVars c X.T 𝓜.dl ≠ 0 ∧
          evalAtRoot c X.T ϑ 𝓜.W = 0 ∧
          (∀ f, evalParamsAndVars c X.T 𝓜.dl * v f = evalAtRoot c X.T ϑ (𝓜.el f)) ∧
          (∀ β', v (𝓜.twistedBlock β') * logWronskian X.D (v ∘ 𝓜.fr β') = 1) ∧
          ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def FieldHeightBound : Prop :=
  ∀ (g : ℕ) (X : TranscendenceDerivationData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), BoundedPresentation g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, ArithmeticCore.V.Vojta.AlgOfSize2 g y (ξ β i)) → (∀ β, logWronskian X.D (ξ β) ≠ 0) →
        ∃ 𝒢 : Finset X.K, ArithmeticCore.V.Vojta.Field.SmallAlgSet (G g) y 𝒢 ∧
          ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ →
          C ≤ g₁ → ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ),
            g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r → ∀ (z : ArithmeticCore.V.RationalPoint2 X.K F) (J : ℝ),
              (∀ f ∈ 𝒢, f ∈ z.A) →
              G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
              (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
                δ * finrank ℚ F * J ≤
                  ArithmeticCore.V.localHeightSum
                      (fun β => z.val (logWronskian X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
                  ArithBounds.hasSmallHeightRelation (G g₁) (r * J) fun i => z.val (X.T i)

def JacobianTransfer2 : Prop :=
  ∀ (X : TranscendenceDerivationData) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = ArithmeticCore.V.Vojta.gen c →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (derivBasis : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n)
        (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
        IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧
        (∀ a, Verification.PreservesSubfield X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
          ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
        ∀ u : Fin n → K₀,
          Verification.logWronskian (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (Verification.logWronskian derivBasis u)

def IntegralElementSpecialisationBound : Prop :=
  ∀ (E : ArithmeticCore.V.Vojta.IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
    (ρ : E.K), E.StructuralData g c → E.StructuralData g y → ArithmeticCore.V.Vojta.AlgOfSize2 g E.y ρ →
      IsIntegral (Algebra.adjoin (ArithmeticCore.V.Vojta.gen c) (Set.range y)) ρ →
        ∃ S : Finset E.K, ArithmeticCore.V.Vojta.Field.SmallAlgSet (G g) E.y S ∧ (∀ a ∈ S, a ∈ ArithmeticCore.V.Vojta.gen c) ∧
          ∀ (F : Type) [Field F] (z : ArithmeticCore.V.RationalPoint2 E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) →
            ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
              (∀ i, w (z.val (y i)) ≤ 1) →
                w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def LocalJacobianBound : Prop :=
  ∀ (g : ℕ) (X : TranscendenceDerivationData) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), BoundedPresentation g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (derivBasis : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, ArithmeticCore.V.Vojta.AlgOfSize2 g y (ι (u a i))) →
        (∀ a, logWronskian derivBasis (u a) ≠ 0 ∧ ArithmeticCore.V.Vojta.AlgOfSize2 g y (ι (logWronskian derivBasis (u a)))) →
          ∃ (ψ : X.K) (S 𝒢 : Finset X.K), ArithmeticCore.V.Vojta.Field.SmallAlgSet (G g) y 𝒢 ∧
            (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
            ∀ (F : Type) [Field F] (z : ArithmeticCore.V.RationalPoint2 X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
              ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) →
                ∀ a, ∃ e : Fin X.s → Fin n, z.val (logWronskian X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
                  w (z.val ψ * z.val (ι (logWronskian derivBasis (u a)))) ≤
                    G g * m * w (z.val (logWronskian X.D (ι ∘ u a ∘ e))) ∧
                  (IsNonarchimedean w →
                    w (z.val ψ * z.val (ι (logWronskian derivBasis (u a)))) ≤
                      m * w (z.val (logWronskian X.D (ι ∘ u a ∘ e))))

def SubfieldHeightBound : Prop :=
  ∀ (g : ℕ) (X : TranscendenceDerivationData) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), BoundedPresentation g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (derivBasis : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, ArithmeticCore.V.Vojta.AlgOfSize2 g y (ι (u a i))) →
        (∀ a, logWronskian derivBasis (u a) ≠ 0 ∧ ArithmeticCore.V.Vojta.AlgOfSize2 g y (ι (logWronskian derivBasis (u a)))) →
          ∃ 𝒢 : Finset X.K, ArithmeticCore.V.Vojta.Field.SmallAlgSet (G g) y 𝒢 ∧
            ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
              1 ≤ g' * r → ∀ (z : ArithmeticCore.V.RationalPoint2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
                G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
                (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b,
                  finrank ℚ F * J ≤ (g + 1) * ArithmeticCore.V.localHeightSum
                      (fun β => z.val (ι (logWronskian derivBasis (u β))))
                    (fun β i => z.val (ι (u β i))) a b →
                    ArithBounds.hasSmallHeightRelation (G g) (r * J) fun i => z.val (X.T i)

end ArithBounds.EffectiveChain.Field
