/- Reading edition
Defines permutation expansions with quadratic load bounds, local factorizations for
equality and translation constraints, and hypotheses for single-step and iterated
contraction.
-/

module

public import P.Auxiliary.B.BoundedLocalProductExpansions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {X LocalIndex : Type} [Fintype X] [Fintype LocalIndex]

def HasBoundedEqualityExpansion {D : Type} [Fintype D] (𝒜 : ExpansionContext) (c nR N : ℕ) (en : D → Bool →
    LocalIndex → X) (K : ℕ) (Ψ : ℝ) : Prop :=
  ∃ (R Λ : Type) (_ : Fintype R) (_ : Fintype Λ) (cl : D → Bool → Fin 𝒜.z → Λ)
    (n : D → LocalIndex → (R → F) → ℕ) (component2 : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.ExtraInput →
        𝒜.W) → LaurentPoly), card R ≤ nR ∧
    boundedProductExpansion 𝒜.P 𝒜.k 𝒜.f component2 V ∧
    HasLocalProductExpansion 𝒜 c N (Good 𝒜.σ₁ component2) V (fun ω (a : X → Λ → 𝒜.W) => indicator2 (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, IsCheapDecodable 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, Good 𝒜.σ₁ component2 ω → ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ
def HasPermutationExpansion (𝒜 : ExpansionContext) (c : ℕ) (D : Type) [Fintype D] (nR N K level4 s : ℕ) (realBound Φ : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (π : D → Equiv.Perm X) (Ψ : ℝ),
    card X ≤ realBound ∧ LevelIndex level4 s π ∧ HasBoundedEqualityExpansion 𝒜 c nR N (normalize_permutation_endpoints π) K Ψ ∧
        card X * card D * Ψ ≤ Φ

def sideVertex (row side b : Bool) : Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
def sideSharedArity (row : Bool) (s : Bool ⊕ Bool) : ℕ := s.elim (fun hi => if row = hi then cond row 7 3 else 8) fun _ => 8
abbrev SideFactorFamily (W : Type) := ∀ (row : Bool) (s : Bool ⊕ Bool), Bool →
    (Bool × Fin 4 ⊕ Fin (sideSharedArity row s) → W) → LaurentPoly
def IsEqualityFactorization {W : Type} [Fintype W] (D j : ℕ) (p : GadgetParams) (A : SideFactorFamily W) : Prop :=
  ∃ ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → LaurentPoly,
    (∀ x, IsSplitGadget D j p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (sideVertex row side p.1) p.2) θ)
def HasEqualityFactorization (𝓕 : GradedFunctionFamily) (p : GadgetParams) (j : ℕ) : Prop :=
  ∃ A : SideFactorFamily 𝓕.W, IsEqualityFactorization 𝓕.D j p A ∧ ∀ row s side, 𝓕.FieldInequalityAt (j + 1) _ (A row s side)

def translationEdgeArity (h β ld : ℕ) (s : TriState) : ℕ := s.elim (ld + 1) fun _ => 2 * β * h
abbrev TranslationFactorFamily (W H G : Type) [Fintype H] (β ld : ℕ) :=
  ∀ s : TriState, H → (Bool × Fin β ⊕ (Bool × G) × Fin (translationEdgeArity (card H) β ld s) → W) → LaurentPoly
def IsPermutationFactorization {W H G : Type} [Fintype W] [Fintype H] [Fintype G] (D j : ℕ) (p : GadgetParams) (fl : G →
    Equiv.Perm H) {β ld : ℕ}
    (π : H → H) (A : TranslationFactorFamily W H G β ld) : Prop :=
  ∀ x : H → Bool × Fin β → W, IsSplitGadget D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s =>
    ∑ θ : H × G → Fin (translationEdgeArity (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q =>
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
def HasTranslationFactorizations (𝓕 : GradedFunctionFamily) (p : GadgetParams) (j : ℕ) {H G : Type} [Fintype H]
    [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop := ∀ q : H, ∃ A : TranslationFactorFamily 𝓕.W H G β ld, IsPermutationFactorization 𝓕.D j p fl (· +
        q) A ∧ ∀ s v, 𝓕.FieldInequalityAt (j + 1) _ (A s v)
def permutationEdgeEndpoint {H G : Type} (fl : G → Equiv.Perm H) (p : H × G) (b : Bool) : H := cond b (fl p.2 p.1) p.1

def HasBoundedTranslationRouting {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁ : G₁ →
    Equiv.Perm H) (d β ld lam : ℕ) : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (a b : J → H), ∃ (r : ℕ) (n : H × G₁ → ℕ), r ≤ c * (card J + 1) ∧
    (∀ p, n p ≤ c * (card J + 1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2))
      ≤ lam * (∑ u, o097893 (a · = u) ^ 2 + ∑ u, o097893 (b · = u) ^ 2) + c ∧
    ∀ (𝓦 : LocalFunctionFamily) (Λ : Type) (cl hClosure2 : J → Λ), ∃ g : (H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → LaurentPoly,
      HasLocalFactorNetwork (c * (card J + 1)) (permutationEdgeEndpoint f₁) n g ∧ ∀ x : H → Λ →
          𝓦.W, indicator2 (∀ j, x (a j) (cl j) = x (b j) (hClosure2 j)) =
        ∑ y : H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Fin r × H, indicator2 (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t))
def ApproxClosureExistence : Prop := ∀ C, ∃ lam, ∀ (k a d β ld : ℕ), k ≤ a * a → 0 < β → ld * d ≤ C * β →
  ∃ f₁ : Fin (2 * 4 ^ a) → Equiv.Perm (BinaryVector k), HasBoundedTranslationRouting f₁ d β ld lam

def ExpansionContext.satisfiesStageHypotheses (𝒜 : ExpansionContext) (hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop) : Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀ + 𝒜.km → hyp 𝒜.𝓕 𝒜.p j
def SingleStepContraction (hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop) (D D' : Type) [Fintype D]
    [Fintype D'] (e : ℕ) (l w : ℝ) : Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜 : ExpansionContext) nR N K level4 s (B : ℕ) (realBound Φ : ℝ), 𝒜.withinBounds →
      𝒜.satisfiesStageHypotheses hyp → 𝒜.k + e ≤ 𝒜.km →
    c' * (K + 1) < 𝒜.z → c' * level4 < 2 ^ s → realBound ≤ B → Φ ≤ B ^ 2 → nR + c' * B * 𝒜.z ≤ 𝒜.nb →
    c' * B * 𝒜.Γ.budget c' ≤ 𝒜.nb → (c' * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ realBound → HasPermutationExpansion 𝒜 c D nR N K level4 (s +
        f) realBound Φ →
    HasPermutationExpansion (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * level4) s (w *
        realBound) (l * Φ + c' * realBound ^ 2)
def IteratedContraction (hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop) (D : Type) [Fintype D] (C f e : ℕ) : Prop :=
  ∀ I (𝒜 : ExpansionContext) (nR N K level4 s B : ℕ), 𝒜.withinBounds → 𝒜.satisfiesStageHypotheses hyp →
      𝒜.k + e * I ≤ 𝒜.km → C ^ I * (K + 2) ≤ 𝒜.z →
    C ^ I * level4 < 2 ^ s → nR + C * I * B * 𝒜.z ≤ 𝒜.nb → C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb →
    C * 2 ^ I * (𝒜.z * 𝒜.σ₁) ≤ B → HasPermutationExpansion 𝒜 0 D nR N K level4 (s + f * I) B (B ^ 2) →
    ∃ Γ : ValueContext (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      HasPermutationExpansion { 𝒜.next (e * I) with Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * level4) s
        (B / 2 ^ I) ((C * B / 2 ^ I) ^ 2)
def PermutationContractionExistence : Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (BinaryVector k))
  (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
  ∃ (D : Type) (_ : Fintype D) (c f e : ℕ), 4 ≤ card D ∧
    IteratedContraction (fun 𝓕 p j => HasEqualityFactorization 𝓕 p j ∧ HasTranslationFactorizations 𝓕 p j fl β ld) D c f e

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
