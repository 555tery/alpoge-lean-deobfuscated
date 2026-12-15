/- Reading edition
Defines tangent vectors, spanning, equivariance, smallness, multilinear multiplicity
vanishing, and the four main explicit arithmetic height and tangent inequalities bundled
into the final computable theorem statement.
-/

import P.Vojta.E.ExplicitAckermannArithmeticBounds

noncomputable section

namespace ArithmeticCore.TangentBounds

open StatementData NumberField Height MvPolynomial Module Matrix ArithmeticCore.V ArithmeticCore.V.Vojta
open Fintype (card)

section

variable {ι F : Type} [Fintype ι] [Field F]

def weightTarget (x u : ι → F) (p : MvPolynomial ι ℤ) : F := ∑ l, u l * aeval x (pderiv l p)

def TangentToBoundedRelations (g : ℕ) (x u : ι → F) : Prop := ∀ p, Bounded2 g p → aeval x p = 0 → weightTarget x u p = 0

def ExceptionalOrIndependentColumns (g e : ℕ) {τ : Type} (x : ι → F) (u : τ → ι → F) : Prop :=
  ∀ n ≤ g, ∀ T : Fin n → ι, Exceptional2 e (x ∘ T) ∨ LinearIndependent F fun t a => u a (T t)

def EndomorphismCompatible {τ : Type} (x : ι → F) (u : τ → ι → F) : Prop :=
  ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l'

def localLogDerivativeSize {κ : Type} (w : AbsoluteValue F ℝ) (y v : ι → F) (b : ι) (p : κ → MvPolynomial ι ℤ) (e : κ → ℕ) : ℝ :=
  max (⨆ a, w ((v a * y b - y a * v b) / y b ^ 2)) (⨆ j, w (weightTarget y v (p j) / aeval y (p j) - e j * v b / y b))

def UnitRatioBound (w : AbsoluteValue F ℝ) (x t : ι → F) : Prop := ∀ l, w (t l / x l) ≤ 1

def VanishesAboveMultiplicity (k : ℕ) {N : ℕ} {V : Type} [AddCommGroup V] [Module F V] (Ψ : MultilinearMap F (fun _ : Fin N => V) F) :
    Prop := ∀ (t : Fin N → V) (S : Finset (Fin N)) (t₀ : V), k < S.card → (∀ i ∈ S, t i = t₀) → Ψ t = 0

variable [NumberField F]

def FinitePlaceRatioBounds (w : FinitePlace F) (x t : ι → F) : Prop :=
  ∀ l, w (t l / x l) ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ (w (x l) = 1 → w (t l / x l) ≤ 1)

def Small2 (Λ : ℝ) {τ : Type} (x : ι → F) (u : τ → ι → F) : Prop :=
  (∀ (v : InfinitePlace F) a l, v (u a l / x l) ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ,
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace F, w ((q : ℕ) : F) < 1 → ∀ l, ∃ c : F, w c ≤ 1 ∧
      (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

def HasSmallTangentFrame (g e : ℕ) (Λ : ℝ) (x : ι → F) : Prop := ∃ s ≤ e, ∃ u : Fin s → ι → F,
  (∀ a, TangentToBoundedRelations g x (u a)) ∧ ExceptionalOrIndependentColumns g e x u ∧ EndomorphismCompatible x u ∧ Small2 Λ x u

end

variable (G : ℕ → ℕ)

def SmallTangentFrameBound : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F), card ι ≤ g →
  finrank ℚ F ≤ g → (∀ l, x l ≠ 0) → HasSmallTangentFrame g (G g) ((∑ l, ht (x l)) / (g + 1)) x

def SingleTangentLogSumBound : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F), card ι ≤ g →
  finrank ℚ F ≤ g → (∀ l, x l ≠ 0) → ∃ v : ι → F, TangentToBoundedRelations g x v ∧ (∀ l, v l ≠ 0 ∨ ht (x l) ≤ G g) ∧
    ∀ a b, placeLogSum (fun l => v l / x l) (fun l (_ : Unit) => x l) a b ≤
      Real.log |(discr F : ℝ)| + (∑ l, logHeight₁ (x l)) / (g + 1) + G g

def ProjectiveTangentHeightBound : Prop := ∀ (g : ℕ) (ι κ μ ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (p : κ → μ → MvPolynomial ι ℤ) (e : κ → ℕ) (f : ν → MvPolynomial ι ℤ × MvPolynomial ι ℤ) (n : ν → ℕ),
  card ι + card κ + card μ + card ν ≤ g → (∀ j k, (p j k).IsHomogeneous (e j) ∧ Bounded2 g (p j k)) →
  (∀ i, (f i).1.IsHomogeneous (n i) ∧ (f i).2.IsHomogeneous (n i) ∧ Bounded2 g (f i).1 ∧ Bounded2 g (f i).2) →
  ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), finrank ℚ F ≤ g → y ≠ 0 → (∀ j, ∃ k, aeval y (p j k) ≠ 0) →
    ∃ v : ι → F, (∀ (r : MvPolynomial ι ℤ) m, r.IsHomogeneous m → Bounded2 g r → aeval y r = 0 → weightTarget y v r = 0) ∧
      ((∃ a b, v a * y b ≠ y a * v b) ∨ logHeight y ≤ G g) ∧
      (∀ i, aeval y (f i).2 ≠ 0 → weightTarget y v (f i).1 * aeval y (f i).2 ≠ aeval y (f i).1 * weightTarget y v (f i).2 ∨
        ht (aeval y (f i).1 / aeval y (f i).2) ≤ G g) ∧
      ∀ (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ),
        (∀ (w : AbsoluteValue F ℝ) a, w (y a) ≤ w (y (b w))) →
        (∀ (w : AbsoluteValue F ℝ) j k', w (aeval y (p j k')) ≤ w (aeval y (p j (k w j)))) →
        let size := fun w : AbsoluteValue F ℝ => Real.log (localLogDerivativeSize w y v (b w) (fun j => p j (k w j)) e)
        (Function.support fun w : FinitePlace F => size w.1).Finite ∧
          ∑ w : InfinitePlace F, w.mult * size w.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
            (∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval y (p j k)) < w (y a) ^ e j), importedCharts.logNorm2 w) +
              Real.log |(discr F : ℝ)| + logHeight y / (g + 1) + G g

def MultilinearTangentBound : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), IsTangentData ρ x v → (∀ l, x l ≠ 0) → Exceptional2 (G g) (x ∘ .inl) ∨
      ∀ (N k : ℕ) (Ψ : MultilinearMap F (fun _ : Fin N => σ → F) F) (A : InfinitePlace F → ℝ) (B : FinitePlace F → ℝ),
        Ψ ≠ 0 → VanishesAboveMultiplicity k Ψ → (Function.support B).Finite →
        (∀ (w : InfinitePlace F) t, (∀ i, UnitRatioBound w.1 x (t i ᵥ* Matrix.of v)) → w (Ψ t) ≤ Real.exp (-A w)) →
        (∀ (w : FinitePlace F) t t₀, FinitePlaceRatioBounds w x (t₀ ᵥ* Matrix.of v) →
          (∀ i, t i = t₀ ∨ UnitRatioBound w.1 x (t i ᵥ* Matrix.of v)) → w (Ψ t) ≤ Real.exp (-B w)) →
        ∑ w : InfinitePlace F, w.mult * A w + ∑ᶠ w, B w ≤
          k * Real.log |(discr F : ℝ)| + N * ((∑ l, logHeight₁ (x l)) / (g + 1) + finrank ℚ F)

def const : ℕ → ℕ := jump2^[4] Main7.strongAckermannBound

def ExplicitInequalities2 : Prop :=
  Computable const ∧ SmallTangentFrameBound const ∧ SingleTangentLogSumBound const ∧ ProjectiveTangentHeightBound const ∧ MultilinearTangentBound const

end ArithmeticCore.TangentBounds
