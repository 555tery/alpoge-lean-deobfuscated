/- Reading edition
Defines the bad-place correction sum, coefficient heights, tangent cones, weighted copy
families with gluing and freeness, and explicit height inequalities for general systems,
plane curves and minor-weighted block bounds.
-/

import P.AdditionalResults.W.WeightedBlockHeights

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open NumberField Height MvPolynomial Module

section
variable {F : Type} [Field F]

open Classical in
def blockRadical [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) : ℝ :=
  ∑ᶠ w : FinitePlace F, if ∃ l ∈ Λ, ∃ l', β l' = β l ∧ w (x l) < w (x l') then
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

def coeffHeight2 [NumberField F] {ι τ : Type} (f : ι → MvPolynomial τ F) : ℝ :=
  logHeight fun p : Σ i, (f i).support => (f p.1).coeff p.2

def IsTangentVector {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F)
    (x y : τ → L) : Prop :=
  ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

open Classical in
structure LogTangentForms (F : Type) [Field F] {τ : Type} (Λ : Set τ) where
  m : ℕ
  W : ℕ
  k : ℕ
  N : ℕ
  σ : Fin N × τ → MvPolynomial (τ ⊕ τ) F
  pos : 0 < m
  homogeneous : ∀ p, (σ p).IsWeightedHomogeneous
    (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun l => (if l ∈ Λ then 0 else 1, 1)) (W, m)

open Classical in
def LogTangentForms.eval4 {τ L : Type} {Λ : Set τ} (s : LogTangentForms F Λ) [Field L] [Algebra F L]
    (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))

structure LogTangentForms.AdmissibleAt {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : LogTangentForms F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, IsTangentVector ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.eval4 a b z y =
      z b ^ (s.W + s.k) * s.eval4 a c z y
  radial2 : ∀ y, IsTangentVector ρ z y → ∀ a b (t : F), s.eval4 a b z (y + t • z) = s.eval4 a b z y
  free : ∀ y : τ → AlgebraicClosure F, IsTangentVector ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.eval4 a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y =
        t • (algebraMap F _ ∘ z)

def logSmoothPlaneCurve (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧
      (c ∈ Λ → P c ≠ 0)
end

def tangentFormHeightBound (unitEdge : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
      (ρ : ι → MvPolynomial τ F)
    (s : LogTangentForms F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → unitEdge ∨ Λ = ∅ → Fintype.card ι ≤ n →
        Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.AdmissibleAt ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ blockRadical (fun _ => ()) Λ z +
        A n * (coeffHeight2 ρ + coeffHeight2 s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def planeCurveHeightBound2 (unitEdge : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
      (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → unitEdge ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → logSmoothPlaneCurve Λ G →
        (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤
          blockRadical (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (coeffHeight2 (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

end ArithmeticCore.WeightedCopyFamily

end

namespace ArithmeticCore.WeightedCopyFamily

def tagCoordMap (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
def iteratedTagCoordMap (e : ℕ → ℕ) (n j : ℕ) : ℕ := (tagCoordMap e)^[j] n
def maxIteratedBound (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun j => B (iteratedTagCoordMap e n j) d
def isolatedPointHeightFactor (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
def expandedSystemSize (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
def nullstellensatzDegreeBound (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
def homogeneousHeightErrorFactor (q m : ℕ) : ℕ := (nullstellensatzDegreeBound q m + 1) ^ (2 * q)
def liftedBound (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * isolatedPointHeightFactor (iteratedTagCoordMap e (expandedSystemSize n) (expandedSystemSize n)) +
      expandedSystemSize n + 1 + 8 *
      (n + 1) ^ 3 +
    homogeneousHeightErrorFactor 3 (n + 2) * (n + 1)
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := maxIteratedBound e B (expandedSystemSize n) d

end ArithmeticCore.WeightedCopyFamily

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open NumberField Height MvPolynomial Module WeightedHeightBounds

open Classical in
def weightedMinor {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F)
    (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t,
        if I t ∈ Λ then x (J t) / x (I t) else 1

def weightedMinorHeightBound (unitEdge : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L]
      [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), unitEdge ∨ Λ = ∅ →
        Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, Small2 β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) →
          (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Small2 (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 =
            β ∘ .inl} =>
          weightedMinor Λ x v p.1.1 p.1.2) ≤
          ∑ s, blockLogHeight β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b,
              blockLogHeight β x b + blockRadical β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

end State

end ArithmeticCore.WeightedCopyFamily

end
