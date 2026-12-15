/- Reading edition
Defines weighted homogeneous tangent forms, their compatibility conditions, and several
uniform and effective height inequalities for polynomial systems and plane curves.
-/

import P.AdditionalResults.E.EffectiveWeightedTangentHeightBounds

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

def IsTangentVector {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F) (x y : τ → L) : Prop :=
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
def LogTangentForms.value2 {τ L : Type} {Λ : Set τ} (s : LogTangentForms F Λ) [Field L] [Algebra F L] (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))

structure LogTangentForms.AdmissibleAt {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : LogTangentForms F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, IsTangentVector ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.value2 a b z y = z b ^ (s.W + s.k) * s.value2 a c z y
  pairCondition : ∀ y, IsTangentVector ρ z y → ∀ a b (t : F), s.value2 a b z (y + t • z) = s.value2 a b z y
  free : ∀ y : τ → AlgebraicClosure F, IsTangentVector ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.value2 a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y = t • (algebraMap F _ ∘ z)

def logSmoothPlaneCurve (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧ (c ∈ Λ → P c ≠ 0)
end

def tangentFormHeightBound (baseProp : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : LogTangentForms F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → baseProp ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.AdmissibleAt ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ blockRadical (fun _ => ()) Λ z +
        A n * (coeffHeight2 ρ + coeffHeight2 s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def planeCurveHeightBound2 (baseProp : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → baseProp ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → logSmoothPlaneCurve Λ G → (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤ blockRadical (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (coeffHeight2 (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def Uniform3 : Prop := ∃ A C, tangentFormHeightBound True Set.univ A C C ∧ planeCurveHeightBound2 True Set.univ A C C

def AbcCriteria : Prop := ∀ d, ∃ A C, tangentFormHeightBound True {d} A (fun _ _ => 1) C ∧ planeCurveHeightBound2 True {d} A (fun _ _ => 1) C

def CombinedExplicitBoundsForm : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧
  tangentFormHeightBound False Set.univ A C C ∧ planeCurveHeightBound2 False Set.univ A C C

def NumberFields : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ),
  tangentFormHeightBound True Set.univ A (fun n _ => B n) C ∧ planeCurveHeightBound2 True Set.univ A (fun n _ => B n) C

end ArithmeticCore.WeightedCopyFamily
