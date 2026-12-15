/- Reading edition
Defines weighted minor heights and explicit constants, then formulates reductions through
Jacobian systems, tangent directions and homogeneous polynomial estimates to obtain height
inequalities.
-/

import P.Arithmetic.L.LogarithmicTangentHeightStatements

namespace ArithmeticCore.WeightedCopyFamily

def tagCoordMap (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
def iteratedTagCoordMap (e : ℕ → ℕ) (n j : ℕ) : ℕ := (tagCoordMap e)^[j] n
def maxIteratedBound (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun j => B (iteratedTagCoordMap e n j) d
def isolatedPointHeightFactor (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
def expandedSystemSize (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
def nullstellensatzDegreeBound (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
def homogeneousHeightErrorFactor (q m : ℕ) : ℕ := (nullstellensatzDegreeBound q m + 1) ^ (2 * q)
def liftedBound (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * isolatedPointHeightFactor (iteratedTagCoordMap e (expandedSystemSize n) (expandedSystemSize n)) + expandedSystemSize n + 1 + 8 * (n + 1) ^ 3 +
    homogeneousHeightErrorFactor 3 (n + 2) * (n + 1)
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := maxIteratedBound e B (expandedSystemSize n) d

end ArithmeticCore.WeightedCopyFamily

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open NumberField Height MvPolynomial Module HeightFunctions

open Classical in
def weightedMinor {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t, if I t ∈ Λ then x (J t) / x (I t) else 1

def weightedMinorHeightBound (baseProp : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L] [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), baseProp ∨ Λ = ∅ → Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, Small2 β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Small2 (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
          weightedMinor Λ x v p.1.1 p.1.2) ≤
          ∑ s, blockLogHeight β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, blockLogHeight β x b + blockRadical β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def EmptySetBoundReduction : Prop := ∀ e C, EliminationBound e C → weightedMinorHeightBound False Set.univ e C C

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

structure NonsingularRelationSystem (β : τ → Bool) (x : τ → F) (n : ℕ) where
  D : Finset τ
  R : τ → MvPolynomial τ ℤ
  small : ∀ l ∈ D, Small2 β n (R l)
  zero : ∀ l ∈ D, aeval x (R l) = 0
  jacobian : (Matrix.of fun i j : D => aeval x (pderiv j.1 (R i.1))).det ≠ 0
  base : ∀ l ∈ D, β l = true → ∀ l' ∈ (R l).vars, β l' = true

def NonsingularRelationSystem.Dual {β : τ → Bool} {x : τ → F} {n : ℕ} (S : NonsingularRelationSystem β x n) (v : τ → τ → F) : Prop :=
  ∀ s ∉ S.D, (∀ t ∉ S.D, v s t = if s = t then 1 else 0) ∧ ∀ i ∈ S.D, ∑ l, v s l * aeval x (pderiv l (S.R i)) = 0
end State

def DualDerivationsExist : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n : ℕ)
  (S : NonsingularRelationSystem β x n), ∃ v, S.Dual v

def VerticalTangentProperties : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n : ℕ)
  (S : NonsingularRelationSystem β x n) (v : τ → τ → F), S.Dual v → (∀ s ∉ S.D, β s = false → ∀ l, β l = true → v s l = 0) ∧
    ∀ l, β l = false → x l = ∑ s ∈ Finset.univ.filter (fun s => s ∉ S.D ∧ β s = false), x s * v s l

def RelationExtension : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n n' : ℕ)
  (S : NonsingularRelationSystem β x n) (v : τ → τ → F) (H : MvPolynomial τ ℤ) (s : τ), S.Dual v → n ≤ n' → Small2 β n' H → aeval x H = 0 →
    s ∉ S.D → ∑ l, v s l * aeval x (pderiv l H) ≠ 0 → (β s = true → ∀ l ∈ H.vars, β l = true) →
    ∃ S' : NonsingularRelationSystem β x n', S'.D = insert s S.D

def existsSimpleVanishingRelation : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool) (x : τ → F)
  (e : ℕ) (H : MvPolynomial τ ℤ), H ≠ 0 → Small2 β e H → aeval x H = 0 →
    ∃ (H' : MvPolynomial τ ℤ) (s : τ), s ∈ H.vars ∧ H'.vars ⊆ H.vars ∧ Small2 β ((e + 1) ^ (e + 1)) H' ∧ aeval x H' = 0 ∧
      aeval x (pderiv s H') ≠ 0 ∧ (β s = true → ∀ l ∈ H'.vars, β l = true)

def stateBoundFromWeightedMinorBound : Prop := ∀ baseProp 𝒟 e B C, weightedMinorHeightBound baseProp 𝒟 e B C →
  ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [NumberField F] (β : τ → Bool) (x : τ → F) (n : ℕ)
    (S : NonsingularRelationSystem β x n) (v : τ → τ → F) (Λ : Set τ), S.Dual v → baseProp ∨ Λ = ∅ → Fintype.card τ ≤ n → finrank ℚ F ∈ 𝒟 →
    (∀ l ∈ Λ, x l ≠ 0) →
    (∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ Small2 β (e n) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0) ∨
      logHeight (fun p : {p : ({s // s ∉ S.D} → τ) × ({s // s ∉ S.D} → τ) //
          β ∘ p.1 = β ∘ Subtype.val ∧ β ∘ p.2 = β ∘ Subtype.val} => weightedMinor Λ x (fun s => v s.1) p.1.1 p.1.2) ≤
        ∑ s : {s // s ∉ S.D}, blockLogHeight β x (β s.1) + (1 / (n + 1) : ℝ) * ∑ b, blockLogHeight β x b + blockRadical β Λ x +
          B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def weightedTangentMinorHeight {τ F : Type} [Field F] [NumberField F] {q : ℕ} (Λ : Set τ) (z : τ → F) (y : Fin q → τ → F) : ℝ :=
  logHeight fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) => weightedMinor Λ z (Fin.cons z y) p.1 p.2

def WeightedCopyReduction : Prop := VerticalTangentProperties → ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
  [Field F] [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : NonsingularRelationSystem Sum.isLeft (Sum.elim c z) n)
  (v : κ ⊕ τ → κ ⊕ τ → F) (Λ : Set τ), S.Dual v → z ≠ 0 →
    ∃ (q : ℕ) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}), z (s 0) ≠ 0 ∧
      LinearIndependent F (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) ∧
      weightedTangentMinorHeight Λ z (fun j : Fin q => v (.inr (s j.succ)) ∘ .inr) ≤
        logHeight (fun p : {p : ({s // s ∉ S.D} → κ ⊕ τ) × ({s // s ∉ S.D} → κ ⊕ τ) //
          Sum.isLeft ∘ p.1 = Sum.isLeft ∘ Subtype.val ∧ Sum.isLeft ∘ p.2 = Sum.isLeft ∘ Subtype.val} =>
            weightedMinor (Sum.inr '' Λ) (Sum.elim c z) (fun s => v s.1) p.1.1 p.1.2)

def ExistsKernelVectorOfSignedMinors : Prop := ∀ (μ ν F : Type) [Fintype μ] [Fintype ν] [Field F] (M : Matrix μ ν F),
  Fintype.card μ < Fintype.card ν → ∃ (r : ℕ) (u : ν → F), r ≤ Fintype.card μ ∧ u ≠ 0 ∧ M.mulVec u = 0 ∧
    ∀ j, u j = 0 ∨ ∃ (a : Fin r → μ) (b : Fin r → ν), u j = (M.submatrix a b).det ∨ u j = -(M.submatrix a b).det

def vanishingCoefficientAtSimpleZero : Prop := ∀ (ν F : Type) [Fintype ν] [DecidableEq ν] [Field F] (f : ν → MvPolynomial ν F)
  (g : MvPolynomial ν F) (x : ν → F) (P : MvPolynomial ν (Polynomial F)), P ≠ 0 → (∀ i, eval x (f i) = 0) →
    (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 → eval₂ (Polynomial.aeval g).toRingHom f P = 0 →
    ∃ α, P.coeff α ≠ 0 ∧ (P.coeff α).eval (eval x g) = 0

def IsolatedPointHeightBound : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F] [NumberField F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : NonsingularRelationSystem Sum.isLeft (Sum.elim c z) n) (s : τ), Fintype.card (κ ⊕ τ) ≤ n → z s ≠ 0 →
    (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → logHeight z ≤ isolatedPointHeightFactor n * (logHeight c + finrank ℚ F)
def IsolatedPointHeightReduction : Prop := ExistsKernelVectorOfSignedMinors → vanishingCoefficientAtSimpleZero → IsolatedPointHeightBound

def pointOrTangentHeightBound (baseProp : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (z : τ → F), finrank ℚ F ∈ 𝒟 → baseProp ∨ Λ = ∅ → Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 →
    (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) → (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) →
      logHeight z ≤ isolatedPointHeightFactor (iteratedTagCoordMap e (expandedSystemSize n) (expandedSystemSize n)) * (coeffHeight2 ρ + finrank ℚ F) ∨
      ∃ (q : ℕ) (y : Fin q → τ → F), 0 < q ∧ (∀ j, IsTangentVector ρ z (y j)) ∧
        LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) ∧
        weightedTangentMinorHeight Λ z y ≤ (q + 1 + 1 / (n + 1) : ℝ) * logHeight z + (expandedSystemSize n + 1) * coeffHeight2 ρ +
          blockRadical (fun _ => ()) Λ z + lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + lift e C n (finrank ℚ F)
def pointOrTangentBoundReduction : Prop := DualDerivationsExist → VerticalTangentProperties → RelationExtension → existsSimpleVanishingRelation → stateBoundFromWeightedMinorBound → WeightedCopyReduction → IsolatedPointHeightBound →
  ∀ baseProp 𝒟 e B C, weightedMinorHeightBound baseProp 𝒟 e B C → pointOrTangentHeightBound baseProp 𝒟 e B C

def tangentFormMinorLowerBound : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : LogTangentForms F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F),
  Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.AdmissibleAt ρ z →
    (∀ j, IsTangentVector ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    (q + 1 + q * s.k / s.m : ℝ) * logHeight z ≤
      weightedTangentMinorHeight Λ z y + q / s.m * coeffHeight2 s.σ + 8 * (n + 1) ^ 3 * finrank ℚ F

def EffectiveNullstellensatz : Prop := ∀ (q m : ℕ) (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin q) K),
  (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
  ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous (nullstellensatzDegreeBound q m) → g ∈ Ideal.span (Set.range f)
def homogeneousImageHeightLowerBound : Prop := ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (f : ι → MvPolynomial (Fin q) F),
  (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) → ∀ x : Fin q → F,
    m * logHeight x ≤ logHeight (fun a => eval x (f a)) + homogeneousHeightErrorFactor q m * (coeffHeight2 f + finrank ℚ F)
def heightBoundFromIdealMembership : Prop := EffectiveNullstellensatz → homogeneousImageHeightLowerBound
def planeCurveMinorLowerBound : Prop := ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
  (z : Fin 3 → F) (q : ℕ) (y : Fin q → Fin 3 → F), G.IsHomogeneous N → logSmoothPlaneCurve Λ G → (∀ l ∈ Λ, z l ≠ 0) →
    eval z G = 0 → 0 < q → (∀ j, IsTangentVector (fun _ : Unit => G) z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) → q = 1 ∧
      (N - 1 + Λ.card : ℝ) * logHeight z ≤ weightedTangentMinorHeight (Λ : Set (Fin 3)) z y +
        (homogeneousHeightErrorFactor 3 (N + 2) * (N + 1) : ℕ) * (coeffHeight2 (fun _ : Unit => G) + finrank ℚ F)
def planeCurveBoundFromImageBound : Prop := homogeneousImageHeightLowerBound → planeCurveMinorLowerBound

def TangentAndPlaneCurveHeightReduction : Prop := tangentFormMinorLowerBound → planeCurveMinorLowerBound → ∀ baseProp 𝒟 e B C, pointOrTangentHeightBound baseProp 𝒟 e B C →
  tangentFormHeightBound baseProp 𝒟 (liftedBound e) (lift e B) (lift e C) ∧ planeCurveHeightBound2 baseProp 𝒟 (liftedBound e) (lift e B) (lift e C)
def LiftComputability : Prop := ∀ e C, Computable e → Computable₂ C → Computable (liftedBound e) ∧ Computable₂ (lift e C)

end ArithmeticCore.WeightedCopyFamily
