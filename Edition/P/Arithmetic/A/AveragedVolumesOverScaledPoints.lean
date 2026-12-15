/- Reading edition
Defines orthonormal bases for valuations, covolumes via special linear infima, scaled
Gauss points of a transcendental parameter, an averaging functional over them, averaged
log covolumes and a slope bound condition.
-/

import Mathlib

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField Module
open scoped NNReal

def size2 (x : ℝ≥0) : ℝ := -Real.log x

section Local
variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def IsOrthonormal2 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ a : Fin r → Ω, ν (∑ i, a i • e i) = Finset.univ.sup fun i => b (a i)

def HasOrthogonalBasis (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) : Prop :=
  ∃ (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ IsOrthonormal2 b ν e

variable (Ω) in
def determinantNorm (ν : V → ℝ≥0) (e : Fin r → V) : ℝ≥0 := ⨅ g : Matrix.SpecialLinearGroup (Fin r) Ω, ∏ i, ν (∑ j, g.1 i j • e j)

open Classical in
def base_proof (W : Submodule Ω V) : Fin (finrank Ω W) → V :=
  if _h : Module.Finite Ω W then fun i => (finBasis Ω W i).1 else 0

def drop (ν ν' : V → ℝ≥0) (W : Submodule Ω V) : ℝ := size2 (determinantNorm Ω ν (base_proof W)) - size2 (determinantNorm Ω ν' (base_proof W))

def quotientNorm2 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) (y : V') : ℝ≥0 := sInf {s | ∃ v ∈ W, f v = y ∧ ν v = s}

def spanGauge (b : Valuation Ω ℝ≥0) (A : Set V) (v : V) : ℝ≥0 :=
  sInf {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V), (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}

end Local

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure FunctionFieldBase : Prop where
  char : CharZero L
  baseClosed : IsAlgClosed L
  closed : IsAlgClosed Ω
  trans : Transcendental L t
  alg : Algebra.IsAlgebraic L⟮t⟯ Ω

def NormalizedPlace : Type := {b : Valuation Ω ℝ≥0 // (∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1) ∧
  (size2 (b t) = -1 ∨ ∃ c : L, size2 (b (t - algebraMap L Ω c)) = 1)}

def FiniteIntermediateField : Type := {N : IntermediateField L⟮t⟯ Ω // FiniteDimensional L⟮t⟯ N}

variable {L t}

def NormalizedPlace.IsPullbackBy (b : NormalizedPlace L t) (γ : Ω → Ω) (b' : NormalizedPlace L t) : Prop := ∀ a, b'.1 a = b.1 (γ a)

def NormalizedPlace.MutuallyComparable (N : FiniteIntermediateField L t) (b b' : NormalizedPlace L t) : Prop := ∀ a ∈ N.1, b.1 a = b'.1 a

def NormalizedPlace.positiveOrderInf (N : FiniteIntermediateField L t) (b : NormalizedPlace L t) : ℝ := sInf {s | 0 < s ∧ ∃ w ∈ N.1, size2 (b.1 w) = s}

def AlmostEverywhereOnPlaces (p : NormalizedPlace L t → Prop) : Prop := ∃ a : Ω, a ≠ 0 ∧ ∀ b : NormalizedPlace L t, b.1 a = 1 → p b

def IsAdmissiblePlaceFunction (φ : NormalizedPlace L t → ℝ) : Prop := (∃ N, ∀ b b', NormalizedPlace.MutuallyComparable N b b' → φ b = φ b') ∧ AlmostEverywhereOnPlaces fun b => φ b = 0

open Classical in
structure IsPlaceAverage (I : (NormalizedPlace L t → ℝ) → ℝ) : Prop where
  add : ∀ φ ψ, IsAdmissiblePlaceFunction φ → IsAdmissiblePlaceFunction ψ → I (φ + ψ) = I φ + I ψ
  smul : ∀ (c : ℝ) φ, IsAdmissiblePlaceFunction φ → I (c • φ) = c * I φ
  nonneg : ∀ φ, IsAdmissiblePlaceFunction φ → 0 ≤ φ → 0 ≤ I φ
  place : ∀ (N : FiniteIntermediateField L t) b, I (fun b' => if NormalizedPlace.MutuallyComparable N b b' then b.positiveOrderInf N else 0) = 1 / finrank L⟮t⟯ N.1

def mean2 : (NormalizedPlace L t → ℝ) → ℝ := Classical.epsilon IsPlaceAverage

variable {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

def IsGaloisEquivariantNormFamily (N : FiniteIntermediateField L t) (ν : NormalizedPlace L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ (γ : Ω ≃ₐ[N.1] Ω) b b', b.IsPullbackBy γ b' → ∀ a : Fin r → Ω, ν b' (∑ i, a i • e i) = ν b (∑ i, γ (a i) • e i)

def HasGaloisOrthonormalBasis (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V) : Prop := (∀ b, HasOrthogonalBasis b.1 (ν b) W) ∧
  ∃ (N : FiniteIntermediateField L t) (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ IsGaloisEquivariantNormFamily N ν e ∧
    AlmostEverywhereOnPlaces fun b => IsOrthonormal2 b.1 (ν b) e

def avgLogCovolume (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V) : ℝ := mean2 fun b => size2 (determinantNorm Ω (ν b) (base_proof W))

def vectorDegree (ν : NormalizedPlace L t → V → ℝ≥0) (v : V) : ℝ := mean2 fun b => size2 (ν b v)

def IsSlopeBounded (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ) : Prop :=
  ∀ W' ≤ W, -(a * (finrank Ω W - finrank Ω W' : ℝ)) ≤ avgLogCovolume ν W - avgLogCovolume ν W'

end ArithmeticCore.ValuedFunctionFields
