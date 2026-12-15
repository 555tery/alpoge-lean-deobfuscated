/- Reading edition
Defines bounded algebraic data and orbit intersection times, then formulates eventual
diagonal periodicity and coverage by bounded cones with pairwise disjoint generator
supports.
-/

import P.AdditionalResults.P.ProjectiveLineOrbitIndexSets
set_option autoImplicit false

namespace BoundConditions
open E291425

def Size2 (σ : ℕ) (a : Qbar) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure Data2 (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  d : ι → ℕ
  f : ∀ i, ProjectiveEndomorphism 1 (d i)
  x : ι → Fin 2 → Qbar
  W : Set (MvPolynomial (ι × Fin 2) Qbar)
  card : Fintype.card ι ≤ σ
  deg : ∀ i, 2 ≤ d i ∧ d i ≤ σ
  map : ∀ i j m, Size2 σ (((f i).F j).coeff m)
  point : ∀ i, x i ≠ 0 ∧ ∀ j, Size2 σ (x i j)
  forms2 : ∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, Size2 σ (A.coeff m)

def Data2.returnTimes {σ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (D : Data2 σ ι) : Set (ι → ℕ) :=
  {n | ∀ A ∈ D.W, MvPolynomial.eval (fun p => (D.f p.1).quartic_symmetries (D.x p.1) (n p.1) p.2) A = 0}

def Split2 : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : Data2 σ ι) (n : ℕ), ack 20 σ ≤ n →
  ((fun _ => n) ∈ D.returnTimes ↔ (fun _ => n + (ack 20 σ).factorial) ∈ D.returnTimes)

def lineFamilyEstimates : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : Data2 σ ι), ∀ n ∈ D.returnTimes,
  ∃ (n₀ : ι → ℕ) (V : Finset (ι → ℕ)), (∀ i, n₀ i ≤ ack 30 σ) ∧ (∀ v ∈ V, ∀ i, v i ≤ ack 30 σ) ∧
    (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ∀ i, v i = 0 ∨ v' i = 0) ∧ n ∈ SupportingFramework.cone2 n₀ V ∧ SupportingFramework.cone2 n₀ V ⊆ D.returnTimes

end BoundConditions
