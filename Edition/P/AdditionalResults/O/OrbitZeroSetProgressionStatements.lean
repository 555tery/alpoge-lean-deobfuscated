/- Reading edition
Defines homogeneous self-maps of projective space over ℚ̄, their iterates and Jacobian,
and states that the times an orbit lands on a homogeneous zero set form finitely many
arithmetic progressions.
-/

import Mathlib

namespace E291425
open MvPolynomial
noncomputable section

abbrev Qbar : Type := AlgebraicClosure ℚ

structure ProjectiveEndomorphism (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) Qbar
  homogeneous : ∀ i, (F i).IsHomogeneous d
  hSolutions : ∀ y : Fin (N + 1) → Qbar, (∀ i, eval y (F i) = 0) → y = 0

variable {N d : ℕ}

def ProjectiveEndomorphism.quartic_symmetries (f : ProjectiveEndomorphism N d) (x : Fin (N + 1) → Qbar) (n : ℕ) : Fin (N + 1) → Qbar :=
  (fun y i => eval y (f.F i))^[n] x

def ProjectiveEndomorphism.base_scale_input (f : ProjectiveEndomorphism N d) : MvPolynomial (Fin (N + 1)) Qbar := (Matrix.of fun i j => pderiv j (f.F i)).det

def ProjectiveEndomorphism.returnTimes (f : ProjectiveEndomorphism N d) (x : Fin (N + 1) → Qbar) (W : Set (MvPolynomial (Fin (N + 1)) Qbar)) : Set ℕ :=
  {n | ∀ A ∈ W, eval (f.quartic_symmetries x n) A = 0}

def AllHomogeneous (W : Set (MvPolynomial (Fin (N + 1)) Qbar)) : Prop := ∀ A ∈ W, ∃ m, A.IsHomogeneous m

def HasDimAtMostOne (W : Set (MvPolynomial (Fin (N + 1)) Qbar)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra Qbar L] (y : Fin (N + 1) → L) (b : Fin (N + 1)), y b = 1 →
    (∀ A ∈ W, aeval y A = 0) → Algebra.trdeg Qbar (IntermediateField.adjoin Qbar (Set.range y)) ≤ 1

def IsFiniteUnionOfProgressions (S : Set ℕ) : Prop := ∃ T : Finset (ℕ × ℕ), S = {n | ∃ p ∈ T, ∃ j, n = p.1 + p.2 * j}

def PlaneOrbitHitsArithmeticProgressions : Prop := ∀ (d : ℕ) (f : ProjectiveEndomorphism 2 d), 2 ≤ d → ∀ x : Fin 3 → Qbar, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin 3) Qbar), AllHomogeneous W → IsFiniteUnionOfProgressions (f.returnTimes x W)

def OrbitEventualPeriodicityOfFiniteHits : Prop := ∀ (N d : ℕ) (f : ProjectiveEndomorphism N d), 2 ≤ d → ∀ x : Fin (N + 1) → Qbar, x ≠ 0 →
  (f.returnTimes x {f.base_scale_input}).Finite → ∀ W : Set (MvPolynomial (Fin (N + 1)) Qbar), AllHomogeneous W → HasDimAtMostOne W →
    IsFiniteUnionOfProgressions (f.returnTimes x W)

end
end E291425
