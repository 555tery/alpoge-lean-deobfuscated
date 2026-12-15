/- Reading edition
Constructs a Boolean local-application map supported at two distinct vertices that moves
the control coordinate of a controlled tensor from one vertex to the other using a
diagonal indicator.
-/

module

public import P.Auxiliary.L.LocalKernelApplication

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem controlledTensor_move_control [∀ v, DecidableEq (X v)] {A : Type} [Fintype A] [DecidableEq A] (u q : V) (h : u ≠ q)
    (a₀ : A) : ∃ B : ∀ v, X v × A → (X v × A) × A → Bool,
      (∀ v, v ≠ u → v ≠ q → ∀ a b, B v a b = decide (b = ((a.1, a₀), a₀))) ∧
      ∀ G : A → (∀ v, X v) → ℚ,
        controlledTensor q G = localApply (fun v a b => if B v a b then 1 else 0) (tensor2 (controlledTensor u G)
            (diagonalIndicator (A := A) {u, q})) := by
  refine ⟨fun v a b => decide (b.1.1 = a.1 ∧ if v = u then b.1.2 = b.2 else
    b.1.2 = a₀ ∧ b.2 = if v = q then a.2 else a₀), fun v hu hq a b => ?_, fun G => funext fun z => ?_⟩
  · simp [hu, hq, Prod.ext_iff, and_assoc]
  rw [localApply_eq_single _ _ z fun v =>
    (((z v).1, if v = u then (z q).2 else a₀), if v = u ∨ v = q then (z q).2 else a₀)]
  · rw [prod_eq_one, one_mul]
    · simp [tensor2, controlledTensor, diagonalIndicator]
    · intro v _
      by_cases hu : v = u
      · simp [hu]
      · by_cases hq : v = q
        · subst hq
          simp [hu]
        · simp [hu, hq]
  · intro w hw hWCond
    have hSndEq : (w u).2 = (w q).2 := by
      by_contra hc
      exact hWCond (by simp [tensor2, diagonalIndicator, hc])
    have hq : (w q).2 = (z q).2 := by
      have := hw q
      simp [h.symm] at this
      exact this.2.2
    funext v
    have hWAtV := hw v
    by_cases hu : v = u
    · subst hu
      simp at hWAtV
      simp [Prod.ext_iff, hWAtV.1, hWAtV.2, hSndEq, hq]
    · by_cases hq' : v = q
      · subst hq'
        simp [hu] at hWAtV
        simp [Prod.ext_iff, hu, hWAtV]
      · simp [hu, hq'] at hWAtV
        simp [Prod.ext_iff, hu, hq', hWAtV]

end AuxiliaryTheory
