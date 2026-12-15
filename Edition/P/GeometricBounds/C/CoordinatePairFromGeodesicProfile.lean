/- Reading edition
Constructs a pair by omitting the zero coordinate, verifies boundedness and duality, and
identifies its logarithmic Jacobian using determinant invariance under transposition.
-/

import P.GeometricBounds.P.PeriodAndDivisorialBoundInterfaces

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.DifferentialFieldPresentation
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

variable {d : ℕ} (X : DifferentialFieldPresentation d)

theorem basis_index_ne_zero (i : Fin X.n) : X.T i ≠ 0 := fun h => X.basis.1.ne_zero i (by simp [h, X.zero])

theorem succ_coordinate_ne_zero (b : Fin (d + 1)) : X.y b.succ ≠ 0 := fun h => Fin.succ_ne_zero b (X.injective (h.trans X.zero.symm))

abbrev toPair2 {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e)
    (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0) : Pair where
  K := X.K
  M := d
  x := X.y ∘ Fin.succ
  x_zero := X.one
  x_ne := X.succ_coordinate_ne_zero
  auxProof := by
    refine top_unique (X.top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [X.zero]
    exact zero_mem _
  n := X.n
  shiftDerivation := X.D
  r := 1
  g _ := g
  deg _ := e
  homogeneous _ := hg
  proper := ⟨0, h₀⟩

def index (i : Fin X.n) : Fin (d + 1) := (X.T i).pred (X.basis_index_ne_zero i)

theorem succ_comp_index_eq_basis {F : Type} (y : Fin (d + 2) → F) : (y ∘ Fin.succ) ∘ X.index = y ∘ X.T := by
  ext i
  simp [index]

variable {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e) (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0)

theorem pair_bounded_of_graded_family {s : ℕ} (h : X.StructuralData s X.y) (hs : Bounded2 s g) : PairBounded2 s (X.toPair2 hg h₀) X.index := by
  refine ⟨(Nat.le_succ _).trans h.1, ?_, fun b => ?_, fun _ => hs⟩ <;> simp only [X.succ_comp_index_eq_basis]
  exacts [X.basis.1, h.2 _]

theorem to_pair_dual_to_coordinates : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (X.toPair2 hg h₀) X.index := fun i j => by
  simpa [index, @eq_comm _ i j] using X.dual j i

theorem to_pair_log_jacobian_eq2 (u : Fin X.n → X.K) : (X.toPair2 hg h₀).logJacobian2 u = placeVolumeSum X.D u :=
  (Matrix.det_transpose _).symm

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.DifferentialFieldPresentation
