/- Reading edition
Constructs a polynomial derivation by weighting partial derivatives with signed minors and
descends the Jacobian determinant formula to the presented algebra.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace exists_jacobian_derivation

open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

def jacobianCofactor (f : Fin n → MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) A :=
  (-1) ^ (j : ℕ) * ((Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) 0 f i)).submatrix
    Fin.succ j.succAbove).det

def jacobianDerivation (f : Fin n → MvPolynomial (Fin (n + 1)) A) :
    Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A) :=
  ∑ j, jacobianCofactor f j • pderiv j

theorem sum_derivation_apply8 {ι : Type} (s : Finset ι)
    (D : ι → Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A))
    (p : MvPolynomial (Fin (n + 1)) A) : (∑ i ∈ s, D i) p = ∑ i ∈ s, D i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem jacobian_derivation_eq_jacobian_det (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    jacobianDerivation f p = jacobianDet2 f p := by
  rw [jacobianDet2, Matrix.det_succ_row_zero]
  simp only [jacobianDerivation, sum_derivation_apply8, Derivation.smul_apply, smul_eq_mul,
    jacobianCofactor, Matrix.of_apply, Fin.cons_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) 0 f i)).submatrix
      Fin.succ j.succAbove =
      (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) p f i)).submatrix
      Fin.succ j.succAbove := by
    ext i k
    simp [Fin.cons_succ]
  rw [this]
  ring

end exists_jacobian_derivation

theorem exists_jacobian_derivation : PresentationDerivationStep := by
  intro _ A B _ _ _ n P
  classical
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := A) P.val) :=
    fun b => ⟨P.σ b, P.aeval_val_σ b⟩
  have hK : ∀ y ∈ Ideal.span (Set.range P.relation), MvPolynomial.aeval P.val y = 0 := by
    intro y hy
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val] at hy
    exact hy
  have hSpan : ∀ x ∈ Ideal.span (Set.range P.relation),
      MvPolynomial.aeval P.val (exists_jacobian_derivation.jacobianDerivation P.relation x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [exists_jacobian_derivation.jacobian_derivation_eq_jacobian_det, jacobianDet2,
        Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm]
      · simp
      · ext k
        simp
    | zero => simp
    | add y z _ _ ihy ihz => rw [map_add, map_add, ihy, ihz, add_zero]
    | smul a y hy ihy =>
      rw [smul_eq_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        ihy, hK y hy]
      simp
  have hKer : ∀ x, MvPolynomial.aeval P.val x = 0 →
      MvPolynomial.aeval P.val (exists_jacobian_derivation.jacobianDerivation P.relation x) = 0 := by
    intro x hx
    refine hSpan x ?_
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hx
  exact ⟨Derivation.liftOfSurjective hsurj hKer, fun p => by
    rw [Derivation.liftOfSurjective_apply, exists_jacobian_derivation.jacobian_derivation_eq_jacobian_det]⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
