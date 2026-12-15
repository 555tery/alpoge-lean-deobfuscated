/- Reading edition
Builds the pair given by coordinates 1, X1,…,Xₖ and −(1+ΣXᵢ) in a rational function field,
proves they are nonzero, sum to zero and generate the field, with the coordinate product
as boundary.
-/

module
public import P.Vojta.R.RationalFunctionFieldDerivations

@[expose] public section

namespace ArithmeticCore.V.PairHeightApplications

open MvPolynomial StatementData

variable (k : ℕ)

noncomputable def hyperplanePolys : Fin (k + 2) → MvPolynomial (Fin k) ℚ :=
  Fin.cons (α := fun _ => MvPolynomial (Fin k) ℚ) 1
    (Fin.snoc (α := fun _ => MvPolynomial (Fin k) ℚ) X (-(1 + ∑ i, X i)))

@[simp] theorem hyperplane_polys_zero : hyperplanePolys k 0 = 1 := by
  simp [hyperplanePolys]

@[simp] theorem hyperplane_polys_succ (i : Fin k) : hyperplanePolys k i.castSucc.succ = X i := by
  simp [hyperplanePolys]

@[simp] theorem hyperplane_polys_last : hyperplanePolys k (Fin.last (k + 1)) = -(1 + ∑ i, X i) := by
  rw [← Fin.succ_last]
  simp [hyperplanePolys]

theorem sum_hyperplane_polys : ∑ i, hyperplanePolys k i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, hyperplane_polys_zero, hyperplane_polys_succ, hyperplane_polys_last]
  ring

theorem hyperplane_polys_ne_zero (i : Fin (k + 2)) : hyperplanePolys k i ≠ 0 := by
  induction i using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hyperplane_polys_last]
      intro h
      have := congrArg (eval (0 : Fin k → ℚ)) h
      simp at this
    | cast i => rw [hyperplane_polys_succ]; exact X_ne_zero i

noncomputable def hyperplaneCoords (i : Fin (k + 2)) : RationalFunctionField k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (RationalFunctionField k) (hyperplanePolys k i)

theorem hyperplane_coords_ne_zero (i : Fin (k + 2)) : hyperplaneCoords k i ≠ 0 := by
  rw [hyperplaneCoords, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact hyperplane_polys_ne_zero k i

theorem sum_hyperplane_coords : ∑ i, hyperplaneCoords k i = 0 := by
  simp only [hyperplaneCoords, ← map_sum, sum_hyperplane_polys, map_zero]

theorem poly_mem_adjoin_coords (p : MvPolynomial (Fin k) ℚ) :
    algebraMap (MvPolynomial (Fin k) ℚ) (RationalFunctionField k) p ∈
      IntermediateField.adjoin ℚ (Set.range (hyperplaneCoords k)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i.castSucc.succ, ?_⟩)
    simp [hyperplaneCoords]

theorem adjoin_coords_eq_top2 : IntermediateField.adjoin ℚ (Set.range (hyperplaneCoords k)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) z
  exact div_mem (poly_mem_adjoin_coords k p) (poly_mem_adjoin_coords k q)

noncomputable def coordProduct2 : MvPolynomial (Fin (k + 2)) ℤ := ∏ i, X i

theorem coord_product_homogeneous : (coordProduct2 k).IsHomogeneous (k + 2) := by
  have := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) (fun i => (X i : MvPolynomial (Fin (k + 2)) ℤ))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℤ i)
  simpa [coordProduct2] using this

noncomputable def unitEquationPair : Pair where
  K := RationalFunctionField k
  M := k + 1
  x := hyperplaneCoords k
  x_zero := by simp [hyperplaneCoords]
  x_ne := hyperplane_coords_ne_zero k
  auxProof := adjoin_coords_eq_top2 k
  n := k
  shiftDerivation := partialDerivBasis k
  r := 1
  g := fun _ => coordProduct2 k
  deg := fun _ => k + 2
  homogeneous := fun _ => coord_product_homogeneous k
  proper := ⟨0, by
    simp only [coordProduct2, map_prod, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hyperplane_coords_ne_zero k i⟩

end ArithmeticCore.V.PairHeightApplications
