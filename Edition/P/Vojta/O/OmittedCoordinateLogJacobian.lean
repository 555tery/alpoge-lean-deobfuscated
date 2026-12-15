/- Reading edition
Computes the logarithmic Jacobian of coordinate ratios as the signed omitted coordinate
divided by the product of all coordinates using a rank-one determinant identity.
-/

module
public import P.Vojta.H.HyperplaneUnitEquationPair

@[expose] public section

namespace ArithmeticCore.V.PairHeightApplications

open MvPolynomial StatementData

variable (k : ℕ)

theorem log_deriv_div {K : Type} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : D (a / b) / (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  have key : D (a / b) = (D a - a / b * D b) / b := by
    rw [eq_div_iff hb]
    linear_combination -h
  rw [key]
  field_simp

theorem det_diagonal_add_outer_product {K : Type} [Field K] (d w v : Fin k → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j).det =
      (∏ i, d i) * (1 + ∑ i, v i * (w i / d i)) := by
  have h : (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j) =
      Matrix.diagonal d * (1 + Matrix.replicateCol (Fin 1) (fun i => w i / d i) * Matrix.replicateRow (Fin 1) v) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs with hij
    · subst hij; field_simp [hd i]
    · field_simp [hd i]; ring
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  have h1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (fun i => w i / d i) v
  rw [dotProduct] at h1
  convert h1 using 3
  ext i j
  simp [Matrix.mul_apply]

section ProofAssembly

variable {k}

theorem deriv_first_coordinate (j : Fin k) : partialDerivBasis k j (hyperplaneCoords k 0) = 0 := by
  simp [hyperplaneCoords]

theorem deriv_middle_coordinate (i j : Fin k) :
    partialDerivBasis k j (hyperplaneCoords k i.castSucc.succ) = if i = j then 1 else 0 := by
  rw [hyperplaneCoords, hyperplane_polys_succ, partial_deriv_basis_X]

theorem deriv_last_coordinate (j : Fin k) : partialDerivBasis k j (hyperplaneCoords k (Fin.last (k + 1))) = -1 := by
  simp [hyperplaneCoords, partial_deriv_basis_X]

end ProofAssembly

def ratioIndices : Fin (k + 2) → Fin k → Fin (k + 2) × Fin (k + 2) :=
  Fin.cases (fun j => (j.castSucc.succ, Fin.last (k + 1)))
    (Fin.lastCases (motive := fun _ => Fin k → Fin (k + 2) × Fin (k + 2)) (fun j => (j.castSucc.succ, 0))
      (fun m j => if j = m then (Fin.last (k + 1), 0) else (j.castSucc.succ, 0)))

noncomputable def coordinateRatio2 (o : Fin (k + 2)) (j : Fin k) : RationalFunctionField k :=
  hyperplaneCoords k (ratioIndices k o j).1 / hyperplaneCoords k (ratioIndices k o j).2

def omissionSign (o : Fin (k + 2)) : ℚ := if o = Fin.last (k + 1) then 1 else -1

section Approximation3

variable {k}

theorem log_deriv_middle_coordinate (i j : Fin k) :
    partialDerivBasis k j (hyperplaneCoords k i.castSucc.succ) / hyperplaneCoords k i.castSucc.succ =
      if i = j then (hyperplaneCoords k i.castSucc.succ)⁻¹ else 0 := by
  rw [deriv_middle_coordinate]; split_ifs <;> simp

theorem log_deriv_last_coordinate (j : Fin k) :
    partialDerivBasis k j (hyperplaneCoords k (Fin.last (k + 1))) / hyperplaneCoords k (Fin.last (k + 1)) =
      -(hyperplaneCoords k (Fin.last (k + 1)))⁻¹ := by
  rw [deriv_last_coordinate, neg_div, one_div]

theorem first_coordinate_eq_one : hyperplaneCoords k 0 = 1 := by simp [hyperplaneCoords]

theorem prod_coordinates_eq_middle_mul_last : ∏ i, hyperplaneCoords k i =
    (∏ i : Fin k, hyperplaneCoords k i.castSucc.succ) * hyperplaneCoords k (Fin.last (k + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, first_coordinate_eq_one, one_mul, Fin.succ_last]

theorem sum_middle_coordinates : ∑ i : Fin k, hyperplaneCoords k i.castSucc.succ =
    -1 - hyperplaneCoords k (Fin.last (k + 1)) := by
  have h := sum_hyperplane_coords k
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, first_coordinate_eq_one, Fin.succ_last] at h
  linear_combination h

theorem prod_middle_coordinates_ne_zero : ∏ i : Fin k, hyperplaneCoords k i.castSucc.succ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => hyperplane_coords_ne_zero k _

theorem log_deriv_coordinate_ratio (o : Fin (k + 2)) (i j : Fin k) :
    partialDerivBasis k j (coordinateRatio2 k o i) / coordinateRatio2 k o i =
      partialDerivBasis k j (hyperplaneCoords k (ratioIndices k o i).1) / hyperplaneCoords k (ratioIndices k o i).1 -
        partialDerivBasis k j (hyperplaneCoords k (ratioIndices k o i).2) / hyperplaneCoords k (ratioIndices k o i).2 :=
  log_deriv_div _ (hyperplane_coords_ne_zero k _) (hyperplane_coords_ne_zero k _)

theorem ratio_det_mul_prod_coordinates (o : Fin (k + 2)) :
    (Matrix.of fun i j => partialDerivBasis k j (coordinateRatio2 k o i) / coordinateRatio2 k o i).det * ∏ i, hyperplaneCoords k i =
      omissionSign k o * hyperplaneCoords k o := by
  have hs0 := hyperplane_coords_ne_zero k (Fin.last (k + 1))
  have hPos12 : ∀ i : Fin k, (hyperplaneCoords k i.castSucc.succ)⁻¹ ≠ 0 :=
    fun i => inv_ne_zero (hyperplane_coords_ne_zero k _)
  have hP := prod_middle_coordinates_ne_zero (k := k)
  rw [prod_coordinates_eq_middle_mul_last]
  induction o using Fin.cases with
  | zero =>
    have hM : (Matrix.of fun i j => partialDerivBasis k j (coordinateRatio2 k 0 i) / coordinateRatio2 k 0 i) =
        Matrix.of fun i j => (if i = j then (hyperplaneCoords k i.castSucc.succ)⁻¹ else 0) +
          (hyperplaneCoords k (Fin.last (k + 1)))⁻¹ * 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, log_deriv_coordinate_ratio]
      simp only [ratioIndices, Fin.cases_zero]
      rw [log_deriv_middle_coordinate, log_deriv_last_coordinate]
      ring
    have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h => by simpa using congrArg Fin.val h
    rw [hM, det_diagonal_add_outer_product k _ _ _ hPos12, Finset.prod_inv_distrib, omissionSign, if_neg h0, first_coordinate_eq_one]
    have hS : ∑ i : Fin k, 1 * ((hyperplaneCoords k (Fin.last (k + 1)))⁻¹ / (hyperplaneCoords k i.castSucc.succ)⁻¹) =
        (∑ i : Fin k, hyperplaneCoords k i.castSucc.succ) / hyperplaneCoords k (Fin.last (k + 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hS, sum_middle_coordinates]
    field_simp
    ring
  | succ o =>
    induction o using Fin.lastCases with
    | last =>
      have hM : (Matrix.of fun i j => partialDerivBasis k j (coordinateRatio2 k (Fin.last k).succ i) /
            coordinateRatio2 k (Fin.last k).succ i) =
          Matrix.of fun i j => (if i = j then (hyperplaneCoords k i.castSucc.succ)⁻¹ else 0) + 0 * 0 := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, log_deriv_coordinate_ratio]
        simp only [ratioIndices, Fin.cases_succ, Fin.lastCases_last]
        rw [log_deriv_middle_coordinate, deriv_first_coordinate]
        ring
      rw [hM, det_diagonal_add_outer_product k _ _ _ hPos12, Finset.prod_inv_distrib, omissionSign, if_pos (Fin.succ_last k)]
      rw [Fin.succ_last]
      simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one, Rat.cast_one, one_mul]
      field_simp
    | cast m =>
      have hM : (Matrix.of fun i j => partialDerivBasis k j (coordinateRatio2 k m.castSucc.succ i) /
            coordinateRatio2 k m.castSucc.succ i) =
          Matrix.of fun i j => (if i = j then (hyperplaneCoords k i.castSucc.succ)⁻¹ else 0) +
            (if i = m then 1 else 0) * (-(hyperplaneCoords k (Fin.last (k + 1)))⁻¹ -
              if j = m then (hyperplaneCoords k m.castSucc.succ)⁻¹ else 0) := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, log_deriv_coordinate_ratio]
        simp only [ratioIndices, Fin.cases_succ, Fin.lastCases_castSucc]
        by_cases hIM2 : i = m
        · subst hIM2
          simp only [if_true]
          rw [log_deriv_last_coordinate, deriv_first_coordinate]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp only [if_neg hIM2]
          rw [log_deriv_middle_coordinate, deriv_first_coordinate]
          ring
      have hNonzero : m.castSucc.succ ≠ Fin.last (k + 1) := by
        rw [← Fin.succ_last]; exact fun h => (Fin.castSucc_lt_last m).ne (Fin.succ_injective _ h)
      rw [hM, det_diagonal_add_outer_product k _ _ _ hPos12, Finset.prod_inv_distrib, omissionSign, if_neg hNonzero]
      have hS : ∑ i : Fin k, (-(hyperplaneCoords k (Fin.last (k + 1)))⁻¹ -
            if i = m then (hyperplaneCoords k m.castSucc.succ)⁻¹ else 0) *
            ((if i = m then 1 else 0) / (hyperplaneCoords k i.castSucc.succ)⁻¹) =
          (-(hyperplaneCoords k (Fin.last (k + 1)))⁻¹ - (hyperplaneCoords k m.castSucc.succ)⁻¹) *
            hyperplaneCoords k m.castSucc.succ := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      rw [hS]
      have hm0 := hyperplane_coords_ne_zero k m.castSucc.succ
      field_simp
      ring

theorem log_jacobian_coordinate_ratio (o : Fin (k + 2)) :
    @Eq (RationalFunctionField k) ((unitEquationPair k).logJacobian2 (coordinateRatio2 k o))
      (omissionSign k o * hyperplaneCoords k o / ∏ i, hyperplaneCoords k i) :=
  eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun i _ => hyperplane_coords_ne_zero k i)
    (ratio_det_mul_prod_coordinates o)

end Approximation3

end ArithmeticCore.V.PairHeightApplications
