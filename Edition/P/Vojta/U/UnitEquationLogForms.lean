/- Reading edition
Shows coordinate ratios lie in every chart and are units there, and expresses each
coordinate divided by the full product as an explicit combination of logarithmic Jacobian
forms, proving it is a log form.
-/

module
public import P.Vojta.O.OmittedCoordinateLogJacobian

@[expose] public section

namespace ArithmeticCore.V.PairHeightApplications

open MvPolynomial StatementData

variable {k : ℕ}

noncomputable def scaledCoord3 (i : Fin (k + 2)) : RationalFunctionField k :=
  hyperplaneCoords k i / ∏ j, hyperplaneCoords k j

theorem coord_ratio_mem_chart (b i : Fin (k + 2)) :
    hyperplaneCoords k i / hyperplaneCoords k b ∈ (unitEquationPair k).chart2 b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem regular_at_of_mem_chart {b : Fin (k + 2)} {q : PrimeSpectrum ((unitEquationPair k).chart2 b)}
    {y : RationalFunctionField k} (h : y ∈ (unitEquationPair k).chart2 b) : (unitEquationPair k).RegularAt2 b q y :=
  ⟨1, fun h1 => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by
    change (1 : RationalFunctionField k) * y ∈ _
    rw [one_mul]; exact h⟩

theorem prod_ratio_mul_ratio_mem (b a l : Fin (k + 2)) :
    (∏ i, hyperplaneCoords k i / hyperplaneCoords k b) * (hyperplaneCoords k a / hyperplaneCoords k l) ∈
      (unitEquationPair k).chart2 b := by
  have hl := hyperplane_coords_ne_zero k l
  have hb := hyperplane_coords_ne_zero k b
  have h : (∏ i, hyperplaneCoords k i / hyperplaneCoords k b) * (hyperplaneCoords k a / hyperplaneCoords k l) =
      (hyperplaneCoords k a / hyperplaneCoords k b) *
        ∏ i ∈ Finset.univ.erase l, hyperplaneCoords k i / hyperplaneCoords k b := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => hyperplaneCoords k i / hyperplaneCoords k b)
      (Finset.mem_univ l)]
    field_simp
  rw [h]
  exact mul_mem (coord_ratio_mem_chart b a) (Subalgebra.prod_mem _ fun i _ => coord_ratio_mem_chart b i)

theorem pow_one_mul_mem {b : Fin (k + 2)} {y z : RationalFunctionField k} (h : y * z ∈ (unitEquationPair k).chart2 b) :
    y ^ 1 * z ∈ (unitEquationPair k).chart2 b := by
  rwa [pow_one]

theorem pow_one_mul_inv_div_mem {b : Fin (k + 2)} {y z w : RationalFunctionField k}
    (h : y * (w / z) ∈ (unitEquationPair k).chart2 b) : y ^ 1 * (z / w)⁻¹ ∈ (unitEquationPair k).chart2 b := by
  rwa [pow_one, inv_div]

theorem coord_ratio_unit_off (b : Fin (k + 2)) (q : PrimeSpectrum ((unitEquationPair k).chart2 b)) (a l : Fin (k + 2)) :
    (unitEquationPair k).UnitOff2 b q (hyperplaneCoords k a / hyperplaneCoords k l) := by
  have hg : ∀ j : Fin (unitEquationPair k).r,
      @Eq (RationalFunctionField k) (aeval (fun i => (unitEquationPair k).x i / (unitEquationPair k).x b) ((unitEquationPair k).g j))
        (∏ i, hyperplaneCoords k i / hyperplaneCoords k b) := by
    intro j
    change aeval (fun i => hyperplaneCoords k i / hyperplaneCoords k b) (coordProduct2 k) = _
    simp [coordProduct2]
  refine ⟨div_ne_zero (hyperplane_coords_ne_zero k a) (hyperplane_coords_ne_zero k l), fun j => ⟨1, ?_, ?_⟩⟩
  · apply regular_at_of_mem_chart
    rw [hg]
    exact pow_one_mul_mem (prod_ratio_mul_ratio_mem b a l)
  · apply regular_at_of_mem_chart
    rw [hg]
    exact pow_one_mul_inv_div_mem (prod_ratio_mul_ratio_mem b l a)

noncomputable def basisLogForm (o : Fin (k + 2)) : RationalFunctionField k := (unitEquationPair k).logJacobian2 (coordinateRatio2 k o)

theorem basis_log_form_eq (o : Fin (k + 2)) :
    basisLogForm o = omissionSign k o * hyperplaneCoords k o / ∏ i, hyperplaneCoords k i :=
  log_jacobian_coordinate_ratio o

noncomputable def logFormCoeff (i b o : Fin (k + 2)) : RationalFunctionField k :=
  if o = b then 0 else if o = Fin.last (k + 1) then -(hyperplaneCoords k i / hyperplaneCoords k b)
    else hyperplaneCoords k i / hyperplaneCoords k b

theorem scaled_coord_eq_sum (i b : Fin (k + 2)) :
    scaledCoord3 i = ∑ o : Fin (k + 2), logFormCoeff i b o * basisLogForm o := by
  have hP : ∏ j, hyperplaneCoords k j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hyperplane_coords_ne_zero k j
  have hb := hyperplane_coords_ne_zero k b
  simp only [basis_log_form_eq, scaledCoord3, logFormCoeff]
  have hEntryEq : ∀ o : Fin (k + 2), (if o = b then (0 : RationalFunctionField k) else
      if o = Fin.last (k + 1) then -(hyperplaneCoords k i / hyperplaneCoords k b)
        else hyperplaneCoords k i / hyperplaneCoords k b) *
        (omissionSign k o * hyperplaneCoords k o / ∏ j, hyperplaneCoords k j) =
      -(hyperplaneCoords k i / hyperplaneCoords k b) * hyperplaneCoords k o / ∏ j, hyperplaneCoords k j -
        if o = b then -(hyperplaneCoords k i / hyperplaneCoords k b) * hyperplaneCoords k o /
          ∏ j, hyperplaneCoords k j else 0 := by
    intro o
    unfold omissionSign
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun o _ => hEntryEq o, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b,
    if_pos (Finset.mem_univ b), ← Finset.sum_div, ← Finset.mul_sum, sum_hyperplane_coords]
  field_simp
  ring

theorem scaled_coord_div_pow_zero (i b : Fin (k + 2)) :
    scaledCoord3 i / hyperplaneCoords k b ^ 0 =
      ∑ o : Fin (k + 2), logFormCoeff i b o * ∏ _e : Fin 1, basisLogForm o := by
  rw [pow_zero, div_one, scaled_coord_eq_sum i b]
  simp

theorem scaled_coord_is_log_form (i : Fin (k + 2)) :
    (unitEquationPair k).IsLogForm2 1 0 (scaledCoord3 i) := by
  intro b q
  refine ⟨k + 2, logFormCoeff i b, fun o _ => coordinateRatio2 k o, ?_, ?_, ?_⟩
  · intro o
    apply regular_at_of_mem_chart
    unfold logFormCoeff
    split_ifs
    · exact zero_mem _
    · exact neg_mem (coord_ratio_mem_chart b i)
    · exact coord_ratio_mem_chart b i
  · intro o _ j
    exact coord_ratio_unit_off b q _ _
  · exact scaled_coord_div_pow_zero i b

end ArithmeticCore.V.PairHeightApplications
