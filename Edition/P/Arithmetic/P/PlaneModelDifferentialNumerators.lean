/- Reading edition
Represents a function with poles bounded by m times the pole divisor of x after
multiplication by the plane equation derivative, with explicit degree bounds.
-/

module
public import P.Arithmetic.P.PlaneModelsWithWeightedDegree

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]
variable {x y : L} {G : k[X][Y]}

theorem IsPlaneModel.exists_reduced_derivative_numerator (h : IsPlaneModel x y G) (hd : TotalDegreeLE G.natDegree G)
    (hx : IsSeparatingElement k x) {m : ℕ} {w : L} (hw : w ∈ combinedStageValue ((m : ℤ) • (principalDivisorOfFunction k x)⁻)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ TotalDegreeLE (m + G.natDegree - 1) q ∧
      w * aevalAeval x y (derivative G) = aevalAeval x y q := by
  have := h.finite_dimensional
  have := hx.2
  have hnNonneg := h.nat_degree_pos
  have hx0 : x ≠ 0 := by rintro rfl; exact h.transcendental isAlgebraic_zero
  have hy := mem_weighted_space_of_monic_relation hx0 h.monic hd h.aeval_eq_zero
  obtain ⟨pb, hgen, hdim⟩ := h.exists_power_basis
  have hMin2 := h.minpoly_eq_map_aeval
  have hcoeff : ∀ j : ℕ, aeval x (G.coeff j) ∈ combinedStageValue (((G.natDegree : ℤ) - j) • (principalDivisorOfFunction k x)⁻) := by
    intro j
    rcases le_or_gt j G.natDegree with hj | hj
    · have := aevalAeval_mem_weighted_space hx0 hy (total_degree_le_C (hd.nat_degree_coeff_le_sub j))
      rw [aevalAeval_C] at this
      convert this using 3
      omega
    · rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]
      exact zero_mem _
  have hnm : (minpoly k⟮x⟯ y).natDegree = G.natDegree := by
    rw [← hgen, pb.natDegree_minpoly, hdim]
  have hlt : (minpolyDiv k⟮x⟯ y).natDegree < G.natDegree := by
    have := natDegree_minpolyDiv_lt (Algebra.IsIntegral.isIntegral (R := k⟮x⟯) y)
    rwa [hnm] at this
  have hc : ∀ d i, G.natDegree ≤ i + d →
      (minpolyDiv k⟮x⟯ y).coeff i ∈ combinedStageValue (((G.natDegree : ℤ) - 1 - i) • (principalDivisorOfFunction k x)⁻) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ d ih =>
      intro i hi
      rw [coeff_minpolyDiv, hMin2, coeff_map]
      refine add_mem ?_ ?_
      · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
          AdjoinSimple.algebraMap_gen]
        convert hcoeff (i + 1) using 3
        push_cast
        ring
      · convert mul_mem_combinedStageValue (ih (i + 1) (by omega)) hy using 2
        rw [show ((G.natDegree : ℤ) - 1 - i) = ((G.natDegree : ℤ) - 1 - ↑(i + 1)) + 1 by
          push_cast; ring, add_smul, one_smul]
  have hmem : ∀ i : Fin pb.dim, w * (minpolyDiv k⟮x⟯ y).coeff i ∈
      combinedStageValue (((m + G.natDegree - 1 - i : ℕ) : ℤ) • (principalDivisorOfFunction k x)⁻) := by
    intro i
    convert mul_mem_combinedStageValue hw (hc _ i (le_add_self)) using 2
    rw [← add_smul]
    congr 1
    have := i.2
    omega
  choose Q hQ hTraceQ using fun i => exists_trace_eq_aeval_of_bounded_poles hx _ _ (hmem i)
  refine ⟨∑ i : Fin pb.dim, C (Q i) * Y ^ (i : ℕ), ?_, ?_, ?_⟩
  · rw [← hdim]
    exact degree_sum_fin_lt Q
  · refine TotalDegreeLE.sum2 _ fun i _ => ((total_degree_le_C (hQ i)).mul (total_degree_le_Y.pow (i : ℕ))).mono ?_
    have := i.2
    omega
  · have hg0 : aevalAeval x y (derivative G) ≠ 0 := h.derivative_ne_zero_iff_separating.2 hx
    have hg : aeval y (derivative (minpoly k⟮x⟯ y)) = aevalAeval x y (derivative G) := by
      rw [hMin2, derivative_map, aeval_map_adjoin_gen_eq_aevalAeval]
    rw [← pb.basis.sum_repr (w * aevalAeval x y (derivative G))]
    simp only [map_sum, map_mul, aevalAeval_C, map_pow, aevalAeval_Y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
    congr 1
    rw [← pb.basis.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
      Basis.traceDual_powerBasis_eq, hgen, hg, mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hg0, hTraceQ,
      ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

end ArithmeticCore.FrobeniusProjectiveFiltration
