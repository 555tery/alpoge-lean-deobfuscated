/- Reading edition
Combines chart-pair scaling and equation-trace coefficient estimates to bound compatible
table classes, selected coefficients, and convolution values by seven growth jumps.
-/

module
public import P.Arithmetic.C.CanonicalTraceTableSizeBound
public import P.Arithmetic.T.TrivialCoefficientSizeAndDegreeBounds
public import P.Arithmetic.B.BranchScalingChartPairTables
import all P.Arithmetic.B.BranchScalingChartPairTables

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type} {ψ φ : Type}

private theorem ChartPairSelection.size_scale_transfer_le (hG : Good G) {R : Type} [Field R] {ν : RingSize2 R} {c : ChartPairSelection s ψ φ}
    (hs : s.PolynomialSizeBound b) (hc : c.PolynomialSizeBound b) {q : R} (hq : ν.size q ≤ b) (hq5 : ν.size q⁻¹ ≤ b) (f : φ)
    (j : ExtendedBasisIndex s.σ.g) : ν.size (c.scale_transfer_props q q⁻¹ f j) ≤ G^[5] b := by
  rcases j with j | (_ | _)
  · have hAuxBound : 8 * (8 * s.σ.g - 8) ≤ G^[4] b :=
      hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := 1) (by norm_num)) (eight_genus_sub_eight_le_iterate hG (i := 0) hs.model.genus2)
    have he : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.epsilon_le_one_hundredth f)).trans (by rw [mul_one]; exact hAuxBound)
    have hA : c.A * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.epsilon_le_one_hundredth f)).trans (by rw [mul_one]; exact hG.of_le2 4 hc.gradingScaleHom)
    simp only [ChartPairSelection.scale_transfer_props]
    exact ν.size_ite_le hG (ν.twice_pow_le hG (hG.of_le2 4 hq) he) (ν.twice_pow_le hG (hG.of_le2 4 hq5) hA)
  · exact ν.size_zero_le_iterate hG
  · exact ν.one_le_bound3 hG

private theorem EquationTraceTable.constraint_coeff_size_le (hG : Good G) {R : Type} [CommRing R] {ν : RingSize2 R} {κ : Type}
    {N i : ℕ} {t : EquationTraceTable κ N R} (ht : t.PolynomialSizeBound ν (G^[i] b)) {z : R} (hz : z ∈ t.constraintCoeffs) :
    ν.size z ≤ G^[i + 2] b := by
  rcases hz with hz | hz
  · obtain ⟨c, ⟨k, l⟩, rfl⟩ := Set.mem_iUnion.1 hz
    exact ν.size_coeff_le_iterate hG (ν.doubleCoverPoly.size_coeff_le_iterate hG (ht.eqn c) l) k
  · obtain ⟨γ, k, rfl⟩ := Set.mem_iUnion.1 hz
    exact hG.up (ν.size_coeff_le_iterate hG (ht.trace γ) k) (by omega)

theorem ChartFrameData.BranchScalingData.stack_and_matrix_size_bounds {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
    {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e} {c : ChartPairSelection s ψ φ} {lam : WeightedBasisIndex s.σ.g → ℝ}
    {B J : ℝ} (F : C.BranchScalingData c lam B) (hB : 0 ≤ B) (hIndexJ : B ≤ J) :
    (scaledHeightSize X.F J).size (F.U : X.F) ≤ 1 ∧ (scaledHeightSize X.F J).size (F.q : X.F) ≤ 1 := by
  have hJPrime3 : B ≤ ((1 : ℕ) : ℝ) * max 1 J := by rw [Nat.cast_one, one_mul]; exact hIndexJ.trans (le_max_right _ _)
  exact ⟨scaled_height_size_natCast_of_log_le ((F.log_U_le hB).trans hJPrime3), scaled_height_size_natCast_of_log_le (F.log_q_le2.trans hJPrime3)⟩

theorem ChartFrameData.CompatibleScaledChartData.stack_and_matrix_size_bounds (hG : Good G) (hs : s.PolynomialSizeBound b) (hd : d ≤ b) {V : ReducedBasisFamily hT s d Ω}
    (hV : V.PolynomialSizeBound b) {c : ChartPairSelection s ψ φ} (hc : c.PolynomialSizeBound b) {o : Ω} {U q : ℕ} {t : ChartPairTables s ψ φ (V.X o).F}
    (ht : (V.C o).CompatibleScaledChartData c (V.f o) U q t) (hU : (scaledHeightSize (V.X o).F (V.J o)).size (U : (V.X o).F) ≤ b)
    (hq : (scaledHeightSize (V.X o).F (V.J o)).size (q : (V.X o).F) ≤ b) :
    t.classes.PolynomialSizeBound (trivialSize _) (jump2^[7] G b) ∧
      (∀ f, ∀ z ∈ t.selectiveStack c (.inr f), (scaledHeightSize (V.X o).F (V.J o)).size z ≤ jump2^[7] G b) ∧
      ∀ f, (scaledHeightSize (V.X o).F (V.J o)).size (t.convolveMatrix c f) ≤ jump2^[7] G b := by
  set ν := scaledHeightSize (V.X o).F (V.J o) with hν
  have hH : Good (jump2^[6] G) := hG.jump_iterate_step_bounded 6
  have hq5 : ν.size (q : (V.X o).F)⁻¹ ≤ b := by rw [hν, scaled_height_size_inv]; exact hq
  have hMulLe3 : b ≤ (jump2^[6] G)^[5] b := hH.of_le2 5 le_rfl
  have hEvalEq4 : ∀ f η, (t.classes.table f η).PolynomialSizeBound ν ((jump2^[6] G)^[6] b) := fun f η =>
    (ReducedBasisFamily.PolynomialSizeBound.fourfoldDegree hG (hs.mono hMulLe3) (hd.trans hMulLe3) (hV.mono hMulLe3) o η
      (fun j => ChartPairSelection.size_scale_transfer_le hH hs hc hq hq5 f j) (ht.canonical f η)).mono
      (hG.le_succ_iterate_of_le_jump_level le_rfl le_rfl)
  have hUpper : ∀ f, ν.size (t.small c f) ≤ (jump2^[6] G)^[0] b := fun f => by
    rw [ChartPairTables.small]
    split_ifs
    · rw [ht.U_eq]; exact hU
    · rw [ht.baseInvU, hν, scaled_height_size_inv]; exact hU
  have hSizeBase : ∀ f, ν.size (t.large c f) ≤ (jump2^[6] G)^[0] b := fun f => by
    rw [ChartPairTables.large]
    split_ifs
    · rw [ht.baseInvU, hν, scaled_height_size_inv]; exact hU
    · rw [ht.U_eq]; exact hU
  have hExponent4 : ∀ f, ν.size (t.base.scale33 ^ c.ε f) ≤ (jump2^[6] G)^[2] b := fun f => by
    rw [ht.baseInvQ]
    exact ν.twice_pow_le hH (hH.of_le2 1 hq5) ((c.epsilon_le_one_hundredth f).trans (hH.one_le_bound3 (i := 0)))
  have ha : ∀ k, ν.size ((V.C o).a k) ≤ (jump2^[6] G)^[0] b := fun k => hV.hProjModel.value o k
  have hSlice : ∀ f j k, ν.size (t.part f j k) ≤ (jump2^[6] G)^[3] b := fun f j k => by
    rw [ht.multiplicity_slice_apply, rescaleByPowers]
    refine (scaled_height_size_div_le _ _).trans (hH.val_add_le ?_ ?_)
    · exact ν.val_prod_le_add hH (ν.scheme_sub_le_sum_pair hH (ha k) (ha j)) (ν.twice_pow_le hH (hUpper f) (hc.raise f j k))
    · exact hH.up (ν.twice_pow_le hH (hUpper f) (hc.lower f j k)) (by omega)
  refine ⟨⟨fun f j => trivialSize_le _, fun f η => (hEvalEq4 f η).degree3.mono (hG.le_next_jump_of_billion_iterates (by norm_num) le_rfl)⟩,
    fun f z hz => hG.le_next_jump_of_billion_iterates (n := 8) (by norm_num) ?_, fun f => hG.le_next_jump_of_billion_iterates (n := 8) (by norm_num) ?_⟩
  · rcases hz with rfl | ((((rfl | hz) | ⟨r, hr, rfl⟩) | ⟨⟨j, k⟩, rfl⟩) | ⟨⟨j, k⟩, rfl⟩)
    · exact hH.up (hUpper f) (by omega)
    · exact hH.up (hExponent4 f) (by omega)
    · obtain ⟨η, hz⟩ := Set.mem_iUnion.1 hz
      obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
      exact EquationTraceTable.constraint_coeff_size_le hH (hEvalEq4 f η) hz
    · have hinv := eq_inv_of_mul_eq_one_right (ht.isProjective.valid_of_compatible_branch_data.branch.inverse _ _ (c.ne_of_mem f r hr))
      have hWitness : ∀ k, ν.size (t.base.value2 k) ≤ (jump2^[6] G)^[0] b := fun k => by
        rw [ht.isProjective.value]; exact ha k
      rw [ChartBranchData.ratio_const_of_sq_eq, hinv]
      refine hH.up (ν.val_prod_le_add hH (ν.scheme_sub_le_sum_pair hH (hWitness _) (hWitness _)) ?_) (by omega)
      rw [hν, scaled_height_size_inv]
      exact ν.scheme_sub_le_sum_pair hH (hWitness _) (hWitness _)
    · exact hH.up (hSlice f j k) (by omega)
    · show ν.size (t.complement2 f j k) ≤ _
      rw [ht.ratioEq]
      exact hH.up ((scaled_height_size_div_le _ _).trans (hH.val_add_le (hH.up (hUpper f) (by omega)) (hSlice f j k)))
        (by omega)
  · rcases f with p | f
    · show ν.size t.base.invU ≤ _
      rw [ht.baseInvU, hν, scaled_height_size_inv]
      exact hH.of_le2 8 hU
    · exact hH.up (ν.val_prod_le_add hH (hH.up (hSizeBase f) (by omega)) (hExponent4 f)) (by omega)

end ArithmeticCore.FrobeniusProjectiveFiltration
