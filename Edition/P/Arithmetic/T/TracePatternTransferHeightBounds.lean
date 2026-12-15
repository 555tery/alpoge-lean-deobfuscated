/- Reading edition
Combines matrix inversion and trace-pattern scaling estimates to bound class sizes,
selected coefficients, and convolution values by seven iterations of the growth jump.
-/

module
public import P.Arithmetic.C.CanonicalTraceTableSizeBound
public import P.Arithmetic.T.TrivialCoefficientSizeAndDegreeBounds
public import P.Arithmetic.L.LocalTraceMatrixScalingData

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type} {V : ReducedBasisFamily hT s d Ω}
  {pivot : Fin (weightSpaceDimension s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (TraceMatrixPattern s)} {o : Ω}
  {h : LocalTraceScalingData V pivot A c δ o} {D : LineClassChart s Λ (V.X o).F}

private theorem eq_inv_det_smul_adjugate {α K : Type*} [Fintype α] [DecidableEq α] [Field K] {N B : Matrix α α K}
    (hN : N * B = 1) : N = B.det⁻¹ • B.adjugate := by
  rw [← Matrix.inv_eq_left_inv hN, Matrix.inv_def, Ring.inverse_eq_inv']

private theorem TraceMatrixPattern.scale_transfer_size_le {R : Type} [CommRing R] (ν : RingSize2 R) (hG : Good G) (t : TraceMatrixPattern s)
    {tendsto_inv_one : WeightedBasisIndex s.σ.g → R} {scale33 : R} (ht : ∀ i, ν.size (tendsto_inv_one i) ≤ b) (hq : ν.size scale33 ≤ b) (hA : A ≤ b)
    (c : ExtendedBasisIndex s.σ.g) : ν.size (t.scale_transfer_props A tendsto_inv_one scale33 c) ≤ G^[1] b := by
  rcases c with i | _ | _
  · exact ν.size_ite_le hG (ν.size_ite_le hG (hG.up (i := 0) (ht i) (Nat.zero_le 1)) (ν.twice_pow_le hG (i := 0) hq hA)) (ν.one_le_bound3 hG)
  · exact ν.size_ite_le hG (ν.one_le_bound3 hG) (ν.size_zero_le_iterate hG)
  · exact ν.one_le_bound3 hG

theorem LocalTraceScalingData.IsCompatibleLineClassChart.classes_stack_and_matrix_size_bounds (hG : Good G) (hs : s.PolynomialSizeBound b) (hd : d ≤ b) (hV : V.PolynomialSizeBound b) (hA : A ≤ b)
    (hc : c ≤ b) (hD : h.IsCompatibleLineClassChart D) (hΛ : h.to_classWord = Λ) :
    D.classes.PolynomialSizeBound (trivialSize _) (jump2^[7] G b) ∧
      (∀ f, ∀ z ∈ D.selectiveStack (TraceMatrixPattern.toSelection Λ A pivot) f,
        (scaledHeightSize (V.X o).F (V.J o)).size z ≤ jump2^[7] G b) ∧
      ∀ f, (scaledHeightSize (V.X o).F (V.J o)).size (D.convolveMatrix (TraceMatrixPattern.toSelection Λ A pivot) f) ≤ jump2^[7] G b := by
  classical
  set ν := scaledHeightSize (V.X o).F (V.J o)
  have hinv : ∀ x : (V.X o).F, ν.size x⁻¹ = ν.size x := fun x => scaled_height_size_inv x
  have hCoeffBound3 : c * V.J o ≤ b * max 1 (V.J o) := by
    have hIndexJ : 1 ≤ V.J o := (V.X o).one_le_size.trans (V.size_le o)
    rw [max_eq_right hIndexJ]
    exact mul_le_mul_of_nonneg_right hc (by linarith)
  have hq : ν.size (h.q : (V.X o).F) ≤ b := scaled_height_size_natCast_of_log_le (h.eventually_log_q_le_log_J_mul.trans hCoeffBound3)
  have hU : ν.size (h.U : (V.X o).F) ≤ b := scaled_height_size_natCast_of_log_le (h.log_U_le.trans hCoeffBound3)
  have hInvLe3 : ν.size (h.q : (V.X o).F)⁻¹ ≤ b := (hinv _).trans_le hq
  have hFourK : ∀ l c, ν.size (h.scale_transfer_props l c) ≤ G^[1] b := fun l =>
    l.scale_transfer_size_le ν hG (fun i => (hinv _).trans_le (scaled_height_size_le_iff.mpr ((h.indexCondition i).trans hCoeffBound3))) hInvLe3 hA
  have hε : ∀ f, (TraceMatrixPattern.toSelection Λ A pivot).ε f ≤ G^[1] b := fun f =>
    ((TraceMatrixPattern.toSelection Λ A pivot).epsilon_le_one_hundredth f).trans hG.one_le_bound3
  have hH : Good (jump2^[6] G) := hG.jump_iterate_step_bounded 6
  have up : ∀ {x n l : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → 1 ≤ l → x ≤ jump2^[l] G b := fun hn hx hl =>
    hG.le_jump_iterate_of_le_count (k := 1) (by rw [Function.iterate_one]; exact hG.le_jump_of_billion_iterates hn hx) hl
  have hGOne : G^[1] b ≤ (jump2^[6] G)^[1] b := by
    rw [Function.iterate_one (f := jump2^[6] G)]
    exact up (n := 1) (by norm_num) le_rfl (by norm_num)
  have low : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ jump2^[7] G b := fun hn hx => up hn hx (by norm_num)
  have top : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ (jump2^[6] G)^[n] b → x ≤ jump2^[7] G b := fun hn hx =>
    hG.le_next_jump_of_billion_iterates hn hx
  have hEvalEq4 : ∀ f η, (D.classes.table f η).PolynomialSizeBound ν ((jump2^[6] G)^[2] b) := fun f η => by
    have hb : b ≤ (jump2^[6] G)^[1] b := hH.le_growth_iterate 1 b
    have := ReducedBasisFamily.PolynomialSizeBound.fourfoldDegree hG (hs.mono hb) (hd.trans hb) (hV.mono hb) o η
      (fun c => (hFourK f.1 c).trans hGOne) (hD.table f η)
    exact ⟨fun c => hG.le_succ_iterate_of_le_jump_level le_rfl (this.eqn c), fun γ => hG.le_succ_iterate_of_le_jump_level le_rfl (this.trace γ)⟩
  refine ⟨⟨fun _ _ => trivialSize_le _, fun f η => (hEvalEq4 f η).degree3.mono (top (n := 2) (by norm_num) le_rfl)⟩,
    fun f z hz => ?_, fun f => ?_⟩
  · simp only [LineClassChart.selectiveStack, ScaledChartTables.selectiveStack, EquationTraceTable.constraintCoeffs, bivariateCoeffSet, coeffRange, Set.mem_union,
      Set.mem_insert_iff, Set.mem_iUnion, Set.mem_range] at hz
    rcases hz with ((rfl | ⟨η, -, (⟨c', ij, rfl⟩ | ⟨γ, k, rfl⟩)⟩) | ⟨a, rfl⟩) | ⟨j, rfl⟩
    · rw [hD.scale33]
      exact low (n := 2) (by norm_num) (ν.twice_pow_le hG (hG.up (i := 0) hInvLe3 (Nat.zero_le 1)) (hε f))
    · exact top (n := 4) (by norm_num) (ν.size_coeff_le_iterate hH (ν.doubleCoverPoly.size_coeff_le_iterate hH ((hEvalEq4 f η).eqn c') _) _)
    · exact top (n := 3) (by norm_num) (ν.size_coeff_le_iterate hH ((hEvalEq4 f η).trace γ) _)
    · rw [hD.θ]
      have ht : ν.size (h.t ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩) ≤ b :=
        scaled_height_size_le_iff.mpr ((h.indexCondition _).trans hCoeffBound3)
      exact low (n := 4) (by norm_num) (ν.size_ite_le hG (ν.val_prod_le_add hG (hG.up (i := 0) ht (by norm_num))
        (ν.twice_pow_le hG (hG.up (i := 0) hInvLe3 (by norm_num)) (hG.le_iterate_add_two_of_le_thousand2 (i := 0) (by norm_num)))) (ν.one_le_bound3 hG))
    · obtain ⟨N, hN⟩ : ∃ N, N * (V.C o).traceCoefficientMatrix (V.f o) f.1 (h.scale_transfer_props f.1) = 1 := by
        rcases (hΛ.symm ▸ f.2 : f.1 ∈ h.to_classWord) with ⟨l, hl⟩ | ⟨v, hWitness⟩
        · obtain ⟨N, hN, -⟩ := (h.localCondition l).inverse
          exact ⟨N, by rw [← hl]; exact hN⟩
        · obtain ⟨N, hN, -⟩ := (h.finalEstimate v).inverse
          exact ⟨N, by rw [← hWitness]; exact hN⟩
      rw [hD.M f N hN j, eq_inv_det_smul_adjugate hN, Matrix.smul_apply, smul_eq_mul]
      have hB : ∀ l a, ν.size ((V.C o).traceCoefficientMatrix (V.f o) f.1 (h.scale_transfer_props f.1) l a) ≤ (jump2^[6] G)^[7] b := by
        intro l a
        rw [ChartFrameData.traceCoefficientMatrix, Matrix.of_apply, ← (hD.table f (f.1.line l)).trace]
        exact hH.up (ν.size_coeff_le_iterate hH ((hEvalEq4 f _).trace _) _) (by norm_num)
      have hcard : Nat.card (Fin (weightSpaceDimension s.σ.g 4)) ≤ (jump2^[6] G)^[7] b :=
        hH.natCard_fin_le_iterate (weightSpaceDimension_le_iterate hH (hH.of_le2 3 hs.model.genus2) (hH.le_iterate_add_two_of_le_thousand2 (i := 1) (by norm_num)))
      have hIndexBound17 := ν.val_prod_le_add hH (by rw [hinv]; exact ν.size_det_le_iterate hH hcard hB) (ν.size_adjugate_entry_le_iterate hH hcard hB pivot j)
      have he : f.1.infiniteIndicator ≤ 1 := (TraceMatrixPattern.toSelection Λ A pivot).epsilon_le_one_hundredth f
      have hPlace := ν.val_prod_le_add hH (hH.of_le2 12 hU)
        (ν.twice_pow_le hH (hH.of_le2 11 hq) (hH.le_iterate_add_two_of_le_thousand2 (x := 8 * f.1.infiniteIndicator) (i := 9) (by omega)))
      exact top (n := 15) (by norm_num) (ν.val_prod_le_add hH (ν.val_prod_le_add hH hPlace (hH.up ((hFourK _ _).trans hGOne) (by norm_num)))
        (hH.up hIndexBound17 (by norm_num)))
  · rw [LineClassChart.convolveMatrix, hD.invU, hD.scale33]
    exact low (n := 3) (by norm_num) (ν.val_prod_le_add hG (hG.up (i := 0) ((hinv _).trans_le hU) (by norm_num))
      (ν.twice_pow_le hG (hG.up (i := 0) hInvLe3 (Nat.zero_le 1)) (hε f)))

end ArithmeticCore.FrobeniusProjectiveFiltration
