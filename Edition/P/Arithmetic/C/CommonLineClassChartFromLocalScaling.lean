/- Reading edition
Assembles local trace scaling data with a common class word into a single line class chart
whose evaluations are valid, compatible and size controlled.
-/

module
public import P.Arithmetic.B.BoundedChartBranchDataConstruction
public import P.Arithmetic.L.LocalTraceScalingToLineClassCharts
import all P.Arithmetic.L.LocalTraceScalingToLineClassCharts

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type} {V : ReducedBasisFamily hT s d Ω}
  {pivot : Fin (weightSpaceDimension s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (TraceMatrixPattern s)}

theorem LocalTraceScalingData.exists_common_line_class_chart (hG : Good G) (hs : s.Admissible5) (hb : s.PolynomialSizeBound b)
    (h : ∀ o, LocalTraceScalingData V pivot A c δ o) (hΛ : ∀ o, (h o).to_classWord = Λ) :
    ∃ D : LineClassChart s Λ V.coefficientRing, ∀ o, (D.filtrationRingMap (V.value2 o)).Valid2 (TraceMatrixPattern.toSelection Λ A pivot) ∧
      (h o).IsCompatibleLineClassChart (D.filtrationRingMap (V.value2 o)) ∧
      (D.filtrationRingMap (V.value2 o)).base.PolynomialSizeBound (trivialSize _) (jump2^[2] G b) := by
  classical
  obtain ⟨U, hQuotient⟩ := V.exists_lift_of_height_bound (c := c) (fun o => ((h o).U : (V.X o).F)) fun o =>
    (ht_nat_cast_le_log4 _).trans (h o).log_U_le
  obtain ⟨q, hqv⟩ := V.exists_lift_of_height_bound (c := c) (fun o => ((h o).q : (V.X o).F)) fun o =>
    (ht_nat_cast_le_log4 _).trans (h o).eventually_log_q_le_log_J_mul
  obtain ⟨invU, hUinv⟩ := V.exists_pointwise_inverse U
  obtain ⟨scale33, hInvLe3⟩ := V.exists_pointwise_inverse q
  choose t htv using fun i => V.exists_lift_of_height_bound (c := c) (fun o => (h o).t i) fun o => (h o).indexCondition i
  choose tendsto_inv_one hInvPow2 using fun i => V.exists_pointwise_inverse (t i)
  simp only [hQuotient, hqv, htv] at hUinv hInvLe3 hInvPow2
  have hUNondegenerate : U * invU = 1 := Subtype.ext <| funext fun o => by
    change V.value2 o (U * invU) = V.value2 o 1
    rw [map_mul, map_one, hQuotient, hUinv, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).uCondition.ne')]
  have hqScale : q * scale33 = 1 := Subtype.ext <| funext fun o => by
    change V.value2 o (q * scale33) = V.value2 o 1
    rw [map_mul, map_one, hqv, hInvLe3, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).q_pos.ne')]
  obtain ⟨rowSchedule, hBasicOpenLe, hbBound3, hbq, hbSpec9, hBounded3, hdeg⟩ := V.exists_bounded_chart_branch_data hG hs hb hUNondegenerate hqScale
  let sc : Λ → ExtendedBasisIndex s.σ.g → V.coefficientRing := fun f => f.1.scale_transfer_props A tendsto_inv_one scale33
  have hFourK : ∀ o (f : Λ) i, V.value2 o (sc f i) = (h o).scale_transfer_props f.1 i := fun o f i => by
    simp only [sc, TraceMatrixPattern.map_trace_scale, hInvPow2, hInvLe3]
  obtain ⟨cl, hClosed4, hSmooth, hcan⟩ := V.exists_canonical_scaled_chart_tables hBounded3 sc
  let B : Λ → Matrix (Fin (weightSpaceDimension s.σ.g 4)) (Fin (weightSpaceDimension s.σ.g 4)) V.coefficientRing := fun f =>
    Matrix.of fun l a => ((cl.table f (f.1.line l)).τ (f.1.hIntIndicator l a)).coeff (f.1.index l)
  have hB : ∀ o (f : Λ), (B f).map (V.value2 o) = (V.C o).traceCoefficientMatrix (V.f o) f.1 ((h o).scale_transfer_props f.1) := by
    intro o f
    ext l a
    have := (hcan o f (f.1.line l)).trace (f.1.hIntIndicator l a)
    simp only [ScaledChartTables.filtrationRingMap, EquationTraceTable.filtrationRingMap, hFourK] at this
    simp only [B, Matrix.map_apply, Matrix.of_apply, ChartFrameData.traceCoefficientMatrix, ← this, Polynomial.coeff_map]
  have hinv : ∀ o (f : Λ), ∃ N : Matrix (Fin (weightSpaceDimension s.σ.g 4)) (Fin (weightSpaceDimension s.σ.g 4)) (V.X o).F, N * (V.C o).traceCoefficientMatrix (V.f o) f.1 ((h o).scale_transfer_props f.1) = 1 := by
    intro o f
    have hf : f.1 ∈ (h o).to_classWord := (hΛ o).symm ▸ f.2
    rcases hf with ⟨l, hl⟩ | ⟨v, hWitness⟩
    · obtain ⟨N, hN, -⟩ := ((h o).localCondition l).inverse
      exact ⟨N, by rw [← hl]; exact hN⟩
    · obtain ⟨N, hN, -⟩ := ((h o).finalEstimate v).inverse
      exact ⟨N, by rw [← hWitness]; exact hN⟩
  have hleft : ∀ f : Λ, ∃ N : Matrix _ _ V.coefficientRing, N * B f = 1 := fun f =>
    heightControlledRing.exists_left_inverse_of_fibrewise_col_li (B f) fun o => by
      rw [Matrix.linearIndependent_cols_iff_isUnit]
      change IsUnit ((B f).map (V.value2 o))
      rw [hB o f]
      obtain ⟨N, hN⟩ := hinv o f
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hN)
  choose N' hN' using hleft
  let θ : Λ → Fin (weightSpaceDimension s.σ.g 4) → V.coefficientRing := fun f a =>
    if f.1.infinite then t ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ * scale33 ^ 8 else 1
  let M : Λ → Fin (weightSpaceDimension s.σ.g 4) → V.coefficientRing := fun f j =>
    U * q ^ (8 * f.1.infiniteIndicator) * sc f (s.pivotBasisIndex pivot) * N' f pivot j
  have hDual : ∀ (f : Λ) a, ∑ l, M f l * B f l a =
      if a = pivot then U * q ^ (8 * f.1.infiniteIndicator) * sc f (s.pivotBasisIndex a) else 0 := by
    intro f a
    have := congr_fun (congr_fun (hN' f) pivot) a
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [M, mul_assoc, ← Finset.mul_sum, this]
    by_cases ha : a = pivot
    · subst ha
      simp
    · simp [ha, Ne.symm ha]
  have hValueOne : ∀ o (f : Λ), V.value2 o (cl.scale f (.inr true)) = 1 := fun o f => by
    rw [hClosed4, hFourK]
    simp [TraceMatrixPattern.scale_transfer_props]
  refine ⟨⟨rowSchedule, cl, θ, M⟩, fun o => ⟨⟨(hBounded3 o).valid_of_compatible_branch_data, hSmooth o _, fun f => hValueOne o f, fun f a => ?_,
    fun f i hi hi' => ?_, fun f a => ?_⟩, ⟨?_, ?_, fun f η => ?_, fun f a => ?_, fun f N hN j => ?_⟩, hdeg o⟩⟩
  · change V.value2 o (θ f a) * V.value2 o (cl.scale f (s.pivotBasisIndex a)) = V.value2 o rowSchedule.scale33 ^ (8 * f.1.infiniteIndicator)
    rw [hClosed4, hFourK, hbSpec9, hInvLe3]
    simp only [θ, TraceMatrixPattern.scale_transfer_props, TraceMatrixPattern.infiniteIndicator, PluricanonicalIndex.four2]
    split_ifs with hinf
    · rw [map_mul, map_pow, htv, hInvLe3, mul_one, mul_assoc, mul_left_comm,
        mul_inv_cancel₀ ((h o).single_one_ne_zero2 _), mul_one]
    · simp
  · change V.value2 o (cl.scale f (.inl i)) = V.value2 o rowSchedule.scale33 ^ (A * f.1.infiniteIndicator)
    rw [hClosed4, hFourK, hbSpec9, hInvLe3]
    simp only [TraceMatrixPattern.scale_transfer_props, TraceMatrixPattern.infiniteIndicator]
    split_ifs with hinf h4
    · omega
    · simp
    · simp
  · have := congrArg (V.value2 o) (hDual f a)
    simp only [map_sum, map_mul, map_pow, apply_ite (V.value2 o), map_zero] at this
    change ∑ l, V.value2 o (M f l) * (((cl.table f (f.1.line l)).τ (f.1.hIntIndicator l a)).map (V.value2 o)).coeff
        (f.1.index l) = if a = pivot then V.value2 o rowSchedule.U * V.value2 o rowSchedule.q ^ (8 * f.1.infiniteIndicator) *
          V.value2 o (cl.scale f (s.pivotBasisIndex a)) else 0
    rw [hBasicOpenLe, hbq, hClosed4]
    simpa only [B, Matrix.of_apply, Polynomial.coeff_map] using this
  · change V.value2 o rowSchedule.invU = _
    rw [hbBound3, hUinv]
  · change V.value2 o rowSchedule.scale33 = _
    rw [hbSpec9, hInvLe3]
  · have := hcan o f η
    simp only [hFourK] at this
    exact this
  · change V.value2 o (θ f a) = _
    simp only [θ]
    split_ifs
    · rw [map_mul, map_pow, htv, hInvLe3]
    · exact map_one _
  · have hMapEq12 : (N' f).map (V.value2 o) * (V.C o).traceCoefficientMatrix (V.f o) f.1 ((h o).scale_transfer_props f.1) = 1 := by
      rw [← hB o f, ← Matrix.map_mul, hN' f, Matrix.map_one _ (map_zero _) (map_one _)]
    have hNPrime := Matrix.left_inv_eq_left_inv hN hMapEq12
    change V.value2 o (M f j) = _
    rw [hNPrime]
    simp only [M, map_mul, map_pow, hQuotient, hqv, hFourK, Matrix.map_apply]

end ArithmeticCore.FrobeniusProjectiveFiltration
