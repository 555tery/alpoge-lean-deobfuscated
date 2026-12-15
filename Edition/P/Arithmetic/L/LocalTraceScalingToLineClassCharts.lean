/- Reading edition
Combines local trace scaling data sharing a common line selection to construct a line
class chart over the coefficient ring with valid compatible specializations.
-/

module
public import P.Arithmetic.L.LocalTraceMatrixScalingData
public import P.Arithmetic.R.ReducedFamilyBranchDataWithUnits
public import P.Arithmetic.H.HeightControlledMatrixSolutions

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem TraceMatrixPattern.map_trace_scale {s : WeightedBasisSetup} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : TraceMatrixPattern s) (A : ℕ) (tendsto_inv_one : WeightedBasisIndex s.σ.g → R) (scale33 : R) (i : ExtendedBasisIndex s.σ.g) :
    φ (t.scale_transfer_props A tendsto_inv_one scale33 i) = t.scale_transfer_props A (fun j => φ (tendsto_inv_one j)) (φ scale33) i := by
  rcases i with i | (_ | _) <;> simp only [TraceMatrixPattern.scale_transfer_props] <;> (try split_ifs) <;> simp

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω : Type} {V : ReducedBasisFamily hT s d Ω} {pivot : Fin (weightSpaceDimension s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (TraceMatrixPattern s)}

private theorem ReducedBasisFamily.exists_lift_of_height_bound (V : ReducedBasisFamily hT s d Ω) (x : ∀ o, (V.X o).F)
    (hx : ∀ o, ht (x o) ≤ c * V.J o) : ∃ y : V.coefficientRing, ∀ o, V.value2 o y = x o := by
  refine ⟨⟨x, heightControlledRing.mem_subsystem_iff.mpr ⟨max c 0, fun o => (hx o).trans ?_⟩⟩, fun o => rfl⟩
  have h1 := V.toBoundedDatumFamily.one_le_bound3 o
  calc c * V.J o ≤ max c 0 * V.J o := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max c 0 * max 1 (V.J o) := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_right _ _)

private theorem ReducedBasisFamily.exists_pointwise_inverse (V : ReducedBasisFamily hT s d Ω) (x : V.coefficientRing) :
    ∃ y : V.coefficientRing, ∀ o, V.value2 o y = (V.value2 o x)⁻¹ :=
  ⟨⟨_, heightControlledRing.inv_mem_regularSubalgebra x.2⟩, fun _ => rfl⟩

theorem LocalTraceScalingData.exists_compatible_line_class_chart (hs : s.Admissible5) (h : ∀ o, LocalTraceScalingData V pivot A c δ o)
    (hΛ : ∀ o, (h o).to_classWord = Λ) :
    ∃ D : LineClassChart s Λ V.coefficientRing, ∀ o, (D.filtrationRingMap (V.value2 o)).Valid2 (TraceMatrixPattern.toSelection Λ A pivot) ∧
      (h o).IsCompatibleLineClassChart (D.filtrationRingMap (V.value2 o)) := by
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
  obtain ⟨b, hBasicOpenLe, hbBound3, hbq, hbSpec9, hb⟩ := V.exists_branch_data_with_units hs hUNondegenerate hqScale
  let sc : Λ → ExtendedBasisIndex s.σ.g → V.coefficientRing := fun f => f.1.scale_transfer_props A tendsto_inv_one scale33
  have hFourK : ∀ o (f : Λ) i, V.value2 o (sc f i) = (h o).scale_transfer_props f.1 i := fun o f i => by
    simp only [sc, TraceMatrixPattern.map_trace_scale, hInvPow2, hInvLe3]
  obtain ⟨cl, hClosed4, hSmooth, hcan⟩ := V.exists_canonical_scaled_chart_tables hb sc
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
  refine ⟨⟨b, cl, θ, M⟩, fun o => ⟨⟨(hb o).valid_of_compatible_branch_data, hSmooth o _, fun f => hValueOne o f, fun f a => ?_,
    fun f i hi hi' => ?_, fun f a => ?_⟩, ⟨?_, ?_, fun f η => ?_, fun f a => ?_, fun f N hN j => ?_⟩⟩⟩
  · change V.value2 o (θ f a) * V.value2 o (cl.scale f (s.pivotBasisIndex a)) = V.value2 o b.scale33 ^ (8 * f.1.infiniteIndicator)
    rw [hClosed4, hFourK, hbSpec9, hInvLe3]
    simp only [θ, TraceMatrixPattern.scale_transfer_props, TraceMatrixPattern.infiniteIndicator, PluricanonicalIndex.four2]
    split_ifs with hinf
    · rw [map_mul, map_pow, htv, hInvLe3, mul_one, mul_assoc, mul_left_comm,
        mul_inv_cancel₀ ((h o).single_one_ne_zero2 _), mul_one]
    · simp
  · change V.value2 o (cl.scale f (.inl i)) = V.value2 o b.scale33 ^ (A * f.1.infiniteIndicator)
    rw [hClosed4, hFourK, hbSpec9, hInvLe3]
    simp only [TraceMatrixPattern.scale_transfer_props, TraceMatrixPattern.infiniteIndicator]
    split_ifs with hinf h4
    · omega
    · simp
    · simp
  · have := congrArg (V.value2 o) (hDual f a)
    simp only [map_sum, map_mul, map_pow, apply_ite (V.value2 o), map_zero] at this
    change ∑ l, V.value2 o (M f l) * (((cl.table f (f.1.line l)).τ (f.1.hIntIndicator l a)).map (V.value2 o)).coeff
        (f.1.index l) = if a = pivot then V.value2 o b.U * V.value2 o b.q ^ (8 * f.1.infiniteIndicator) *
          V.value2 o (cl.scale f (s.pivotBasisIndex a)) else 0
    rw [hBasicOpenLe, hbq, hClosed4]
    simpa only [B, Matrix.of_apply, Polynomial.coeff_map] using this
  · change V.value2 o b.invU = _
    rw [hbBound3, hUinv]
  · change V.value2 o b.scale33 = _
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
