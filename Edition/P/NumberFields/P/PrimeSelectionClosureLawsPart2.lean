/- Reading edition
Establishes prime selection for zero orders and proves closure under relaxed bounds,
order-preserving matrix operations, index restrictions, and block diagonal combinations.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

variable {A : LocalExpansionData} {n : ℕ}

private theorem one_hundred_one_le_J {L : LiftParameters A n} (hL : L.ParameterConditions) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have house_pow_le2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul house_pow_le2 (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem h_nonneg {L : LiftParameters A n} (hL : L.ParameterConditions) : 0 ≤ L.h := by
  have := one_hundred_one_le_J hL
  unfold LiftParameters.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem transfer_cost_eq_U_sq_mul_h {L : LiftParameters A n} (hL : L.ParameterConditions) : L.transferCost = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.sizes2.1; omega : 0 < L.U)
  unfold LiftParameters.transferCost LiftParameters.h
  field_simp

private theorem transfer_cost_nonneg {L : LiftParameters A n} (hL : L.ParameterConditions) : 0 ≤ L.transferCost := by
  rw [transfer_cost_eq_U_sq_mul_h hL]
  exact mul_nonneg (by positivity) (h_nonneg hL)

private theorem epsilon_nonneg2 (L : LiftParameters A n) : 0 ≤ L.ε := by
  unfold LiftParameters.ε
  positivity

private theorem mu_one_nonneg {L : LiftParameters A n} (hL : L.ParameterConditions) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.levelBounds3.2.2.1

private theorem two_mul_J_le_mu_one {L : LiftParameters A n} (hL : L.ParameterConditions) : 2 * L.J ≤ L.μ₁ := by
  have hAuxBound := one_hundred_one_le_J hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have house_pow_le2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) house_pow_le2
  linarith [hL.levelBounds3.2.2.1]

private theorem is_witt_representation_mono2 (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → IntegerObservable} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.IsWittRepresentation Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.IsWittRepresentation Z w a y e' p' m' := by
  unfold IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.ForMostGoodPrimes IntervalDimensionModel.IsFrameApproximationAtPrime at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim2)),
    fun P hP hPCondition => ⟨(hq P hP hPCondition).1, fun E hE => ((hq P hP hPCondition).2 E ?_).trans he⟩⟩
  unfold ModApprox at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem graded_family_of_geodesic_profile (hb : CoordinateShiftProfileEstimates) {L : LiftParameters A n} (hL : L.ParameterConditions) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → IntegerObservable} {z : 𝒜 → ℝ} (hDataZ : JointLawApproximation Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.StructuralData Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have house_pow_le2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hNNonneg : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.logP2 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.piBound2.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x hDataZ).1 L.S hz P hP
  unfold ModApprox at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem combine_order_vectors_eq_sum_elim {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    sumWeightVector (orderIndicator (n := n) o) (orderIndicator o') = orderIndicator (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : LiftParameters A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoordPolynomial} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem prime_selection_zero_orders (hlb : BasicLiftProperties) (hL : L.ParameterConditions) (hw : ∀ P, IsFrameAtPrime P w) :
    L.AbcCriteria z w 0 0 0 := by
  classical
  have h0 : orderIndicator (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [orderIndicator]
  unfold LiftParameters.AbcCriteria
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem prime_selection_mono (hlb : BasicLiftProperties) (hL : L.ParameterConditions) (h : L.AbcCriteria z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.AbcCriteria z w o D' c' := by
  classical
  unfold LiftParameters.AbcCriteria at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.kappa_nonneg3
  have h2 := mul_le_mul_of_nonneg_right hc' (transfer_cost_nonneg hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (h_nonneg hL)
  linarith

private theorem prime_selection_decrease_degree (hlb : BasicLiftProperties) (hL : L.ParameterConditions) (h : L.AbcCriteria z w o D c) :
    L.AbcCriteria z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold LiftParameters.AbcCriteria at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have house_pow_le2 : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right house_pow_le2 hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have hUPos : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.transferCost := by
    unfold LiftParameters.transferCost
    rw [le_div_iff₀ hUPos]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [h_nonneg hL]

private theorem prime_selection_restrict_rows (hlb : BasicLiftProperties) (hL : L.ParameterConditions) (h : L.AbcCriteria z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.AbcCriteria z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold LiftParameters.AbcCriteria at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [orderIndicator, ho q.1 hq]

private theorem prime_selection_matrix_mul [DecidableEq σ] (hDefinable2 : ForMostGoodPrimesLawsHold) (hb : CoordinateShiftProfileEstimates) (hSupportSubset5 : OrderRespectingMatrixInvariance)
    (hL : L.ParameterConditions) (h : L.AbcCriteria z w o D c) (g : Matrix σ σ A.CoordPolynomial) (ho : ∀ α, o α ≤ n)
    (hDetOne5 : g.det ≠ 0) (hLogBound28 : logNorm2 g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β) (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.AbcCriteria z (g * Matrix.of w) o D (c + 1) := by
  unfold LiftParameters.AbcCriteria LiftParameters.Lift IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.IsFrameApproximationAtPrime at *
  intro Z hDataZ
  obtain ⟨y, ⟨compatibility_of_successive_data, hYCondition, hDegY4⟩, hr⟩ := h Z hDataZ
  have hAuxEstimate := graded_family_of_geodesic_profile hb hL hDataZ hz hN
  refine ⟨y, ⟨compatibility_of_successive_data, hYCondition, ?_⟩, ?_⟩
  · push_cast
    linarith [transfer_cost_nonneg hL, h_nonneg hL]
  · have hunit := (hDefinable2 L.S).unit g.det L.J hDetOne5 hLogBound28
    refine (hDefinable2 L.S).mono ((hDefinable2 L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [two_mul_J_le_mu_one hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, hEWitness⟩ := hAuxEstimate P hP
      refine ⟨(hSupportSubset5 L.S P w E₀ o g hP hfr hEWitness.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(hSupportSubset5 L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [epsilon_nonneg2 L]

private theorem prime_selection_restrict_columns (hb : CoordinateShiftProfileEstimates) (hf : WittRepresentationTransfer) (hSumBound37 : LevelWeightNormAndMassLaws) (hL : L.ParameterConditions)
    (h : L.AbcCriteria z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.CoordPolynomial) (hf' : Function.Injective f) (hw : ∀ α v, tripleForm w α v = tripleForm w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.AbcCriteria (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨box_approx_restrict, -, -, -, -, -, -, hProfileAux, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, exists_renaming_of_common_target⟩ := ArithmeticCore.E.witt_coordinate_laws
  unfold LiftParameters.AbcCriteria LiftParameters.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := hProfileAux ∅ z
  have hV0 : JointLawApproximation V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, total_variation_self])⟩
  have hProfileComp : JointLawApproximation (V ∘ f) (z ∘ f) 0 := box_approx_restrict V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := exists_renaming_of_common_target (V ∘ f) Z' (z ∘ f) 0 0 hProfileComp hZ'
  obtain ⟨y, ⟨compatibility_of_successive_data, -, hDegY4⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.transferCost + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [transfer_cost_nonneg hL, h_nonneg hL]
  have hrep : L.S.IsWittRepresentation V w ((1 : ℝ≥0) • orderIndicator o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact is_witt_representation_mono2 _ hr le_rfl (by linarith [hL.piBound2.1]) le_rfl
  have hoff : IsAdapted (renameFamily2 g (map_mem2 (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold IsAdapted at hg ⊢
    exact hg.trans (by linarith [hL.piBound2.1])
  have hWeightRestriction : IsRowFormPullback (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (orderIndicator o q : ℝ) ≤ L.U := (hSumBound37 L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (orderIndicator o) y g 1 _ _ _ one_pos compatibility_of_successive_data hD
    hrep (graded_family_of_geodesic_profile hb hL hV0 hz hN) (fun α => hV0.1 α) hoff hWeightRestriction hcard hsum
  refine ⟨y', hy', is_witt_representation_mono2 _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [epsilon_nonneg2 L]
  · push_cast
    linarith [mu_one_nonneg hL]

private theorem prime_selection_block_diag (hlb : BasicLiftProperties) (hls : ScaleAssembly) (hL : L.ParameterConditions) (h : L.AbcCriteria z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.CoordPolynomial} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.AbcCriteria z' w' o' D' c')
    (hPoly8 : L.withinBounds (Sum.elim z z') (orderIndicator (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.transferCost) (c + c')) :
    L.AbcCriteria (Sum.elim z z') (blockDiagWeights w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨box_approx_restrict, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.sizes2.1; omega : 2 ≤ L.U)
  have h0 := h_nonneg hL
  have hKMulHLeHalf : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.transferCost / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [transfer_cost_eq_U_sq_mul_h hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') hPoly8.left_independent_input_proof
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) hPoly8.left_independent_input_proof
  unfold LiftParameters.AbcCriteria at *
  intro Z hDataZ
  have hProfileInl : JointLawApproximation (Z ∘ Sum.inl) z 0 := box_approx_restrict Z (Sum.elim z z') 0 hDataZ Function.Embedding.inl
  have hProfileInr : JointLawApproximation (Z ∘ Sum.inr) z' 0 := box_approx_restrict Z (Sum.elim z z') 0 hDataZ Function.Embedding.inr
  obtain ⟨y₁, ⟨hLeftYMem, -, hLeftYCondition⟩, -⟩ := h _ hProfileInl
  obtain ⟨y₂, ⟨hRightYMem, -, hRightYCondition⟩, -⟩ := h' _ hProfileInr
  have n₁ := A.D_nonneg hLeftYMem
  have n₂ := A.D_nonneg hRightYMem
  have hl₁ : L.Lift z w (orderIndicator o) (L.S.κ * D + c * L.transferCost + L.transferCost / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [transfer_cost_nonneg hL]) le_rfl
  have hl₂ : L.Lift z' w' (orderIndicator o') (L.S.κ * D' + c' * L.transferCost + L.transferCost / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [transfer_cost_nonneg hL]) le_rfl
  have e : L.S.κ * D + c * L.transferCost + L.transferCost / 2 + (L.S.κ * D' + c' * L.transferCost + L.transferCost / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.transferCost := by
    push_cast
    ring
  have hRewrittenRelation := hPoly8
  rw [← e, ← combine_order_vectors_eq_sum_elim o o'] at hRewrittenRelation
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [hKMulHLeHalf c hc])
    (by linarith [hKMulHLeHalf c' hc']) hRewrittenRelation hl₁ hl₂
  rw [e, combine_order_vectors_eq_sum_elim o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z hDataZ
  push_cast
  linarith [transfer_cost_nonneg hL]

theorem prime_selection_closure_laws : liftOrderStep := by
  intro hDefinable2 _ hb hf hlb hls hSumBound37 hSupportSubset5 A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨prime_selection_zero_orders hlb hL, fun h => ⟨fun _ _ hD hc => prime_selection_mono hlb hL h hD hc,
    prime_selection_decrease_degree hlb hL h,
    fun g ho hDetOne5 hLogBound28 hg hz hN => prime_selection_matrix_mul hDefinable2 hb hSupportSubset5 hL h g ho hDetOne5 hLogBound28 hg hz hN,
    fun f hf' ho => prime_selection_restrict_rows hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => prime_selection_restrict_columns hb hf hSumBound37 hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ hPoly8 h' => prime_selection_block_diag hlb hls hL h h' hPoly8⟩⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
