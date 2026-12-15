/- Reading edition
Combines two simple root weight estimates with inverse clearing and distinct residue
splitting to obtain an explicit transfer cost and bound it monotonically.
-/

module
public import P.Arithmetic.L.LocalSplittingAndAuxiliaryValueBounds
public import P.Vojta.S.SimpleWittRootWeightBounds
public import P.Arithmetic.W.WeightedWittFrameEvaluation
public import P.Arithmetic.W.WittFrameTransferByResidueSplitting

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc.Sized2
open Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.PeriodRepresentation

def HasSimpleRootWeightBound (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, WittWeightBound p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    WittWeightBound p K n x c (WittVector.teichmuller p (θ.coeff 0)) → WittWeightBound p K n x c (WittVector.teichmuller p u) →
    WittWeightBound p K n x c' θ

def weightedFrameBoundAt (δ n growthBound5 : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (integerShift k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : LocalFrame (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : CoordPolynomial K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.withinBounds (growthBound5 * integerShift) (k2 growthBound5 integerShift k) → T.vp.coeff 0 ≠ 0 →
    T.forms2 ⊆ Set.range r → R ∈ weightAtMost p _ K 1 k → R ∈ weightAtMost p _ K (Sum.elim 0 1) integerShift →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ ArithmeticCore.V.PeriodRepresentation.evalSpace p K n r (2 * k2 growthBound5 integerShift k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

theorem simple_root_weight_bound_of_input (hs : weightedSpanLawsStatement) (G c n : ℕ) : HasSimpleRootWeightBound G c n (coefficientBound4 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg hGCoeff hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hAddMem, -, int, hScalarMem, mulI, -⟩ := hs p K n η S x
  have hBoundMono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → WittWeightBound p K n x a z → WittWeightBound p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have hBoundZero : ∀ a : ℕ, WittWeightBound p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hBoundPow : ∀ {a : ℕ} {z : WittVector p S}, WittWeightBound p K n x a z → ∀ m : ℕ,
      WittWeightBound p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have hFiltrationPow : ∀ {a : ℝ} {y : S}, y ∈ evalSpace p K n x a → ∀ m : ℕ, y ^ m ∈ evalSpace p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hAddMem _ _ _ _ ih hy
  have hBoundSum : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, WittWeightBound p K n x C (f k)) →
      WittWeightBound p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (WittWeightBound p K n x C) (fun a b ha hb => (hScalarMem C a b ha hb).1) (hBoundZero C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ evalSpace p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := hFiltrationPow h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ evalSpace p K n x (coefficientBound4 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show coefficientBound4 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hInitialPartBound : WittWeightBound p K n x (coefficientBound4 G c i) (wittPrefix θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [wittPrefix, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast coefficient_bound_monotone G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [wittPrefix, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have hEvalInitialBound : WittWeightBound p K n x (c + G * coefficientBound4 G c i : ℕ) (g.eval (wittPrefix θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine hBoundSum _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hBoundMono (by gcongr) (mulI _ _ _ _ (hg k) (hBoundPow hInitialPartBound k))
      have hCoeffEq := eval_coeff_eq_prefix_add_derivative2 (j := i + 1) g θ (by omega)
      rw [hGCoeff] at hCoeffEq
      simp only [WittVector.zero_coeff] at hCoeffEq
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hThetaCoeffSucc : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (wittPrefix θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hCoeffEq.symm - θ.coeff (i + 1) * hD
      rw [hThetaCoeffSucc]
      refine Submodule.neg_mem _ ?_
      have hm := hAddMem _ _ _ _ (hu0 (i + 1) hj) (hEvalInitialBound (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * coefficientBound4 G c i) ≤ coefficientBound4 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * coefficientBound4 G c i
        nlinarith [Nat.zero_le (coefficientBound4 G c i)]
      calc _ = ((c + (c + G * coefficientBound4 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast coefficient_bound_monotone G c hj.le) (main j hj)

open ArithmeticCore.UniformSelection.Loc.WeightedFrameReduction in
theorem weighted_frame_bound_of_simple_roots (spanLaws : weightedSpanLawsStatement) (hCAux6 : TeichmullerInverseWeightClearing) (hEvaluationTransfer2 : lagrangeEvalStatement) (spanBound : filtrationPowerSumStatement) {δ n c₁ c₂ : ℕ}
    (hc₁ : HasSimpleRootWeightBound δ 2 n c₁) (hc₂ : HasSimpleRootWeightBound 1 (3 + δ * c₁) n c₂) : weightedFrameBoundAt δ n (c₂ + 1) := by
  intro p _ K Ω _ _ _ _ integerShift k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE hWithin hvp hRangeSub3 hRBound hTrdegLe hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set constCoeff := T.vp.coeff 0 with hValNeZero2
  set k₂ := k2 (c₂ + 1) integerShift k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.coeff12 a] (Sum.elim (T.y · a) fun v => ![T.exceptionRateNNReal v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := constantAndTeichmullerFamily r t
  let u : A → Ω := fun _ => constCoeff⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, WittWeightBound p K n x 1 (x l) := (spanLaws p K n _ _ x).2.2.2.1
  have hx' : ∀ o, WittWeightBound p K n x' 1 (x' o) := (spanLaws p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, WittWeightBound p K n x' c a → WittWeightBound p K n x' c' b →
      WittWeightBound p K n x' (c + c' : ℕ) (a * b) := (spanLaws p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, WittWeightBound p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have hTeichmullerMem : ∀ j, WittWeightBound p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : WittWeightBound p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, WittWeightBound p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * constCoeff⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (hTeichmullerMem j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => assembleWittFamily fun a => T.exceptionRateNNReal i (T.s i a)
  have hProjTheta : ∀ i a, proj a (Θ i) = T.exceptionRateNNReal i (T.s i a) := fun i a => proj_assemble_witt_family _ a
  have hDerivativeEvalEq : ∀ i τ, (derivative (∏ σ, (X - C (T.exceptionRateNNReal i σ)))).eval (T.exceptionRateNNReal i τ) = T.g' i τ := fun i τ => by
    have := hEvaluationTransfer2 _ _ (T.exceptionRateNNReal i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, LocalFrame.g', ← this]
    simp
  have hΘ : ∀ i, WittWeightBound p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.exceptionRateNNReal i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * constCoeff⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((natDegree_prod_X_sub_C_le2 _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := hRangeSub3 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact weighted_span_bound_mono11 spanLaws (hconst l) (by norm_num)
    · refine eq_of_forall_proj_eq fun a => ?_
      rw [proj_eval_map_const, map_zero, hProjTheta, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (hWithin.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeff_apply_eq_proj_coeff, derivative_map, proj_eval_map_const, hProjTheta, hDerivativeEvalEq]
      show (T.ia i a).coeff 0 * constCoeff⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact weighted_span_bound_mono11 spanLaws (hTeichmullerMem (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let polyFamily : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.interpolationNumerator i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (polyFamily i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (polyFamily i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => assembleWittFamily fun a => T.z i (T.s i a)
  have hProjZ : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => proj_assemble_witt_family _ a
  have hProjL : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_map_const, hProjTheta]; exact hEvaluationTransfer2 _ _ (T.exceptionRateNNReal i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_map_const, hProjTheta]; exact hEvaluationTransfer2 _ _ (T.exceptionRateNNReal i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, WittWeightBound p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    weighted_span_bound_eval2 spanLaws x' _ (natDegree_map_le.trans ((nat_degree_interpolation_numerator_le_card _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := hRangeSub3 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, WittWeightBound p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    weighted_span_bound_eval2 spanLaws x' _ (natDegree_map_le.trans ((nat_degree_interpolation_numerator_le_card _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := hRangeSub3 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hZ : ∀ i, WittWeightBound p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = constCoeff := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (hWithin.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * constCoeff⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact weighted_span_bound_mono11 spanLaws (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact weighted_span_bound_mono11 spanLaws (((spanLaws p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact weighted_span_bound_mono11 spanLaws (weighted_span_bound_zero spanLaws x' 0) (by push_cast; positivity)
    · refine eq_of_forall_proj_eq fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, hProjL, hpL, hProjZ]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeff_apply_eq_proj_coeff, hProjL, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * constCoeff⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * constCoeff⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeff_apply_eq_proj_coeff (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * constCoeff⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * constCoeff⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * constCoeff⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact weighted_span_bound_mono11 spanLaws (hmul' _ _ _ _ (hinv _) (span_bound_teichmuller_coeff_zero (hL i))) (by push_cast; linarith)
    · exact weighted_span_bound_mono11 spanLaws (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have hTeich : WittWeightBound p K n x 1 (WittVector.teichmuller p fun _ : A => constCoeff) := hx (.inr (.inl 1))
  have hScaledProduct := cleared_mixed_eval_mem_filtration spanLaws hCAux6 hn x (fun _ => constCoeff) u (funext fun _ => mul_inv_cancel₀ hvp) hTeich Y (fun j => hx _)
    Z c₂ hZ R k integerShift hRBound hTrdegLe
  have hPowQMem := pow_mem_scaled_span spanLaws (coeff_zero_mem_evaluated_filtration hn (hx (.inr (.inl 2)))) q
  have hPowKappaQMem := pow_mem_scaled_span spanLaws (coeff_zero_mem_evaluated_filtration hn hTeich) (integerShift * q)
  rw [cast_pow_mul_reciprocal_eq_one] at hPowQMem
  rw [Nat.cast_mul, mul_assoc, cast_pow_mul_reciprocal_eq_one, mul_one] at hPowKappaQMem
  have hW := (spanLaws p K n _ _ x).2.2.1 _ _ _ _ ((spanLaws p K n _ _ x).2.2.1 _ _ _ _ hPowQMem hPowKappaQMem) hScaledProduct
  obtain ⟨preimagePoly, hQW, hMapPreimageEq⟩ := Submodule.mem_map.1 (mem_evaluated_filtration_of_le spanLaws hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, k2]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) integerShift,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * integerShift)]))
  have hEvalPreimage : ∀ a, ev K _ x preimagePoly a = (T.coeff12 a).coeff 0 ^ q * constCoeff ^ (integerShift * q) * (constCoeff ^ (c₂ * integerShift * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun hMapPreimageEq a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ev_apply]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, constantAndTeichmullerFamily, proj_teichmuller, t, st]
    · exact hProjZ i a
  have htrace := weighted_eval_sum_mem_filtration spanLaws spanBound hn r t (fun a => (T.f670928 a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := hRangeSub3 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have hMapProdConstCoeff : (∏ a, (X - C (T.auxCoord2 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.f670928 a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← hMapProdConstCoeff, coeff_map, ← hl]
      exact coeff_zero_mem_evaluated_filtration hn ((spanLaws p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := hRangeSub3 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.f670928 a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.auxCoord2 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeff_zero_mem_evaluated_filtration hn ((spanLaws p K n _ _ r).2.2.2.1 l)) preimagePoly k₂ hQW
  obtain ⟨l₀, hl₀⟩ := hRangeSub3 (Or.inl rfl)
  have hCoeffPowMem := pow_mem_scaled_span spanLaws (coeff_zero_mem_evaluated_filtration hn ((spanLaws p K n _ _ r).2.2.2.1 l₀)) q
  rw [cast_pow_mul_reciprocal_eq_one, hl₀] at hCoeffPowMem
  refine ⟨T.binaryEncode.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) * ev K _ x preimagePoly a,
    mem_evaluated_filtration_of_le spanLaws ((spanLaws p K n _ _ r).2.2.1 _ _ _ _ hCoeffPowMem htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.coeff12 a).coeff 0 * T.β.coeff 0 * constCoeff ^ ((c₂ + 1) * integerShift + 1) := fun a => by
    rw [← (hWithin.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_zero_pow9]
  have hConstCoeffEq : constCoeff = T.binaryEncode.coeff 0 * ∑ a, (T.f670928 a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff hWithin.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * constCoeff ^ q * ev K _ x preimagePoly a := fun a => by
    rw [hEvalPreimage a, hc₀ a, hbe a]
    ring
  have hSumPowEq : (∑ a, (T.f670928 a).coeff 0 ^ k₂) ^ q = ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * constCoeff ^ q = c₀ * (T.binaryEncode.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂)) by
    rw [hConstCoeffEq, mul_pow, hSumPowEq]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

open ArithmeticCore.UniformSelection.Core in
theorem frame_transfer_of_weighted_bound (hDistinctResidueSplitting : WittSplittingOfSeparableReduction) {δ n growthBound5 : ℕ} (hHyp6 : weightedFrameBoundAt δ n growthBound5) : wittRepresentationReduction δ n growthBound5 := by
  intro γ σ ν η ζ φ _ _ 𝒜 integerShift k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW hZBound hSmooth hLocalCondition hR1 hSqBound hEvalEq hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (to_combined_input (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ to_combined_input
  have hcomp : (evalParameters c x).comp up = evalParameters c x' := eval_comp_rename_primary c x to_combined_input
  have hEvalPoly : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (evalParameters c x) t = evalConstraintExpr c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have hWMap : (universalFrameScheme 𝒜 δ f).W = 𝒜.W.map up := rfl
  have hMap : ∀ i, (universalFrameScheme 𝒜 δ f).secondaryRate i = (𝒜.secondaryRate (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hMapB : ∀ i, (universalFrameScheme 𝒜 δ f).exceptionRateNNReal i = (𝒜.exceptionRateNNReal (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hMapC : ∀ i, (universalFrameScheme 𝒜 δ f).extraSets i = (𝒜.extraSets (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hYMap : ∀ j, (universalFrameScheme 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have hBeMap : (universalFrameScheme 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have hDEq : evalParameters c x (universalFrameScheme 𝒜 δ f).D = evalParameters c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have hBetaEq : evalParameters c x (universalFrameScheme 𝒜 δ f).β = x (auxiliaryVariable f (.inr (.inr 1))) := eval_X_inr c x _
  have hunit : IsUnit (evalParameters c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨hEst, hUnitAux, hSmoothData, hSmoothConclusion⟩ := (hSmooth (WittVector p Ω) (evalParameters c x)).1 hunit
  have hUnitD : IsUnit (evalParameters c x' 𝒜.D) := hDEq ▸ hEst
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := hDistinctResidueSplitting p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have hWMonic : ((universalFrameScheme 𝒜 δ f).W.map (evalParameters c x)).Monic := by
    rw [hWMap]
    exact (𝒜.monic.1.map up).map _
  have hMonic : ∀ i, (((universalFrameScheme 𝒜 δ f).secondaryRate i).map (evalParameters c x)).Monic := by
    intro i
    rw [hMap]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, hRoots⟩ := roots _ hWMonic hSmoothData
  choose ρ hρ hRhoIntegrable using fun i => roots _ (hMonic i) (hSmoothConclusion i)
  have hWDeg : ((universalFrameScheme 𝒜 δ f).W.map (evalParameters c x)).natDegree = 𝒜.W.natDegree := by
    rw [hWMap, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have hDegEq : ∀ i, (((universalFrameScheme 𝒜 δ f).secondaryRate i).map (evalParameters c x)).natDegree = (𝒜.secondaryRate (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [hMap, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((universalFrameScheme 𝒜 δ f).W.map (evalParameters c x)).natDegree) := ⟨⟨0, by rw [hWDeg]; exact hW⟩⟩
  have hRootW : ∀ a, evalConstraintExpr c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((universalFrameScheme 𝒜 δ f).W.map (evalParameters c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, hWMap, hEvalPoly] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((universalFrameScheme 𝒜 δ f).exceptionRateNNReal i).eval₂ (evalParameters c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((universalFrameScheme 𝒜 δ f).secondaryRate i).map (evalParameters c x)).eval (((universalFrameScheme 𝒜 δ f).exceptionRateNNReal i).eval₂ (evalParameters c x) (Θ a)) = 0 := by
      rw [eval_map, hMap, hMapB, hEvalPoly, hEvalPoly]
      exact (hLocalCondition (WittVector p Ω) x' (Θ a) hUnitD (hRootW a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (universalFrameScheme 𝒜 δ f).SplittingData (evalParameters c x) (Fin ((universalFrameScheme 𝒜 δ f).W.map (evalParameters c x)).natDegree)
      (fun i => Fin (((universalFrameScheme 𝒜 δ f).secondaryRate i).map (evalParameters c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨hRoots, hRhoIntegrable⟩, exists_iterated_contraction := ⟨hΘ, hρ⟩, exceptionRateNNReal := hs }
  obtain ⟨T, r', hAdmissible, hRSpec, hr', hrange⟩ := ((hSmooth (WittVector p Ω) (evalParameters c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, hTBound, hTRoots, hTRange, hTLast⟩ := hAdmissible
  have hREq : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have hRangeSub3 : T.forms2 ⊆ Set.range r := by
    rw [← hREq, hrange]
  have hValNeZero2 : T.vp.coeff 0 ≠ 0 := by
    rw [hTBound]
    exact coeff_zero_ne_zero_of_is_unit4 hUnitAux
  have hcard : ∀ i, Fintype.card (Fin (((universalFrameScheme 𝒜 δ f).secondaryRate i).map (evalParameters c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, hDegEq]
    exact hZBound i
  have hEvalQ : ∀ a, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine hEvalEq Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (isUnit_coeff_zero_of_isUnit hUnitD) (fun j _ => by rw [hRootW a]) ?_ ?_ ?_
    · intro j
      have h := (hTLast a).2.2 j
      rw [hDEq, hYMap, hEvalPoly] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : evalParameters c x' 𝒜.D * T.z i (T.s i a) =
          evalConstraintExpr c x' (evalConstraintExpr c x' (Θ a) (𝒜.exceptionRateNNReal (f.getD 𝒜.inf) i)) (𝒜.extraSets (f.getD 𝒜.inf) i) := by
        have h := (hTRange i (T.s i a)).2.2
        rw [hDEq] at h
        rw [h, hTs]
        show ((universalFrameScheme 𝒜 δ f).extraSets i).eval₂ (evalParameters c x) (ρ i (s i a)) = _
        rw [← hs i a, hMapC, hMapB, hEvalPoly, hEvalPoly]
      exact fun j _ => by rw [e]
    · have h := (hTLast a).2.1
      rw [hDEq, hBeMap, hEvalPoly] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := hHyp6 p (PrimeCoordinates.PrimeFieldClosure p) Ω integerShift k η ζ _ (Fin M) _ T r
    (ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀) R hn hcard hRSpec hValNeZero2 hRangeSub3 hR1 hSqBound hEvalQ
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, hTRoots, hBetaEq]
  rfl

def explicitTransferCost2 (δ n : ℕ) : ℕ := coefficientBound4 1 (3 + δ * coefficientBound4 δ 2 n) n + 1

theorem simple_root_weight_bound_mono {G c n G' c' n' : ℕ} (hG : G ≤ G') (hc : c ≤ c') (hn : n ≤ n') :
    coefficientBound4 G c n ≤ coefficientBound4 G' c' n' := by
  refine le_trans ?_ (coefficient_bound_monotone G' c' hn)
  clear hn
  induction n with
  | zero => exact hc
  | succ n ih => exact Nat.add_le_add (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul (Nat.succ_le_succ hG) ih)

theorem explicit_transfer_cost_le_diagonal {δ n g : ℕ} (hδ : δ ≤ g) (hn : n ≤ g) : explicitTransferCost2 δ n ≤ explicitTransferCost2 g g :=
  Nat.succ_le_succ (simple_root_weight_bound_mono le_rfl (Nat.add_le_add_left (Nat.mul_le_mul hδ (simple_root_weight_bound_mono hδ le_rfl hn)) 3) hn)

theorem frame_transfer_at_explicit_cost (spanLaws : weightedSpanLawsStatement) (hCAux6 : TeichmullerInverseWeightClearing) (hEvaluationTransfer2 : lagrangeEvalStatement) (spanBound : filtrationPowerSumStatement) (hW : WittSplittingOfSeparableReduction) (δ n : ℕ) :
    wittRepresentationReduction δ n (explicitTransferCost2 δ n) :=
  frame_transfer_of_weighted_bound hW (weighted_frame_bound_of_simple_roots spanLaws hCAux6 hEvaluationTransfer2 spanBound (simple_root_weight_bound_of_input spanLaws _ _ _) (simple_root_weight_bound_of_input spanLaws _ _ _))

end ArithmeticCore.UniformSelection.Loc.Sized2
