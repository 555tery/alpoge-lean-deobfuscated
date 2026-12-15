/- Reading edition
Combines recursive coefficient conditions, identities for Hasse derivatives, constant
coefficient evaluation and numerical estimates to establish an induction step for monic
polynomials over power series.
-/

module
public import P.Arithmetic.P.PowerSeriesRootBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
namespace RootLogDerivBoundStepOfAuxiliaryBounds
open Polynomial ArithmeticCore.One

variable {L : Type} [Field L] [CharZero L]

theorem coeff_eq_zero_of_constant_coeff_eq_zero3 {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic) (hm : P.natDegree = m)
    (hs : ∀ s ∈ rootInvariants2 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [rootInvariants2, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)

theorem normalized_derivative_monic_and_degree4 {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (normalizedDerivative n g).Monic ∧ (normalizedDerivative n g).natDegree = n := by
  have hle : (normalizedDerivative n g).natDegree ≤ n := by
    unfold normalizedDerivative
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (normalizedDerivative n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [normalizedDerivative, coeff_smul, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) = algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)

theorem hasse_charpoly_monic_and_degree3 (n k : ℕ) (g : (PowerSeries L)[X]) :
    (hasseDerivativeCompanionCharpoly n k g).Monic ∧ (hasseDerivativeCompanionCharpoly n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [hasseDerivativeCompanionCharpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem root_invariants_succ_mem {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ rootInvariants2 n (normalizedDerivative n g) → s ∈ rootInvariants2 (n + 1) g) ∧
    (∀ k ≤ n, s ∈ rootInvariants2 n (hasseDerivativeCompanionCharpoly n k g) → s ∈ rootInvariants2 (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ rootInvariants2 (n + 1) g) := by
  simp only [rootInvariants2, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩

omit [CharZero L] in
theorem hasse_deriv_top_eq_one_of_monic2 {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, h1, C_1]

omit [CharZero L] in
theorem eval_hasse_deriv_zero_eq_coeff2 (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 = g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

omit [CharZero L] in
theorem coeff_zero_eval_eq_eval_map_constant_coeff2 (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
    eval₂_hom]

omit [CharZero L] in
theorem eval_derivative_one_eq_sum3 {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k), Finset.sum_range_succ,
    coeff_derivative, coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

omit [CharZero L] in
theorem coeff_zero_mul_log_deriv_eq_coeff_one {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * logDerivativeAtZero s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [logDerivativeAtZero]
  · rw [logDerivativeAtZero]
    field_simp

theorem step_bound_le_four_mul_degree_mul_pow {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have hnLt : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have hOneLeD8 : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hFourPow : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hOneLeD8) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]

end RootLogDerivBoundStepOfAuxiliaryBounds

open Polynomial ArithmeticCore.One RootLogDerivBoundStepOfAuxiliaryBounds in
theorem general_step : RootLogDerivBoundStepOfAuxiliaryBounds := by
  intro hCB hContainment hTAux hConeValue hCP hStep L _ _ _ w d n hnd ih g hg hWeight hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with hMDef
  set c := 4 * (d : ℝ) * 4 ^ d * M with hcEq
  set B := c ^ n with hB11
  have hM : 1 ≤ M := le_max_left _ _
  have hOneLeD8 : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeD8 (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have hBounded : LevelConstantCoeffAndLogDerivCondition w n (normalizedDerivative n g) := by
    intro s hs
    exact hsym s (root_invariants_succ_mem.1 hs)
  have hBoundedK : ∀ k ≤ n, LevelConstantCoeffAndLogDerivCondition w n (hasseDerivativeCompanionCharpoly n k g) := by
    intro k hk s hs
    exact hsym s (root_invariants_succ_mem.2.1 k hk hs)
  have hCoeffLe : ∀ k ≤ n, w (logDerivativeAtZero (g.coeff k)) ≤ 1 := fun k hk => (hsym _ (root_invariants_succ_mem.2.2 k hk rfl)).2
  obtain ⟨hgProp, hgAux⟩ := normalized_derivative_monic_and_degree4 hg hWeight
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    hContainment L g x hg (coeff_eq_zero_of_constant_coeff_eq_zero3 hg hWeight fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, hcSpec⟩ := hCP L w n g x hg hWeight (fun s hs => (hsym s hs).1) hx
  have hZeroVal : logDerivativeAtZero (0 : PowerSeries L) = 0 := by simp [logDerivativeAtZero]
  have hOneVal : logDerivativeAtZero (1 : PowerSeries L) = 0 := by simp [logDerivativeAtZero]
  have haBound : w (logDerivativeAtZero a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [hZeroVal, map_zero]
      linarith
    · exact ih _ hgProp hgAux hBounded a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (hContainment L _ a hgProp (coeff_eq_zero_of_constant_coeff_eq_zero3 hgProp hgAux fun s hs => (hBounded s hs).1)
        (ha.resolve_left ha0) ha0)
  have hDerivBound : ∀ k < n + 1 + 1, w (logDerivativeAtZero ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, hZeroVal, map_zero]
      linarith
    by_cases hUpper13 : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [eval_hasse_deriv_zero_eq_coeff2]
        exact (hCoeffLe k hUpper13).trans hB
      · obtain ⟨hRecDeg, hRecSpec⟩ := hasse_charpoly_monic_and_degree3 n k g
        exact ih _ hRecDeg hRecSpec (hBoundedK k hUpper13) _ (hcSpec ha0 k hUpper13) hz
    · obtain rfl : k = n + 1 := by omega
      rw [hasse_deriv_top_eq_one_of_monic2 hg hWeight, eval_one, hOneVal, map_zero]
      linarith
  rcases hy with hy0 | hNe9
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (logDerivativeAtZero x) ≤ B := haBound
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have hCoeffNe : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply hNe9
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← coeff_zero_eval_eq_eval_map_constant_coeff2, hx, map_zero]
  have hSimpleRoot : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨hGOne, hGDeriv, hgd, hGAux, hGrowth⟩ := hConeValue L w _ _ _ hg0 hCoeffNe hSimpleRoot
  have hCompEq : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans hWeight.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at hGOne hGDeriv hGAux hGrowth hCompEq
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k = G.coeff k := by
    intro k
    rw [hGrowth k, coeff_zero_eval_eq_eval_map_constant_coeff2, ← hasseDeriv_map, map_sub]
  obtain ⟨-, hTaylor⟩ := hTAux L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) hNe9 hc0
  rw [hWeight] at hTaylor
  simp only [hz] at hTaylor
  rw [← eval_derivative_one_eq_sum3 hCompEq] at hTaylor
  have hDerivNe : (derivative G).eval 1 ≠ 0 := by
    rw [hGDeriv]
    exact mul_ne_zero (sub_ne_zero.2 hCoeffNe.symm) hgd
  have hCoeffBound : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k hCompEq hGOne hGAux).1.trans ?_
    gcongr
    exact hStep L w (n + 1) d hnd
  have hDiffBound : w (logDerivativeAtZero (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have hDerivPos : 0 < w ((derivative G).eval 1) := w.pos hDerivNe
    have h1 : w ((derivative G).eval 1) * w (logDerivativeAtZero (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left hTaylor, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (hCoeffBound k) (hDerivBound k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hDerivPos
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * logDerivativeAtZero x =
      PowerSeries.coeff 0 a * logDerivativeAtZero a + PowerSeries.coeff 0 (x - a) * logDerivativeAtZero (x - a) := by
    rw [coeff_zero_mul_log_deriv_eq_coeff_one (Or.inr hxu), coeff_zero_mul_log_deriv_eq_coeff_one hau, coeff_zero_mul_log_deriv_eq_coeff_one (Or.inr hNe9),
      ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (logDerivativeAtZero x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 haBound (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx hDiffBound (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (logDerivativeAtZero x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (step_bound_le_four_mul_degree_mul_pow hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
