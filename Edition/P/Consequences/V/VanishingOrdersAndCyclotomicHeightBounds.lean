/- Reading edition
Combines finite place formulas and archimedean estimates to bound weighted prime sums
involving J and establishes ramification and norm identities for cyclotomic extensions.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates
public import P.Consequences.H.HeightInvarianceAndRootBound
public import P.Consequences.P.PrimeSupportUnderFieldExtension

@[expose] public section

namespace ArithmeticResults.CyclotomicHeightBounds

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module

section FieldScaling

variable {K : Type} [Field K] [NumberField K]

theorem valuation_eq_exp_neg_vanishingOrder (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-projectiveVanishingOrder v x) := by
  rw [projectiveVanishingOrder, neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr hx

theorem vanishingOrder_mul (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder v (x * y) = projectiveVanishingOrder v x + projectiveVanishingOrder v y := by
  rw [projectiveVanishingOrder, projectiveVanishingOrder, projectiveVanishingOrder, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hy)]
  ring

theorem vanishingOrder_inv2 (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    projectiveVanishingOrder v x⁻¹ = -projectiveVanishingOrder v x := by
  rw [projectiveVanishingOrder, projectiveVanishingOrder, map_inv₀, WithZero.log_inv]

theorem projectiveVanishingOrder_div (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder v (x / y) = projectiveVanishingOrder v x - projectiveVanishingOrder v y := by
  rw [div_eq_mul_inv, vanishingOrder_mul v hx (inv_ne_zero hy), vanishingOrder_inv2]
  ring

theorem vanishingOrder_pow (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    projectiveVanishingOrder v (x ^ n) = n * projectiveVanishingOrder v x := by
  induction n with
  | zero => simp [projectiveVanishingOrder]
  | succ n ih =>
    rw [pow_succ, vanishingOrder_mul v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem valuation_eq_one_iff_vanishingOrder_eq_zero (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = 1 ↔ projectiveVanishingOrder v x = 0 := by
  rw [valuation_eq_exp_neg_vanishingOrder v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

theorem valuation_le_one_iff_nonneg_vanishingOrder (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x ≤ 1 ↔ 0 ≤ projectiveVanishingOrder v x := by
  rw [valuation_eq_exp_neg_vanishingOrder v hx, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

theorem one_lt_valuation_iff_vanishingOrder_neg (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    1 < v.valuation K x ↔ projectiveVanishingOrder v x < 0 := by
  rw [valuation_eq_exp_neg_vanishingOrder v hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos]

theorem vanishingOrder_natCast_nonneg (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ projectiveVanishingOrder v (n : K) := by
  rw [← valuation_le_one_iff_nonneg_vanishingOrder v (Nat.cast_ne_zero.mpr hn)]
  have := v.valuation_le_one (K := K) (n : 𝓞 K)
  simpa using this

theorem min_order_le_order_sub2 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x - y ≠ 0) : min (projectiveVanishingOrder v x) (projectiveVanishingOrder v y) ≤ projectiveVanishingOrder v (x - y) := by
  have h := Valuation.map_sub (v.valuation K) x y
  rw [valuation_eq_exp_neg_vanishingOrder v hx, valuation_eq_exp_neg_vanishingOrder v hy, valuation_eq_exp_neg_vanishingOrder v hxy] at h
  rcases le_max_iff.mp h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega


theorem finitePlace_eq_absNorm_pow (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-projectiveVanishingOrder v x) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', valuation_eq_exp_neg_vanishingOrder v hx,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, zpow_neg]
  push_cast
  rfl

theorem log_absNorm_pos2 (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem posLog_finitePlace_eq (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    posLog (FinitePlace.mk v x) = max 0 (-(projectiveVanishingOrder v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finitePlace_eq_absNorm_pow v hx, Real.posLog, Real.log_zpow,
    max_mul_of_nonneg _ _ (log_absNorm_pos2 v).le, zero_mul]
  push_cast
  rfl

theorem log_finitePlace_eq (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    log (FinitePlace.mk v x) = -(projectiveVanishingOrder v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finitePlace_eq_absNorm_pow v hx, Real.log_zpow]
  push_cast
  ring

theorem finitePlace_eq_one_of_valuation (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0)
    (h : v.valuation K x = 1) : FinitePlace.mk v x = 1 := by
  rw [finitePlace_eq_absNorm_pow v hx, (valuation_eq_one_iff_vanishingOrder_eq_zero v hx).mp h, neg_zero, zpow_zero]

theorem finsum_finitePlace_eq_sum_of_support (f : ℝ → ℝ) (hf : f 1 = 0) {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ᶠ w : FinitePlace K, f (w x) = ∑ v ∈ T, f (FinitePlace.mk v x) := by
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_eq_sum_of_support_subset _ fun v hWitness => ?_
  by_contra h
  exact hWitness (by
    change f (FinitePlace.mk v x) = 0
    rw [finitePlace_eq_one_of_valuation v hx (by by_contra h'; exact h (hT v h')), hf])

theorem finprod_finitePlace_eq {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∏ᶠ w : FinitePlace K, w x = ∏ v ∈ T, FinitePlace.mk v x := by
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hWitness => ?_
  by_contra h
  exact hWitness (by
    change FinitePlace.mk v x = 1
    exact finitePlace_eq_one_of_valuation v hx (by by_contra h'; exact h (hT v h')))

theorem sum_embeddings_eq_sum_infinitePlaces_mult (f : ℝ → ℝ) (x : K) :
    ∑ σ : K →+* ℂ, f ‖σ x‖ = ∑ w : InfinitePlace K, (w.mult : ℝ) * f (w x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f (w x)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro σ hσ
  rw [← (Finset.mem_filter.mp hσ).2]
  rfl

theorem logHeight_eq_embeddings_add_orders {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    Height.logHeight₁ x = ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(projectiveVanishingOrder v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [NumberField.logHeight₁_eq, sum_embeddings_eq_sum_infinitePlaces_mult,
    finsum_finitePlace_eq_sum_of_support posLog Real.posLog_one hx T hT]
  congr 1
  exact Finset.sum_congr rfl fun v _ => posLog_finitePlace_eq v hx

theorem sum_pos_order_log_norm_le_height {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, max 0 (projectiveVanishingOrder v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      finrank ℚ K * ht x := by
  have hT' : ∀ v, v.valuation K x⁻¹ ≠ 1 → v ∈ T := fun v h =>
    hT v (by rwa [map_inv₀, ne_eq, inv_eq_one] at h)
  have h := logHeight_eq_embeddings_add_orders (inv_ne_zero hx) T hT'
  rw [Height.logHeight₁_inv] at h
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', h]
  simp only [vanishingOrder_inv2, Int.cast_neg, neg_neg]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (σ : K →+* ℂ) _ =>
    Real.posLog_nonneg (x := ‖σ x⁻¹‖)]

theorem local_height_sum_eq_degree_mul_ht {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(projectiveVanishingOrder v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) =
      finrank ℚ K * ht x := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', logHeight_eq_embeddings_add_orders hx T hT]

theorem sum_order_log_norm_eq_embedding_logs {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, (projectiveVanishingOrder v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ σ : K →+* ℂ, log ‖σ x‖ := by
  have h := prod_abs_eq_one (K := K) hx
  rw [finprod_finitePlace_eq hx T hT] at h
  have hw : ∀ w : InfinitePlace K, 0 < w x := fun w => w.pos_iff.mpr hx
  have hm : ∀ v ∈ T, 0 < FinitePlace.mk v x := fun v _ => FinitePlace.pos_iff.mpr hx
  have h2 := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw w) _).ne'
    (Finset.prod_pos hm).ne', Real.log_prod (fun w _ => (pow_pos (hw w) _).ne'),
    Real.log_prod (fun v hWitness => (hm v hWitness).ne')] at h2
  simp only [Real.log_pow] at h2
  rw [sum_embeddings_eq_sum_infinitePlaces_mult]
  rw [Finset.sum_congr rfl fun v hWitness => log_finitePlace_eq v hx] at h2
  simp only [neg_mul, Finset.sum_neg_distrib] at h2
  linarith


theorem finsum_log_norm_eq_sum_ite (P : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred P]
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, P v → v ∈ T) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : P v), log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ T, if P v then log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := T.filter P) fun {v} _ =>
    ⟨fun h => Finset.mem_filter.mpr ⟨hT v h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩,
    Finset.sum_filter]

theorem logHeight_natCast2 (n : ℕ) (hn : n ≠ 0) : ht (n : K) = log n := by
  have h := ht_intCast2 (F := K) (n : ℤ)
  push_cast at h
  rw [h, abs_of_nonneg (Nat.cast_nonneg _),
    max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)]

theorem orders_zero_of_six_mul_order_zero (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p ≠ 0)
    (h : projectiveVanishingOrder v (6 * p : K) = 0) : projectiveVanishingOrder v (1728 : K) = 0 ∧ projectiveVanishingOrder v (p : K) = 0 := by
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have e1 : (6 * p : K) ^ 6 = ((1728 : ℕ) : K) * ((27 * p ^ 6 : ℕ) : K) := by push_cast; ring
  have e2 : (6 * p : K) = ((6 : ℕ) : K) * (p : K) := by push_cast; ring
  have h6 : (6 * p : K) ≠ 0 := mul_ne_zero (by norm_num) hp'
  have h1 := vanishingOrder_pow v h6 6
  rw [e1, vanishingOrder_mul v (by norm_num) (Nat.cast_ne_zero.mpr (by positivity)), h] at h1
  have h2 := vanishingOrder_mul v (K := K) (x := ((6 : ℕ) : K)) (y := (p : K)) (by norm_num) hp'
  rw [← e2, h] at h2
  have a := vanishingOrder_natCast_nonneg v (K := K) (n := 1728) (by norm_num)
  have b := vanishingOrder_natCast_nonneg v (K := K) (n := 27 * p ^ 6) (by positivity)
  have c := vanishingOrder_natCast_nonneg v (K := K) (n := 6) (by norm_num)
  have d := vanishingOrder_natCast_nonneg v (K := K) (n := p) hp
  push_cast at a b c d h1 h2
  constructor <;> omega

end FieldScaling

section Estimates25

variable {K : Type} [Field K] [NumberField K]

theorem log_le_of_pow_mul_max_bound {a b : ℝ} {p : ℕ} (hp : p ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (h : a ≤ (p : ℝ) ^ 300 * max 1 b ^ 3) : log a ≤ 300 * log p + 3 * posLog b := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hm : (0 : ℝ) < max 1 b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    ← Real.posLog_eq_log_max_one hb] at h1
  push_cast at h1
  linarith

theorem weighted_order_sum_ge_twenty_four (k a b n y : ℤ) (hk : k = 2 ∨ k = 10) (t s c : ℤ)
    (ht : t = 3 * a - n) (hs : s = 2 * b - n) (hc : c = 24 * y - 2 * k * n) (hPos12 : 0 ≤ t)
    (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hpos : t ≠ 0 ∨ s ≠ 0)
    (hAux2 : k = 10 → 3 ∣ n) : 24 ≤ 8 * t + 12 * s + c := by
  rcases hk with rfl | rfl
  · omega
  · have := hAux2 rfl
    omega

theorem log_conductor_le_height_jInv (c₄ c₆ D y J : K) (k p : ℕ) (hp : p.Prime) (hk : k = 2 ∨ k = 10)
    (hD : D ≠ 0) (hc₄ : c₄ ≠ 0) (hC6 : c₆ ≠ 0) (hy : y ≠ 0) (hIndexJ : J = c₄ ^ 3 / D)
    (hJ1 : J - 1728 = c₆ ^ 2 / D)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K),
      3 * min 0 (projectiveVanishingOrder w J) - 144 * projectiveVanishingOrder w (p : K) ≤ projectiveVanishingOrder w (y ^ 24 / D ^ (2 * k)))
    (hSup4 : ∀ σ : K →+* ℂ, ‖σ (y ^ 24 / D ^ (2 * k))‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ J‖ ^ 3)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ w ∈ S, projectiveVanishingOrder w (6 * p : K) = 0 ∧ 0 ≤ projectiveVanishingOrder w J ∧
      (projectiveVanishingOrder w J ≠ 0 ∨ projectiveVanishingOrder w (J - 1728) ≠ 0) ∧ (k = 10 → (3 : ℤ) ∣ projectiveVanishingOrder w D)) :
    24 * ∑ w ∈ S, log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank ℚ K * (23 * ht J + 12 * (log 1728 + log 2) + 444 * log p) := by
  classical
  have hJNonneg : J ≠ 0 := by rw [hIndexJ]; exact div_ne_zero (pow_ne_zero 3 hc₄) hD
  have hJSubNe : J - 1728 ≠ 0 := by rw [hJ1]; exact div_ne_zero (pow_ne_zero 2 hC6) hD
  have hz : y ^ 24 / D ^ (2 * k) ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hD)
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1728 : (1728 : K) ≠ 0 := by norm_num
  set z := y ^ 24 / D ^ (2 * k) with hzDef
  set T := S ∪ valuationSupport z ∪ valuationSupport J ∪ valuationSupport (J - 1728) ∪
    valuationSupport (p : K) with hT
  have hMemT3 : ∀ w, (w ∈ S ∨ projectiveVanishingOrder w z ≠ 0 ∨ projectiveVanishingOrder w J ≠ 0 ∨ projectiveVanishingOrder w (J - 1728) ≠ 0 ∨
      projectiveVanishingOrder w (p : K) ≠ 0) → w ∈ T := by
    intro w h
    simp only [hT, Finset.mem_union, mem_valuationSupport_iff hz, mem_valuationSupport_iff hJNonneg,
      mem_valuationSupport_iff hJSubNe, mem_valuationSupport_iff hp0, ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero w hz,
      valuation_eq_one_iff_vanishingOrder_eq_zero w hJNonneg, valuation_eq_one_iff_vanishingOrder_eq_zero w hJSubNe, valuation_eq_one_iff_vanishingOrder_eq_zero w hp0]
    tauto
  set l : HeightOneSpectrum (𝓞 K) → ℝ := fun w => log (Ideal.absNorm w.asIdeal : ℝ) with hl
  have hLowerBound : ∀ w, 0 ≤ l w := fun w => (log_absNorm_pos2 w).le
  have key : ∀ w ∈ T, 24 * (if w ∈ S then l w else 0) ≤
      8 * (max 0 (projectiveVanishingOrder w J : ℝ) * l w) + 12 * (max 0 (projectiveVanishingOrder w (J - 1728) : ℝ) * l w) +
      (projectiveVanishingOrder w z : ℝ) * l w + 3 * (max 0 (-(projectiveVanishingOrder w J : ℝ)) * l w) +
      144 * ((projectiveVanishingOrder w (p : K) : ℝ) * l w) := by
    intro w _
    have hl' := hLowerBound w
    have hf := hfin w
    have hpn := vanishingOrder_natCast_nonneg w (K := K) hp.ne_zero
    have hMin2 : (3 * min 0 (projectiveVanishingOrder w J) : ℤ) = -3 * max 0 (-projectiveVanishingOrder w J) := by
      rcases le_total 0 (projectiveVanishingOrder w J) with h | h
      · rw [min_eq_left h, max_eq_left (by omega)]; ring
      · rw [min_eq_right h, max_eq_right (by omega)]; ring
    have hbase : (0 : ℝ) ≤ (projectiveVanishingOrder w z : ℝ) + 3 * max 0 (-(projectiveVanishingOrder w J : ℝ)) +
        144 * (projectiveVanishingOrder w (p : K) : ℝ) := by
      have : (0 : ℤ) ≤ projectiveVanishingOrder w z + 3 * max 0 (-projectiveVanishingOrder w J) + 144 * projectiveVanishingOrder w (p : K) := by
        rw [hMin2] at hf; omega
      exact_mod_cast this
    have m1 : (0 : ℝ) ≤ max 0 (projectiveVanishingOrder w J : ℝ) := le_max_left _ _
    have rho_inv_mul_rho : (0 : ℝ) ≤ max 0 (projectiveVanishingOrder w (J - 1728) : ℝ) := le_max_left _ _
    split_ifs with hw
    · obtain ⟨h6, hj0, hNonzero, hAux2⟩ := hS w hw
      obtain ⟨hOrd1728, op⟩ := orders_zero_of_six_mul_order_zero w hp.ne_zero h6
      have hs := min_order_le_order_sub2 w hJNonneg h1728 hJSubNe
      rw [hOrd1728] at hs
      have capRadius : projectiveVanishingOrder w J = 3 * projectiveVanishingOrder w c₄ - projectiveVanishingOrder w D := by
        rw [hIndexJ, projectiveVanishingOrder_div w (pow_ne_zero 3 hc₄) hD, vanishingOrder_pow w hc₄]; push_cast; ring
      have hOrderJSub : projectiveVanishingOrder w (J - 1728) = 2 * projectiveVanishingOrder w c₆ - projectiveVanishingOrder w D := by
        rw [hJ1, projectiveVanishingOrder_div w (pow_ne_zero 2 hC6) hD, vanishingOrder_pow w hC6]; push_cast; ring
      have coreSides : projectiveVanishingOrder w z = 24 * projectiveVanishingOrder w y - 2 * (k : ℤ) * projectiveVanishingOrder w D := by
        rw [hzDef, projectiveVanishingOrder_div w (pow_ne_zero _ hy) (pow_ne_zero _ hD), vanishingOrder_pow w hy,
          vanishingOrder_pow w hD]
        push_cast; ring
      have hZero : 0 ≤ projectiveVanishingOrder w z := by
        rw [op, min_eq_left hj0] at hf; omega
      have hs0 : 0 ≤ projectiveVanishingOrder w (J - 1728) := le_trans (le_min hj0 le_rfl) hs
      have g := weighted_order_sum_ge_twenty_four (k : ℤ) (projectiveVanishingOrder w c₄) (projectiveVanishingOrder w c₆) (projectiveVanishingOrder w D) (projectiveVanishingOrder w y)
        (by rcases hk with h | h <;> simp [h]) (projectiveVanishingOrder w J) (projectiveVanishingOrder w (J - 1728)) (projectiveVanishingOrder w z)
        capRadius hOrderJSub coreSides hj0 hs0 hZero hNonzero (fun h => hAux2 (by exact_mod_cast h))
      have inducedMap : (24 : ℝ) ≤ 8 * (projectiveVanishingOrder w J : ℝ) + 12 * (projectiveVanishingOrder w (J - 1728) : ℝ) +
          (projectiveVanishingOrder w z : ℝ) := by exact_mod_cast g
      have e1 : max 0 (projectiveVanishingOrder w J : ℝ) = projectiveVanishingOrder w J := max_eq_right (by exact_mod_cast hj0)
      have e2 : max 0 (projectiveVanishingOrder w (J - 1728) : ℝ) = projectiveVanishingOrder w (J - 1728) :=
        max_eq_right (by exact_mod_cast hs0)
      have hEstimate12 : max 0 (-(projectiveVanishingOrder w J : ℝ)) = 0 :=
        max_eq_left (by have : (0 : ℝ) ≤ projectiveVanishingOrder w J := by exact_mod_cast hj0
                        linarith)
      have hRelBound : (projectiveVanishingOrder w (p : K) : ℝ) = 0 := by exact_mod_cast op
      rw [e1, e2, hEstimate12, hRelBound]
      nlinarith [mul_le_mul_of_nonneg_right inducedMap hl']
    · nlinarith [mul_nonneg hbase hl', mul_nonneg m1 hl', mul_nonneg rho_inv_mul_rho hl']
  have hsum := Finset.sum_le_sum key
  have hST : S ⊆ T := fun w hw => hMemT3 w (Or.inl hw)
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hST] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hWeightIdentity := sum_pos_order_log_norm_le_height hJNonneg T fun w h => hMemT3 w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero w hJNonneg] at h))))
  have hSumAux19 := sum_pos_order_log_norm_le_height hJSubNe T fun w h => hMemT3 w (Or.inr (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero w hJSubNe] at h)))))
  have coordElem2 := local_height_sum_eq_degree_mul_ht hJNonneg T fun w h => hMemT3 w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero w hJNonneg] at h))))
  have sZ := sum_order_log_norm_eq_embedding_logs hz T fun w h => hMemT3 w (Or.inr (Or.inl
    (by rwa [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero w hz] at h)))
  have sp := sum_order_log_norm_eq_embedding_logs hp0 T fun w h => hMemT3 w (Or.inr (Or.inr (Or.inr (Or.inr
    (by rwa [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero w hp0] at h)))))
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  have hSpanAux : ∑ σ : K →+* ℂ, log ‖σ (p : K)‖ = finrank ℚ K * log p := by
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  have hLogNormSum : ∑ σ : K →+* ℂ, log ‖σ z‖ ≤
      finrank ℚ K * (300 * log p) + 3 * ∑ σ : K →+* ℂ, posLog ‖σ J‖ := by
    have := Finset.sum_le_sum fun (σ : K →+* ℂ) (_ : σ ∈ Finset.univ) =>
      log_le_of_pow_mul_max_bound hp.ne_zero (norm_pos_iff.mpr ((map_ne_zero σ).mpr hz)) (norm_nonneg _)
        (hSup4 σ)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard] at this
    linarith
  have hsub := ht_sub_le J (1728 : K)
  have hHt1728 : ht (1728 : K) = log 1728 := by
    have := logHeight_natCast2 (K := K) 1728 (by norm_num); push_cast at this; exact this
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hSubset4 : finrank ℚ K * ht (J - 1728) ≤ finrank ℚ K * (ht J + log 1728 + log 2) := by
    rw [hHt1728] at hsub; exact mul_le_mul_of_nonneg_left hsub hd.le
  nlinarith [hsum, hWeightIdentity, hSumAux19, coordElem2, sZ, sp, hSpanAux, hLogNormSum, hSubset4]

end Estimates25

section BadPrimes

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Polynomial in
theorem prime_mem_cyclotomic_different {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L] :
    (p : 𝓞 L) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hζ := IsCyclotomicExtension.zeta_spec p F L
  set z : 𝓞 L := ⟨IsCyclotomicExtension.zeta p F L, hζ.isIntegral hp⟩
  have hLevel : algebraMap (𝓞 L) L z = IsCyclotomicExtension.zeta p F L := rfl
  have hFAux6 : z ^ p = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow, hLevel, map_one]
    exact hζ.pow_eq_one
  have hint : IsIntegral (𝓞 F) z := IsIntegralClosure.isIntegral (𝓞 F) L z
  have hdvd : minpoly (𝓞 F) z ∣ X ^ p - 1 :=
    minpoly.isIntegrallyClosed_dvd hint (by simp [hFAux6])
  obtain ⟨g, hg⟩ := hdvd
  have hmem : aeval z (derivative (minpoly (𝓞 F) z)) ∈ differentIdeal (𝓞 F) (𝓞 L) :=
    aeval_derivative_mem_differentIdeal (𝓞 F) F L z
      (by rw [hLevel]; exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  have hDerivative := congrArg (fun q => aeval z (derivative q)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero] at hDerivative
  have h1 : (p : 𝓞 L) * z ^ (p - 1) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
    have : aeval z (C (p : 𝓞 F) * X ^ (p - 1)) = (p : 𝓞 L) * z ^ (p - 1) := by simp
    rw [← this, map_mul, hDerivative]
    exact Ideal.mul_mem_right _ _ hmem
  have h2 : (p : 𝓞 L) = (p : 𝓞 L) * z ^ (p - 1) * z := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, hFAux6, mul_one]
  rw [h2]
  exact Ideal.mul_mem_right _ _ h1

open Polynomial in
theorem cyclotomic_ramificationIdx_eq_one {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} F L] (v : HeightOneSpectrum (𝓞 F)) (hWitness : (p : 𝓞 F) ∉ v.asIdeal)
    {P : Ideal (𝓞 L)} (hP : P ∈ v.asIdeal.primesOver (𝓞 L)) : P.ramificationIdx (𝓞 F) = 1 := by
  have : P.IsPrime := hP.1
  have : P.LiesOver v.asIdeal := hP.2
  have hpos := Ideal.ramificationIdx_pos P (𝓞 F)
  have hIdealDvd : P ^ P.ramificationIdx (𝓞 F) ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    exact Finset.dvd_prod_of_mem _ (by simpa using hP)
  by_contra hNonzero
  have h2 : 1 ≤ P.ramificationIdx (𝓞 F) - 1 := by omega
  have hd := pow_sub_one_dvd_differentIdeal_aux (𝓞 F) F L P hpos.ne' v.ne_bot hIdealDvd
  have hle : differentIdeal (𝓞 F) (𝓞 L) ≤ P :=
    Ideal.le_of_dvd ((pow_one P ▸ pow_dvd_pow P h2).trans hd)
  have hpP : (p : 𝓞 L) ∈ P := hle prime_mem_cyclotomic_different
  apply hWitness
  rw [Ideal.mem_of_liesOver P v.asIdeal]
  simpa using hpP

theorem cyclotomic_sum_log_norm_primesAbove {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L]
    (v : HeightOneSpectrum (𝓞 F)) (hWitness : v.valuation F (p : F) = 1) :
    ∑ w ∈ primesAbove L {v}, Real.log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hv' : (p : 𝓞 F) ∉ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_eq_one_iff,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
    simpa using hWitness
  have hMapEq12 : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) = ∏ w ∈ primesAbove L {v}, w.asIdeal := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    symm
    apply Finset.prod_nbij (fun w => w.asIdeal)
    · intro w hw
      obtain ⟨v', hv'', h⟩ := mem_primesAbove_iff.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      have hw' : w.asIdeal ∈ v'.asIdeal.primesOver (𝓞 L) := ⟨w.isPrime, ⟨h.symm⟩⟩
      exact Set.mem_toFinset.mpr hw'
    · intro a _ b _ h
      exact HeightOneSpectrum.ext h
    · intro P hP
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      refine ⟨⟨P, hP'.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP'⟩, ?_, rfl⟩
      exact mem_primesAbove_iff.mpr ⟨v, Finset.mem_singleton_self v, hP'.2.over.symm⟩
    · intro w hw
      obtain ⟨v', hv'', h⟩ := mem_primesAbove_iff.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      rw [cyclotomic_ramificationIdx_eq_one v' hv' ⟨w.isPrime, ⟨h.symm⟩⟩, pow_one]
  have hnorm : Ideal.absNorm v.asIdeal ^ finrank F L =
      ∏ w ∈ primesAbove L {v}, Ideal.absNorm w.asIdeal := by
    rw [← map_prod, ← hMapEq12, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hpos : ∀ w ∈ primesAbove L {v}, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have hAbsNormLe2 : (Ideal.absNorm v.asIdeal : ℝ) ^ finrank F L =
      ∏ w ∈ primesAbove L {v}, (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast hnorm
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow, hAbsNormLe2]


theorem vanishingOrder_algebraMap_eq_ramIdx_mul (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) {x : F} (hx : x ≠ 0) :
    projectiveVanishingOrder w (algebraMap F L x) = (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * projectiveVanishingOrder v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have e := HeightOneSpectrum.valuation_liesOver L v w x
  rw [valuation_eq_exp_neg_vanishingOrder v hx, valuation_eq_exp_neg_vanishingOrder w ((map_ne_zero _).mpr hx), ← WithZero.exp_nsmul,
    WithZero.exp_inj, nsmul_eq_mul] at e
  linarith

omit [NumberField F] in
theorem ramificationIdx_ne_zero_of_comap (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot

omit [NumberField F] in
theorem sum_primesAbove_eq_sum_fibers (S : Finset (HeightOneSpectrum (𝓞 F)))
    (f : HeightOneSpectrum (𝓞 L) → ℝ) :
    ∑ w ∈ primesAbove L S, f w = ∑ v ∈ S, ∑ w ∈ primesAbove L {v}, f w := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, mem_primesAbove_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨v, hWitness, h⟩; exact ⟨v, hWitness, v, rfl, h⟩
    · rintro ⟨v, hWitness, v', rfl, h⟩; exact ⟨v', hWitness, h⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro w ha hb
    simp only [mem_primesAbove_iff, Finset.mem_singleton, exists_eq_left] at ha hb
    exact hab (HeightOneSpectrum.ext (ha.symm.trans hb))

end BadPrimes

end ArithmeticResults.CyclotomicHeightBounds
