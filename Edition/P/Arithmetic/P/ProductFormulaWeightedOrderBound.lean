/- Reading edition
Combines the logarithmic product formula with local order and complex embedding estimates
to bound the normalized weighted sum by 3 ht(j) + 444 log p.
-/

module
public import P.Arithmetic.L.LocalWeightsAndRadicalReduction

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module

namespace WeightedOrderHeightBound

variable {L : Type} [Field L] [NumberField L]

lemma log_abs_norm_nonneg6 (w : HeightOneSpectrum (𝓞 L)) : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
  log_natCast_nonneg _

lemma log_finite_place_eq_neg_order_mul_log_norm (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    log (FinitePlace.mk w x) = -(projectiveVanishingOrder w x : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
  have hWitness : w.valuation L x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hWitness]
  push_cast
  rw [Real.log_zpow]
  have key : ∀ (y : WithZero (Multiplicative ℤ)) (hy : y ≠ 0), Multiplicative.toAdd (WithZero.unzero hy) = WithZero.log y := by
    intro y hy
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd rfl hy
    | coe n => rfl
  rw [key, projectiveVanishingOrder]
  push_cast
  ring

lemma posLog_place_eq_neg_min_order_mul (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    posLog (FinitePlace.mk w x) = -(min 0 (projectiveVanishingOrder w x) : ℤ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  simp only [posLog_def, Pi.sup_apply, Pi.zero_apply]
  rw [log_finite_place_eq_neg_order_mul_log_norm w hx]
  have h := log_abs_norm_nonneg6 w
  rcases le_total 0 (projectiveVanishingOrder w x) with h0 | h0
  · rw [min_eq_left h0]; simp only [Int.cast_zero, neg_zero, zero_mul]
    exact max_eq_left (by nlinarith [(by exact_mod_cast h0 : (0:ℝ) ≤ projectiveVanishingOrder w x)])
  · rw [min_eq_right h0]; exact max_eq_right (by nlinarith [(by exact_mod_cast h0 : (projectiveVanishingOrder w x : ℝ) ≤ 0)])

lemma log_product_formula4 {x : L} (hx : x ≠ 0) :
    ∑ v : InfinitePlace L, v.mult * log (v x) + ∑ᶠ v : FinitePlace L, log (v x) = 0 := by
  have hpos : ∀ v : FinitePlace L, v x ≠ 0 := fun v => (FinitePlace.pos_iff.mpr hx).ne'
  have hfin : (Function.mulSupport fun v : FinitePlace L => v x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun v : FinitePlace L => log (v x)) ⊆ hfin.toFinset := by
    intro v hWitness
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hWitness (by simp [h1])
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp), Real.log_mul, Real.log_prod,
    Real.log_prod, Real.log_one] at h
  · rw [finsum_eq_sum_of_support_subset _ hsub, ← h]
    simp [Real.log_pow]
  all_goals simp [Finset.prod_ne_zero_iff, hpos, hx]

lemma finite_support_log_finite_place3 {x : L} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace L => log (v x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun v hWitness => ?_
  rw [Function.mem_mulSupport]
  intro h1
  exact hWitness (by simp [h1])

lemma finite_support_posLog_place (x : L) :
    (Function.support fun v : FinitePlace L => posLog (v x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun v hWitness => ?_
  rw [Function.mem_mulSupport]
  intro h1
  exact hWitness (by simp [h1])

lemma weight_mul_log_norm_le_of_order_bound {φ j : L} {p : ℕ} (hφ : φ ≠ 0) (hp : (p : L) ≠ 0) {g : HeightOneSpectrum (𝓞 L) → ℕ}
    (hg : ∀ w, 3 * min 0 (projectiveVanishingOrder w j) - 144 * projectiveVanishingOrder w (p : L) + g w ≤
        projectiveVanishingOrder w φ) (v : FinitePlace L) :
    (g (FinitePlace.maximalIdeal v) : ℝ) * log (Ideal.absNorm (FinitePlace.maximalIdeal v).asIdeal : ℝ) ≤
      -log (v φ) + 3 * posLog (v j) - 144 * log (v p) := by
  set w := FinitePlace.maximalIdeal v
  have hWitness : FinitePlace.mk w = v := FinitePlace.mk_maximalIdeal v
  rw [← hWitness, log_finite_place_eq_neg_order_mul_log_norm w hφ, log_finite_place_eq_neg_order_mul_log_norm w hp,
      posLog_place_eq_neg_min_order_mul w j]
  have hN := log_abs_norm_nonneg6 w
  have h' : ((3 * min 0 (projectiveVanishingOrder w j) - 144 * projectiveVanishingOrder w (p : L) + g w : ℤ) :
      ℝ) ≤ projectiveVanishingOrder w φ := by
    exact_mod_cast hg w
  have h'' := mul_le_mul_of_nonneg_right h' hN
  push_cast at h'' ⊢
  linarith

omit [NumberField L] in
lemma infinite_place_nat_cast5 (v : InfinitePlace L) (p : ℕ) : v (p : L) = p := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField L] in
lemma log_infinite_place_le_of_embedding_bound {φ j : L} {p : ℕ} (hφ : φ ≠ 0) (hp : 1 ≤ p)
    (h : ∀ σ : L →+* ℂ, ‖σ φ‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ j‖ ^ 3) (v : InfinitePlace L) :
    log (v φ) ≤ 300 * log p + 3 * posLog (v j) := by
  have hb := h v.embedding
  rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at hb
  have hpos : 0 < v φ := InfinitePlace.pos_iff.mpr hφ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  calc log (v φ) ≤ log ((p : ℝ) ^ 300 * max 1 (v j) ^ 3) := log_le_log hpos hb
    _ = 300 * log p + 3 * posLog (v j) := by
        rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
          posLog_eq_log_max_one (by positivity)]
        push_cast
        ring

end WeightedOrderHeightBound

open WeightedOrderHeightBound in
theorem weighted_order_height_bound : WeightedOrderHeightBound := by
  intro L _ _ φ j p g hφ hp hg hσ
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hn, ← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := L))]
  simp only [FinitePlace.equivHeightOneSpectrum_apply]
  have hle := weight_mul_log_norm_le_of_order_bound hφ hp0 hg
  have hFiniteBound2 : (Function.support fun v : FinitePlace L =>
      -log (v φ) + 3 * posLog (v j) - 144 * log (v p)).Finite := by
    refine (((finite_support_log_finite_place3 hφ).union (finite_support_posLog_place j)).union
      (finite_support_log_finite_place3 hp0)).subset fun v hWitness => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hWitness (by dsimp only; rw [hc.1.1, hc.1.2, hc.2]; ring)
  have hsub : (Function.support fun v : FinitePlace L => (g (FinitePlace.maximalIdeal v) : ℝ) *
      log (Ideal.absNorm (FinitePlace.maximalIdeal v).asIdeal : ℝ)) ⊆
      Function.support fun v : FinitePlace L => -log (v φ) + 3 * posLog (v j) - 144 * log (v p) := by
    intro v hWitness hR
    apply hWitness
    have h0 := hle v
    dsimp only at hR ⊢
    rw [hR] at h0
    exact le_antisymm h0 (mul_nonneg (Nat.cast_nonneg _) (log_abs_norm_nonneg6 _))
  have hsum := finsum_le_finsum (hFiniteBound2.subset hsub) hFiniteBound2 hle
  rw [finsum_sub_distrib, finsum_add_distrib, finsum_neg_distrib, ← mul_finsum, ← mul_finsum] at hsum
  · have hPeriodic10 := log_product_formula4 hφ
    have pp := log_product_formula4 hp0
    have hH := NumberField.logHeight₁_eq j
    have hinf : ∑ v : InfinitePlace L, (v.mult : ℝ) * log (v φ) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * (300 * log p + 3 * posLog (v j)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (log_infinite_place_le_of_embedding_bound hφ hp hσ v) (Nat.cast_nonneg _)
    have hMult : ∑ v : InfinitePlace L, (v.mult : ℝ) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hpp : ∑ v : InfinitePlace L, (v.mult : ℝ) * log (v (p : L)) = finrank ℚ L * log p := by
      simp only [infinite_place_nat_cast5, ← Finset.sum_mul, hMult]
    have hPointwise : ∀ v : InfinitePlace L, (v.mult : ℝ) * (300 * log p + 3 * posLog (v j)) =
        300 * log p * v.mult + 3 * (v.mult * posLog (v j)) := fun v => by ring
    have hsplit : ∑ v : InfinitePlace L, (v.mult : ℝ) * (300 * log p + 3 * posLog (v j)) =
        300 * log p * finrank ℚ L + 3 * ∑ v : InfinitePlace L, (v.mult : ℝ) * posLog (v j) := by
      simp only [hPointwise, Finset.sum_add_distrib, ← Finset.mul_sum, hMult]
    have hHeight : ht j * finrank ℚ L = Height.logHeight₁ j := by
      rw [ht]
      field_simp
    have key : (3 * ht j + 444 * log p) * finrank ℚ L =
        3 * Height.logHeight₁ j + 444 * (finrank ℚ L * log p) := by
      rw [← hHeight]
      ring
    rw [key]
    linarith
  all_goals
    refine Set.Finite.subset (((finite_support_log_finite_place3 hφ).union (finite_support_posLog_place j)).union
      (finite_support_log_finite_place3 hp0)) fun v hWitness => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hWitness (by simp [hc])

end ArithmeticCore.ExtendedVars.RationalPlaces
