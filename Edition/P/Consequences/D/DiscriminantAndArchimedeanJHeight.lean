/- Reading edition
Combines finite-place discriminant estimates with an archimedean comparison for j and
j/1728, cancelling the contribution of 1728 via the product formula.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

public section

namespace ArithmeticResults

open IsDedekindDomain NumberField Real Module Height StatementData

variable {F : Type} [Field F] [NumberField F]

section Local

variable (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_eq_exp_neg_order {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-projectiveVanishingOrder v x) := by
  rw [projectiveVanishingOrder, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma projective_vanishing_order_mul2 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder v (x * y) = projectiveVanishingOrder v x + projectiveVanishingOrder v y := by
  simp only [projectiveVanishingOrder, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma projective_vanishing_order_pow (x : F) (k : ℕ) : projectiveVanishingOrder v (x ^ k) = k * projectiveVanishingOrder v x := by
  simp only [projectiveVanishingOrder, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma projectiveVanishingOrder_inv (x : F) : projectiveVanishingOrder v x⁻¹ = -projectiveVanishingOrder v x := by
  simp only [projectiveVanishingOrder, map_inv₀, WithZero.log_inv]

private lemma order_zero_of_valuation_eq_one2 {x : F} (hx : x ≠ 0) (h : v.valuation F x = 1) : projectiveVanishingOrder v x = 0 := by
  rw [valuation_eq_exp_neg_order v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero] at h
  exact h

private lemma min_order_le_order_sub {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) :
    min (projectiveVanishingOrder v a) (projectiveVanishingOrder v b) ≤ projectiveVanishingOrder v (a - b) := by
  have h := Valuation.map_sub (v.valuation F) a b
  rw [valuation_eq_exp_neg_order v hab, valuation_eq_exp_neg_order v ha, valuation_eq_exp_neg_order v hb] at h
  rcases le_total (-projectiveVanishingOrder v a) (-projectiveVanishingOrder v b) with h' | h'
  · rw [max_eq_right (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega
  · rw [max_eq_left (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega

private lemma order_j_inv_div_1728 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hcFourNeZero : W.c₄ ≠ 0) :
    projectiveVanishingOrder v (jInv2 W / 1728) = 3 * projectiveVanishingOrder v W.c₄ - projectiveVanishingOrder v W.Δ - projectiveVanishingOrder v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have e : jInv2 W / 1728 = W.c₄ ^ 3 * (W.Δ⁻¹ * (1728 : F)⁻¹) := by
    rw [jInv2]
    ring
  rw [e, projective_vanishing_order_mul2 v (pow_ne_zero 3 hcFourNeZero) (mul_ne_zero (inv_ne_zero hΔ) (inv_ne_zero h1728)),
    projective_vanishing_order_mul2 v (inv_ne_zero hΔ) (inv_ne_zero h1728), projective_vanishing_order_pow, projectiveVanishingOrder_inv, projectiveVanishingOrder_inv]
  push_cast
  ring

private lemma minDiscOrd_add_1728_order_le {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hcFourNeZero : W.c₄ ≠ 0)
    (hcSixNeZero : W.c₆ ≠ 0) :
    (minDiscOrd2 v W : ℤ) + projectiveVanishingOrder v (1728 : F) ≤
      max 0 (-projectiveVanishingOrder v (jInv2 W / 1728)) + localCommonOrder v W := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
  have h6 : min (projectiveVanishingOrder v (W.c₄ ^ 3)) (projectiveVanishingOrder v (1728 * W.Δ)) ≤ projectiveVanishingOrder v (W.c₆ ^ 2) := by
    rw [hrel]
    exact min_order_le_order_sub v (pow_ne_zero 3 hcFourNeZero) (mul_ne_zero h1728 hΔ)
      (hrel ▸ pow_ne_zero 2 hcSixNeZero)
  rw [projective_vanishing_order_pow, projective_vanishing_order_pow, projective_vanishing_order_mul2 v h1728 hΔ] at h6
  rw [order_j_inv_div_1728 v hΔ hcFourNeZero]
  simp only [localCommonOrder, adjustedC4Order, adjustedC6Order, localScaleOrder]
  push_cast at h6 ⊢
  omega

end Local

section Finite

private lemma log_ideal_absNorm_pos (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma to_nnreal_exp_eq_zpow {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma finitePlace_eq_absNorm_pow_neg_order (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    FinitePlace.mk v y = (Ideal.absNorm v.asIdeal : ℝ) ^ (-projectiveVanishingOrder v y) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', valuation_eq_exp_neg_order v hy, to_nnreal_exp_eq_zpow]
  push_cast
  rfl

private lemma log_finitePlace_eq_neg_order_mul (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    log (FinitePlace.mk v y) = -(projectiveVanishingOrder v y : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finitePlace_eq_absNorm_pow_neg_order v hy, Real.log_zpow]
  push_cast
  ring

private lemma pos_log_finite_place_eq_max_neg_order_mul (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    posLog (FinitePlace.mk v y) =
      ((max 0 (-projectiveVanishingOrder v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [posLog, log_finitePlace_eq_neg_order_mul v hy]
  have hL := log_ideal_absNorm_pos v
  rcases le_total 0 (-projectiveVanishingOrder v y) with h | h
  · rw [max_eq_right h, max_eq_right]
    · push_cast
      ring
    · have : (0 : ℝ) ≤ -(projectiveVanishingOrder v y : ℝ) := by exact_mod_cast h
      nlinarith
  · rw [max_eq_left h, max_eq_left]
    · simp
    · have : -(projectiveVanishingOrder v y : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith

private lemma finite_support_posLog_finitePlace (y : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace F ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 F) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v hWitness ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at hWitness ⊢
  intro h1
  exact hWitness (by rw [h1, Real.posLog_one])

private lemma finite_valuation_ne_one5 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((finite_support_posLog_finitePlace y).union (finite_support_posLog_finitePlace y⁻¹)).subset fun v hWitness ↦ ?_
  have hv' : projectiveVanishingOrder v y ≠ 0 := by
    intro h
    apply hWitness
    rw [valuation_eq_exp_neg_order v hy, h, neg_zero, WithZero.exp_zero]
  have hL := log_ideal_absNorm_pos v
  simp only [Set.mem_union, Function.mem_support]
  rw [pos_log_finite_place_eq_max_neg_order_mul v hy, pos_log_finite_place_eq_max_neg_order_mul v (inv_ne_zero hy), projectiveVanishingOrder_inv]
  rcases lt_or_gt_of_ne hv' with h | h
  · left
    have : (0 : ℝ) < ((max 0 (-projectiveVanishingOrder v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity
  · right
    have : (0 : ℝ) < ((max 0 (- -projectiveVanishingOrder v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity

private lemma finite_nonintegral_places2 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt2 v y 0}.Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [DivAt2, hy]
  refine (finite_valuation_ne_one5 hy).subset fun v hWitness h ↦ hWitness ?_
  simp [DivAt2, h]

private lemma minDiscOrd_zero_of_integral_unit_disc {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hW : IntegralAt2 v W) (hΔ : v.valuation F W.Δ = 1) : minDiscOrd2 v W = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hW⟩, ?_⟩)
  simp only [DivAt2, hΔ, zero_add, Nat.cast_one]
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private def exceptionalInvariantPlaces (W : WeierstrassCurve F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | ¬ IntegralAt2 v W} ∪ {v | v.valuation F W.Δ ≠ 1} ∪ {v | v.valuation F W.c₄ ≠ 1} ∪
    {v | v.valuation F W.c₆ ≠ 1} ∪ {v | v.valuation F (1728 : F) ≠ 1}

private lemma finite_exceptionalInvariantPlaces {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hcFourNeZero : W.c₄ ≠ 0)
    (hcSixNeZero : W.c₆ ≠ 0) : (exceptionalInvariantPlaces W).Finite := by
  refine ((((?_ : Set.Finite _).union (finite_valuation_ne_one5 hΔ)).union
    (finite_valuation_ne_one5 hcFourNeZero)).union (finite_valuation_ne_one5 hcSixNeZero)).union
    (finite_valuation_ne_one5 (by norm_num))
  refine ((((finite_nonintegral_places2 W.a₁).union (finite_nonintegral_places2 W.a₂)).union
    (finite_nonintegral_places2 W.a₃)).union ((finite_nonintegral_places2 W.a₄).union
    (finite_nonintegral_places2 W.a₆))).subset fun v hWitness ↦ ?_
  simp only [Set.mem_ofPred_eq, IntegralAt2, not_and_or] at hWitness
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

private lemma orders_zero_off_exceptional_places {W : WeierstrassCurve F} {v : HeightOneSpectrum (𝓞 F)}
    (hΔ : W.Δ ≠ 0) (hcFourNeZero : W.c₄ ≠ 0) (hcSixNeZero : W.c₆ ≠ 0) (hWitness : v ∉ exceptionalInvariantPlaces W) :
    minDiscOrd2 v W = 0 ∧ projectiveVanishingOrder v (1728 : F) = 0 ∧ localCommonOrder v W = 0 := by
  simp only [exceptionalInvariantPlaces, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hWitness
  obtain ⟨⟨⟨⟨hW, hValDelta⟩, hFourth2⟩, hvSix⟩, hVal1728⟩ := hWitness
  have hn := minDiscOrd_zero_of_integral_unit_disc hW hValDelta
  have h1728 := order_zero_of_valuation_eq_one2 v (by norm_num) hVal1728
  have hOrderDelta := order_zero_of_valuation_eq_one2 v hΔ hValDelta
  have hFourAux2 := order_zero_of_valuation_eq_one2 v hcFourNeZero hFourth2
  have hSixEstimate := order_zero_of_valuation_eq_one2 v hcSixNeZero hvSix
  refine ⟨hn, h1728, ?_⟩
  simp only [localCommonOrder, adjustedC4Order, adjustedC6Order, localScaleOrder, hn, h1728, hOrderDelta, hFourAux2, hSixEstimate]
  norm_num

private lemma weighted_order_sum_1728 :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (projectiveVanishingOrder v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hProdBound := FinitePlace.prod_eq_inv_abs_norm h1728
  have hnorm : Algebra.norm ℚ (1728 : F) = 1728 ^ finrank ℚ F := by
    rw [show (1728 : F) = algebraMap ℚ F 1728 by norm_num, Algebra.norm_algebraMap]
  rw [hnorm] at hProdBound
  have hlog := congrArg Real.log hProdBound
  rw [Real.log_finprod (f := fun w : FinitePlace F ↦ w (1728 : F))
    fun w ↦ FinitePlace.pos_iff.2 h1728] at hlog
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk v (1728 : F)) =
      ∑ᶠ w : FinitePlace F, log (w (1728 : F)) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log (w (1728 : F)))
  rw [← h1] at hlog
  have h2 : ∀ v : HeightOneSpectrum (𝓞 F), (projectiveVanishingOrder v (1728 : F) : ℝ) *
      log (Ideal.absNorm v.asIdeal) = -log (FinitePlace.mk v (1728 : F)) := by
    intro v
    rw [log_finitePlace_eq_neg_order_mul v h1728]
    ring
  simp_rw [h2]
  rw [finsum_neg_distrib, hlog]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_inv, Real.log_pow]
  ring

end Finite

private lemma sum_embeddings_eq_sum_infinitePlaces (f : ℝ → ℝ) (y : F) :
    ∑ σ : F →+* ℂ, f ‖σ y‖ = ∑ w : InfinitePlace F, (w.mult : ℝ) * f (w y) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun φ ↦ InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ f (w y)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  obtain rfl := (Finset.mem_filter.1 hφ).2
  rfl

private lemma archimedean_j_sum_le_normalized (W : WeierstrassCurve F) :
    ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv2 W)‖) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w (jInv2 W / 1728)) +
        finrank ℚ F * log 1728 := by
  rw [← sum_embeddings_eq_sum_infinitePlaces (fun t ↦ posLog t)]
  have h : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv2 W)‖) ≤ log 1728 + posLog ‖σ (jInv2 W / 1728)‖ := by
    intro σ
    have e : jInv2 W = 1728 * (jInv2 W / 1728) := by
      rw [mul_div_cancel₀ _ (by norm_num)]
    rw [← Real.posLog_eq_log_max_one (norm_nonneg _), e, map_mul, norm_mul, map_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (1728 : F) ≠ 0)]
    calc posLog (‖(1728 : ℂ)‖ * ‖σ (jInv2 W / 1728)‖)
        ≤ posLog ‖(1728 : ℂ)‖ + posLog ‖σ (jInv2 W / 1728)‖ := Real.posLog_mul
      _ = log 1728 + posLog ‖σ (jInv2 W / 1728)‖ := by
        rw [Real.posLog_eq_log (by norm_num)]
        norm_num
  calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv2 W)‖)
      ≤ ∑ σ : F →+* ℂ, (log 1728 + posLog ‖σ (jInv2 W / 1728)‖) := Finset.sum_le_sum fun σ _ ↦ h σ
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
        nsmul_eq_mul]
      ring

theorem disc_and_archimedean_j_height_bound : DiscriminantJLocalCorrectionBound := by
  intro F _ _ W hΔ hcFourNeZero hcSixNeZero
  set x := jInv2 W / 1728 with hx
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hS := finite_exceptionalInvariantPlaces hΔ hcFourNeZero hcSixNeZero
  have hsub : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v, v ∉ exceptionalInvariantPlaces W → f v = 0) →
      (Function.support f).Finite := fun f hf ↦
    hS.subset fun v hWitness ↦ by_contra fun h ↦ hWitness (hf v h)
  have combined_bound3 :
      (Function.support fun v ↦ (minDiscOrd2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v hWitness ↦ by simp [(orders_zero_off_exceptional_places hΔ hcFourNeZero hcSixNeZero hWitness).1]
  have hSupportFinite :
      (Function.support fun v ↦ (projectiveVanishingOrder v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v hWitness ↦ by simp [(orders_zero_off_exceptional_places hΔ hcFourNeZero hcSixNeZero hWitness).2.1]
  have hWSupportFinite :
      (Function.support fun v ↦ (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v hWitness ↦ by simp [(orders_zero_off_exceptional_places hΔ hcFourNeZero hcSixNeZero hWitness).2.2]
  have finite_dimensional_over_first_coord := finite_support_posLog_finitePlace x
  have hloc : ∀ v, (minDiscOrd2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (projectiveVanishingOrder v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      posLog (FinitePlace.mk v x) + (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    have hx0 : x ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero 3 hcFourNeZero) hΔ) (by norm_num)
    rw [pos_log_finite_place_eq_max_neg_order_mul v hx0]
    have h := minDiscOrd_add_1728_order_le v hΔ hcFourNeZero hcSixNeZero
    have hvProp := log_ideal_absNorm_pos v
    have h' : (minDiscOrd2 v W : ℝ) + (projectiveVanishingOrder v (1728 : F) : ℝ) ≤
        ((max 0 (-projectiveVanishingOrder v x) : ℤ) : ℝ) + (localCommonOrder v W : ℝ) := by
      exact_mod_cast h
    have key := mul_le_mul_of_nonneg_right h' hvProp.le
    linarith [key]
  have hfin : ∑ᶠ v, (minDiscOrd2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ v, (projectiveVanishingOrder v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ᶠ v, posLog (FinitePlace.mk v x) +
        ∑ᶠ v, (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    rw [← finsum_add_distrib combined_bound3 hSupportFinite, ← finsum_add_distrib finite_dimensional_over_first_coord hWSupportFinite]
    exact finsum_le_finsum (combined_bound3.union hSupportFinite |>.subset (Function.support_add _ _))
      (finite_dimensional_over_first_coord.union hWSupportFinite |>.subset (Function.support_add _ _)) hloc
  have h1728 : ∑ᶠ v, (projectiveVanishingOrder v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 :=
    weighted_order_sum_1728
  have hHeight : logHeight₁ x = ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w x) +
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), posLog (FinitePlace.mk v x) := by
    rw [NumberField.logHeight₁_eq]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w ↦ posLog (w x))).symm
  have hSup4 := archimedean_j_sum_le_normalized W
  rw [← hx] at hSup4
  unfold naiveCurveHeight2 logMinDisc2 ht
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [hHeight]
  linarith

end ArithmeticResults
