/- Reading edition
Bounds the block minimum Gram quadratic form via per-fiber L1 norms and deduces explicit
Gram norm and distance estimates for chain, full, target, and scaled weights.
-/

import P.ExplicitBounds.C.ChainIndexWeightsAndShears

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

section Graded2
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
private theorem abs_blockMinGram_le {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |blockMinGram σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (min_le_left _ _).trans_lt x.2.isLt
  unfold blockMinGram
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm) hκ
  · simp

private theorem gramForm_self_le_sum_sq (S : PrimeFrameData d n) (v : σ × Fin n → ℝ) :
    TowerApproximation2.blockGramForm S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  calc TowerApproximation2.blockGramForm S v v = ∑ x, ∑ y, v x * blockMinGram σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        gcongr with x _ y _
        calc v x * blockMinGram σ n S.κ x y * v y ≤ |v x| * |blockMinGram σ n S.κ x y| * |v y| := by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| := by
              gcongr; exact abs_blockMinGram_le S.hKNonneg7 x y
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        simp_rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

private theorem gramDist_le_of_fiber_l1_bound (S : PrimeFrameData d n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : TowerApproximation2.coefficientDistance S a b ≤ c := by
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 := by
    gcongr with α; exact hB α
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg n.cast_nonneg S.hKNonneg7
  rw [TowerApproximation2.coefficientDistance, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt ((gramForm_self_le_sum_sq S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))

end Graded2

section Weights
variable {n : ℕ}

private theorem sum_ite_eq_nat_le {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  exact mul_le_of_le_one_left hc (by exact_mod_cast h1)

private theorem sum_le_add_dim_of_ite_bound {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := by gcongr with j; exact hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sum_ite_eq_nat_le hc o

private theorem stepProfile_le_ite_add_one (o i : ℕ) (j : Fin n) :
    (depthWeight o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold depthWeight
  split_ifs <;> simp

private theorem sum_stepProfile_le_add_dim (o i : ℕ) : ∑ j : Fin n, (depthWeight o i j : ℝ) ≤ i + n :=
  sum_le_add_dim_of_ite_bound i.cast_nonneg o _ (stepProfile_le_ite_add_one o i)

end Weights

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem sum_bool_ite_sq {β : Type} [Fintype β] (M : ℝ) :
    ∑ x : β × Bool, (if x.2 then M else 0) ^ 2 = Fintype.card β * M ^ 2 := by
  simp [Fintype.sum_prod_type]

private theorem pow_thirteen_add_linear_le (h : K.NumericalBounds3) :
    (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h1 := h.hundred_mul_q_pow_le_real (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h1
  linarith [h.one_le_q_real]

omit [Fintype ι] [DecidableEq ι] in
private theorem wt_le_indicator_depth {s t : SignedDigitExpansion dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : SignedDigitExpansion dep)
    (b : Bool) (j : Fin n) :
    (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.SignedDigitExpansion.depth3 β then 1 else 0 := by
  unfold G.wt
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem gramDist_chainWeight_fullWeight_le (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) :
    TowerApproximation2.coefficientDistance K.level (baseWeight2 K dep τ) (stepWeight K dep τ) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lambdaScale := by
  have hc : (Fintype.card (SignedDigitExpansion dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.cardLe
  refine gramDist_le_of_fiber_l1_bound K.level _ _
    (Sum.elim (fun _ => 0) fun x : IsPlaneNorm dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := h.lambda_pos; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [baseWeight2, stepWeight]
    · calc ∑ j, |(baseWeight2 K dep τ (.inr (β, false), j) : ℝ) -
              stepWeight K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) := by
              gcongr with j
              simpa [baseWeight2, stepWeight] using stepProfile_le_ite_add_one (n := n) (G.SignedDigitExpansion.depth3 β) 0 j
        _ = _ := by simp
    · simp [baseWeight2, stepWeight]
  · have hsum : ∑ α : ExtendedFrameIndex K dep,
        (Sum.elim (fun _ => (0 : ℝ)) (fun x : IsPlaneNorm dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (SignedDigitExpansion dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lambdaScale ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (SignedDigitExpansion dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lambdaScale ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) := by
          refine mul_le_mul h.n_mul_kappa_le ?_ (by positivity) (by positivity)
          have := h.n_le_q_real
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lambdaScale) ^ 2 := by nlinarith [h4]

theorem stepScale_mul_gramNorm_chainWeight_le (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) :
    K.chainSpacing * TowerApproximation2.coefficientDistance K.level (baseWeight2 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 *
        K.lambdaScale * K.J / 2 := by
  have hc : (Fintype.card (SignedDigitExpansion dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.cardLe
  have hM := pow_thirteen_add_linear_le h
  have hPowThirteenAddOneLe : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [h.one_le_q_pow_real 13]
  have hgd : TowerApproximation2.coefficientDistance K.level (baseWeight2 K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lambdaScale
      / 2 := by
    refine gramDist_le_of_fiber_l1_bound K.level _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
      (by have := h.lambda_pos; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
        calc ∑ j, |(baseWeight2 K dep τ (.inl (β, i), j) : ℝ) - (0 : ℝ≥0)|
              ≤ ∑ j : Fin n, (depthWeight (G.SignedDigitExpansion.depth3 β) ((i : ℕ) + 1) j : ℝ) := by
                gcongr with j
                rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [baseWeight2, chainWeight]
                split_ifs <;> simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := sum_stepProfile_le_add_dim _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [h.n_le_q_real]
      · simp [baseWeight2]
    · have hsum : ∑ α : ExtendedFrameIndex K dep,
          (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : IsPlaneNorm dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (SignedDigitExpansion dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod]
      rw [hsum]
      have hPowFortyOneMulSqNonneg : 0 ≤ (K.Q : ℝ) ^ 41 * K.lambdaScale ^ 2 := by positivity
      calc n * K.level.κ * (Fintype.card (SignedDigitExpansion dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lambdaScale ^ 2) *
              (K.Q * (2 * (K.Q : ℝ) ^ 13) * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
            refine mul_le_mul h.n_mul_kappa_le ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lambdaScale / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 h.hundred_le_q_real) hPowFortyOneMulSqNonneg]
  calc K.chainSpacing * TowerApproximation2.coefficientDistance K.level (baseWeight2 K dep τ) 0
      ≤ K.chainSpacing * ((K.Q : ℝ) ^ 21 * K.lambdaScale / 2) := by
        gcongr; exact h.chain_spacing_pos.le
    _ = (K.Q : ℝ) ^ 13 * K.chainSpacing * ((K.Q : ℝ) ^ 8 * K.lambdaScale / 2) := by ring
    _ = _ := by rw [h.q_pow_mul_chain_spacing]; ring

theorem gramNorm_targetWeight_le (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (ω : ι → ℝ≥0) :
    TowerApproximation2.coefficientDistance K.level (matchedEndpointWeight K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 *
        K.lambdaScale := by
  have hc : (Fintype.card (SignedDigitExpansion dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.cardLe
  have hM := pow_thirteen_add_linear_le h
  refine gramDist_le_of_fiber_l1_bound K.level _ _ (fun x : IsPlaneNorm dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0)
    ?_ (by have := h.lambda_pos; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [matchedEndpointWeight]
    · have hr : (chainLength2 K τ (G.SignedDigitExpansion.slot β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (stepCount_bounds hs (G.SignedDigitExpansion.slot β)).2.1
      calc ∑ j, |(matchedEndpointWeight K dep τ ω ((β, true), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (depthWeight (G.SignedDigitExpansion.depth3 β) (chainLength2 K τ (G.SignedDigitExpansion.slot β)) j : ℝ) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [matchedEndpointWeight]
              split_ifs <;> simp
        _ ≤ (chainLength2 K τ (G.SignedDigitExpansion.slot β) : ℝ) + n := sum_stepProfile_le_add_dim _ _
        _ ≤ _ := by simp only [↓reduceIte]; linarith [h.n_le_q_real]
  · rw [sum_bool_ite_sq]
    have hPowTwentyEightMulSqNonneg : 0 ≤ (K.Q : ℝ) ^ 28 * K.lambdaScale ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (SignedDigitExpansion dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lambdaScale ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
          refine mul_le_mul h.n_mul_kappa_le ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lambdaScale) ^ 2 := by nlinarith [hPowTwentyEightMulSqNonneg]

theorem gramDist_targetWeight_scaledWt_le (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    TowerApproximation2.coefficientDistance K.level (matchedEndpointWeight K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0
        fun β => ω (G.SignedDigitExpansion.slot β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lambdaScale := by
  have hc : (Fintype.card (SignedDigitExpansion dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.cardLe
  refine gramDist_le_of_fiber_l1_bound K.level _ _ (fun x : IsPlaneNorm dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := h.lambda_pos; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [matchedEndpointWeight, G.wt]
    · refine sum_le_add_dim_of_ite_bound (by norm_num) (G.SignedDigitExpansion.depth3 β) _ fun j => ?_
      simp only [matchedEndpointWeight, G.wt, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      by_cases hτ : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)
      · obtain ⟨-, -, h1, h2⟩ := stepCount_bounds hs (G.SignedDigitExpansion.slot β)
        by_cases hj : (j : ℕ) = G.SignedDigitExpansion.depth3 β
        · simp only [hτ, hj, depthWeight, ↓reduceIte]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, depthWeight, ↓reduceIte, mul_zero]
          split_ifs <;> simp
      · simp only [hτ, ↓reduceIte]
        rw [(hω _).resolve_left hτ]
        split_ifs <;> norm_num
  · rw [sum_bool_ite_sq]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lambdaScale ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [h.n_le_q_real, h.hundred_le_q_real]
    calc n * K.level.κ * (Fintype.card (SignedDigitExpansion dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lambdaScale ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ)) ^ 2) := by
          refine mul_le_mul h.n_mul_kappa_le ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lambdaScale) ^ 2 := by nlinarith [h4]

theorem gramNorm_and_sum_scaledWt_le (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (N : ℕ) (s t :
    SignedDigitExpansion dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    TowerApproximation2.coefficientDistance K.level ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lambdaScale)
        ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hc : (Fintype.card (SignedDigitExpansion dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.cardLe
  have hcard : ∑ _x : IsPlaneNorm dep, (1 : ℝ) = 2 * Fintype.card (SignedDigitExpansion dep) := by
    simp [Fintype.card_prod]
    ring
  constructor
  · refine gramDist_le_of_fiber_l1_bound K.level _ _ (fun _ : IsPlaneNorm dep => (N : ℝ)) ?_
      (by have := h.lambda_pos; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (N : ℝ) * (if (j : ℕ) = G.SignedDigitExpansion.depth3 β then 1 else 0) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              gcongr
              exact wt_le_indicator_depth hst β b j
        _ ≤ N := by simpa using sum_ite_eq_nat_le (n := n) N.cast_nonneg (G.SignedDigitExpansion.depth3 β)
    · have hsum : ∑ _x : IsPlaneNorm dep, (N : ℝ) ^ 2 = 2 * Fintype.card (SignedDigitExpansion dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hsum]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lambdaScale ^ 2 := by positivity
      calc n * K.level.κ * (2 * Fintype.card (SignedDigitExpansion dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lambdaScale ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) := by
            refine mul_le_mul h.n_mul_kappa_le ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lambdaScale)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ)
          = ∑ α : IsPlaneNorm dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : IsPlaneNorm dep, (1 : ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => wt_le_indicator_depth hst α.1 α.2 j).trans
            (sum_ite_eq_nat_le zero_le_one _)
      _ = 2 * Fintype.card (SignedDigitExpansion dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end ArithBounds.InfiniteDepthScaling
