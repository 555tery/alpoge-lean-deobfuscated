/- Reading edition
Builds sequences of configurations with vanishing variance scaling, proves affine
dependence, log-convexity of limit norms, and convergence of pair exponentials to
exp(‖ξ−ζ‖²/2) and of grid exponentials to norms.
-/

module

public import P.Auxiliary.H.HorizontalShiftGridComparisons

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit
open Flat (halfSupportIntegral)

theorem variance_pos (j : ℕ) : 0 < dyadicScale j := Real.sqrt_pos.2 (by positivity)

theorem variance_sq (j : ℕ) : dyadicScale j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_variance_zero : Tendsto dyadicScale atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt

def agreeOff (j : ℕ) : ℝ := √(dyadicScale j)

theorem sqrtVariance_pos (j : ℕ) : 0 < agreeOff j := Real.sqrt_pos.2 (variance_pos j)

theorem tendsto_sqrtVariance_zero : Tendsto agreeOff atTop (𝓝 0) := Real.sqrt_zero ▸ tendsto_variance_zero.sqrt

theorem eventually_neg_sqrt_le (x : ℝ) : ∀ᶠ j in atTop, -agreeOff j ≤ x * dyadicScale j := by
  have h : Tendsto (fun j => x * agreeOff j) atTop (𝓝 0) := by simpa using tendsto_sqrtVariance_zero.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : agreeOff j * agreeOff j = dyadicScale j := Real.mul_self_sqrt (variance_pos j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (agreeOff j)]
  exact mul_le_mul_of_nonneg_right hj (sqrtVariance_pos j).le

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

def scaledCoord (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * dyadicScale j

def ratio_scalar_descends (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := dyadicScale j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

def gaussianSequence (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : Compatibility (CoordinateIndex (n j)) :=
  tupleCompatibility (n j) (integerLogHeight (agreeOff j)) (horizontalPoints (scaledCoord e j ξ))
      (-ratio_scalar_descends n e j ξ - agreeOff j / 2 * Real.log (Fintype.card (CoordinateIndex (n j))))

theorem gaussianSequence_up (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (gaussianSequence n e ξ j).up h =
    tupleCompatibility (n j) (integerLogHeight (agreeOff j)) (horizontalPoints (scaledCoord e j ξ))
      (-ratio_scalar_descends n e j ξ + h - agreeOff j / 2 * Real.log (Fintype.card (CoordinateIndex (n j)))) :=
  congrArg (tupleCompatibility (n j) (integerLogHeight (agreeOff j)) (horizontalPoints (scaledCoord e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem gaussianSequence_radius_tendsto : VanishingRadius atTop (gaussianSequence n e) := fun ξ => by
  have hnorm : ∀ x : ℝ, ‖(!₂[x, 0] : EuclideanPlane)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun j => agreeOff j + (∑ r, |ξ r / √(e r)|) * dyadicScale j) atTop (𝓝 0) := by
    simpa using tendsto_sqrtVariance_zero.add (tendsto_variance_zero.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => Compatibility.radius_nonneg _) (fun j => ?_) hlim
  have : Nonempty (gaussianSequence n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * dyadicScale j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (variance_pos j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (sqrtVariance_pos j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (variance_pos j).le
    rw [scaledCoord, abs_mul, abs_of_pos (variance_pos j)]
    linarith [sqrtVariance_pos j]

theorem points_scaledCoord_affine (j : ℕ) (ξ compositeMap : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    horizontalPoints (scaledCoord e j ((1 - θ) • ξ + θ • compositeMap)) = (1 - θ) • horizontalPoints (scaledCoord e j ξ) +
        θ • horizontalPoints (scaledCoord e j compositeMap) := by
  funext r
  ext i
  fin_cases i
  · simp [horizontalPoints, scaledCoord]
    ring
  · simp [horizontalPoints]

theorem ratioScalar_affine (j : ℕ) (ξ compositeMap : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    ratio_scalar_descends n e j ((1 - θ) • ξ + θ • compositeMap) = (1 - θ) * ratio_scalar_descends n e j ξ +
        θ * ratio_scalar_descends n e j compositeMap := by
  simp only [ratio_scalar_descends, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem gaussianSequence_affine_up (j : ℕ) (ξ compositeMap : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (gaussianSequence n e ((1 - θ) • ξ + θ • compositeMap) j).up ((1 - θ) * h + θ * h') =
      tupleCompatibility (n j) (integerLogHeight (agreeOff j)) ((1 - θ) • horizontalPoints (scaledCoord e j ξ) +
          θ • horizontalPoints (scaledCoord e j compositeMap))
        ((1 - θ) * ((gaussianSequence n e ξ j).up h).w0 + θ * ((gaussianSequence n e compositeMap j).up h').w0) := by
  rw [gaussianSequence_up, gaussianSequence_up, gaussianSequence_up, points_scaledCoord_affine, ratioScalar_affine]
  congr 1
  simp only [tupleCompatibility]
  ring

def isConvexCombo (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem isConvexCombo_self (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : isConvexCombo θ a a a :=
  Tag.ext (by module) (by ring)

theorem norm_log_convex {𝒰 : Filter ℕ} [𝒰.NeBot] {r : TaggedMatrixRank _ _} (hr : ConvergesToForm F 𝒰 1
    (gaussianSequence n e) (gaussianSequence n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' hThetaBound2 : κ → Tag _} {a a' aTheta : ι → Tag _} (hb : ∀ k, isConvexCombo θ (b k) (b' k) (hThetaBound2 k))
    (ha : ∀ i, isConvexCombo θ (a i) (a' i) (aTheta i)) :
    (r.N hThetaBound2 aTheta m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr hThetaBound2 aTheta m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have hFunEq := funext fun k => (congrArg₂ (fun ζ h => (gaussianSequence n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (hThetaBound2 k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (gaussianSequence_affine_up n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (gaussianSequence n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (aTheta i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (gaussianSequence_affine_up n e j _ _ _ _ θ)
  rw [hFunEq, hcol]
  exact ex_matrix_pair_log_convex F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem eventually_all_pos : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj

omit he in
theorem tendsto_log_correction (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * dyadicScale j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have hTendsTwo : Tendsto (fun j => √(1 ^ 2 + (d * dyadicScale j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((tendsto_variance_zero.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div hTendsTwo two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * dyadicScale j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * dyadicScale j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * dyadicScale j) ^ 2) = s at hsq
  rw [mul_pow, variance_sq] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

theorem tendsto_pair_ex_gaussian (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (pair2 1 (gaussianSequence n e ζ j) (gaussianSequence n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendsto_log_correction hn r (ξ r / √(e r) - ζ r / √(e r))
  have hSumSqNorm : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [hSumSqNorm] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [eventually_all_pos he hn, eventually_all.2 fun r => eventually_neg_sqrt_le (ξ r / √(e r)),
    eventually_all.2 fun r => eventually_neg_sqrt_le (ζ r / √(e r))] with j hpos hξ hζ
  have hVecAdd : ∀ x : ℝ, (!₂[x, 0] : EuclideanPlane) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have hIntegralEq : ∀ r, halfSupportIntegral ![integerLogHeight (agreeOff j), horizontalPoints (scaledCoord e j ξ) r,
      integerLogHeight (agreeOff j) + !₂[0, 1], horizontalPoints (scaledCoord e j ζ) r + !₂[0, 1]] =
      (scaledCoord e j ξ r + scaledCoord e j ζ r + 2 * agreeOff j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * dyadicScale j) ^ 2)) / 2 := fun r => by
    rw [integerLogHeight, horizontalPoints, horizontalPoints, hVecAdd, hVecAdd, scaledCoord, scaledCoord,
        halfSupport_trapezoid (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [gaussianSequence, gaussianSequence, ex_pair_tuple_compatibility F hpos _ _ _ _ _ _ _ one_pos,
      Function.comp_apply, div_one, log_card_tuple_eq_sum hpos]
  simp only [hIntegralEq, ratio_scalar_descends, scaledCoord, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

theorem tendsto_ex_to_norm {𝒰 : Filter ℕ} (h𝒰 : 𝒰 ≤ atTop) {r : TaggedMatrixRank _ _} (hr :
    ConvergesToForm F 𝒰 1 (gaussianSequence n e) (gaussianSequence n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (matrixPair 1 (fun k => (productConfig (n j) j (b k).c).up (-(b k).h))
      (fun i => (productConfig (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have productConfig : ∀ (ξ : Fin q → ℝ) j h, (gaussianSequence n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      tupleCompatibility (n j) (integerLogHeight (agreeOff j)) (horizontalPoints fun i =>
          ξ i * dyadicScale j) (-(dyadicScale j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        agreeOff j / 2 * Real.log (Fintype.card (CoordinateIndex (n j)))) := fun ξ j h => by
    have hMulDivCancel : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [gaussianSequence_up]
    unfold scaledCoord ratio_scalar_descends
    simp only [hMulDivCancel]
  simp only [one_mul, Function.comp_apply, Tag.map, productConfig] at hL
  have hTendsExp : Tendsto (fun j => Real.exp (-(agreeOff j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((tendsto_sqrtVariance_zero.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((eventually_all_pos he hn).filter_mono h𝒰).mono fun j hj =>
    haveI : Nonempty (CoordinateIndex (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    shifted_ex_comparison F (n := n j) m (fun k i => (b k).c i * dyadicScale j)
      (fun k => -(dyadicScale j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * dyadicScale j)
      (fun k => -(dyadicScale j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (sqrtVariance_pos j)
      (fun k i => mul_nonneg (hb k i) (variance_pos j).le) fun k i => mul_nonneg (ha k i) (variance_pos j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul hTendsExp) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end AuxiliaryTheory.PlanarValuation.GaussianLimit
