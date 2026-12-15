/- Reading edition
Derives lower bounds for reduced lattice vectors, sums inverse cubes over integer shells
and bounds the difference between ℘ and its principal part near zero.
-/

import Mathlib
import P.AdditionalResults.A.AuxiliaryFunctionAnalyticReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

open CyclicIsogenyBounds.PeriodMethod

lemma first_period_ne_zero6 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

lemma quadratic_form_le_norm_sq (m n : ℝ) (τ : ℂ) (h1 : |τ.re| ≤ 1 / 2) (h2 : 1 ≤ ‖τ‖) :
    m ^ 2 - |m| * |n| + n ^ 2 ≤ ‖(m : ℂ) + n * τ‖ ^ 2 := by
  have hτ : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have h := Complex.sq_norm τ
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg τ]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, zero_add]
  have hmn : |m * n * τ.re| ≤ |m| * |n| / 2 := by
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg m, abs_nonneg n, mul_nonneg (abs_nonneg m) (abs_nonneg n)]
  have h3 := mul_le_mul_of_nonneg_left hτ (sq_nonneg n)
  nlinarith [abs_le.mp hmn]

lemma three_quarters_max_sq_le_quadratic (a b : ℝ) :
    3 / 4 * (max a b) ^ 2 ≤ a ^ 2 - a * b + b ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (a - b / 2)]
  · rw [max_eq_left h]; nlinarith [sq_nonneg (b - a / 2)]

lemma lattice_combination_eq_mul_ratio (L : PeriodPair) (m n : ℂ) :
    m * L.ω₁ + n * L.ω₂ = L.ω₁ * (m + n * (L.ω₂ / L.ω₁)) := by
  have := first_period_ne_zero6 L
  field_simp

lemma sqrt_three_half_max_le_norm (m n : ℝ) (τ : ℂ) (h1 : |τ.re| ≤ 1 / 2) (h2 : 1 ≤ ‖τ‖) :
    Real.sqrt 3 / 2 * max |m| |n| ≤ ‖(m : ℂ) + n * τ‖ := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hq := three_quarters_max_sq_le_quadratic |m| |n|
  have hl := quadratic_form_le_norm_sq m n τ h1 h2
  rw [sq_abs, sq_abs] at hq
  have hsq : (Real.sqrt 3 / 2 * max |m| |n|) ^ 2 ≤ ‖(m : ℂ) + n * τ‖ ^ 2 := by
    rw [mul_pow, div_pow, hs]; linarith
  have h0 : 0 ≤ Real.sqrt 3 / 2 * max |m| |n| :=
    mul_nonneg (by positivity) (le_max_of_le_left (abs_nonneg m))
  exact (pow_le_pow_iff_left₀ h0 (norm_nonneg _) two_ne_zero).mp hsq

lemma one_le_integer_quadratic_form (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) : 1 ≤ m ^ 2 - |m| * |n| + n ^ 2 := by
  have hm := sq_abs m
  have hn := sq_abs n
  rcases h with h | h
  · have := abs_pos.mpr h
    nlinarith [sq_nonneg (|m| - 2 * |n|), abs_nonneg n]
  · have := abs_pos.mpr h
    nlinarith [sq_nonneg (|n| - 2 * |m|), abs_nonneg m]

end CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

theorem lattice_norm_lower_bound2 : CyclicIsogenyBounds.PeriodMethod.A.ReducedLatticeBound := by
  intro L hL
  obtain ⟨_, h1, h2⟩ := hL
  have hω := first_period_ne_zero6 L
  refine ⟨fun m n => ?_, fun w hw hw0 => ?_⟩
  · have e : ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) =
        L.ω₁ * (((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * (L.ω₂ / L.ω₁)) := by
      rw [lattice_combination_eq_mul_ratio]; push_cast; ring
    rw [e, norm_mul]
    have := sqrt_three_half_max_le_norm (m : ℝ) (n : ℝ) _ h1 h2
    nlinarith [norm_nonneg L.ω₁]
  · obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hw0
      simp [hc.1, hc.2]
    have hk := one_le_integer_quadratic_form m n hmn
    have hk' : (1 : ℝ) ≤ (m : ℝ) ^ 2 - |(m : ℝ)| * |(n : ℝ)| + (n : ℝ) ^ 2 := by
      exact_mod_cast hk
    have e : ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) =
        L.ω₁ * (((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * (L.ω₂ / L.ω₁)) := by
      rw [lattice_combination_eq_mul_ratio]; push_cast; ring
    rw [e, norm_mul]
    have hl := quadratic_form_le_norm_sq (m : ℝ) (n : ℝ) _ h1 h2
    have hx : 1 ≤ ‖((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * (L.ω₂ / L.ω₁)‖ := by
      have hOneLeNormSq : (1 : ℝ) ^ 2 ≤ ‖((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * (L.ω₂ / L.ω₁)‖ ^ 2 := by
        linarith
      exact (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).mp hOneLeNormSq
    nlinarith [norm_nonneg L.ω₁]

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

open CyclicIsogenyBounds.PeriodMethod

lemma summable_lattice_inv_norm_cube (L : PeriodPair) : Summable (fun w : L.lattice => ‖(w : ℂ)‖⁻¹ ^ 3) := by
  have h := ZLattice.summable_norm_rpow L.lattice (-3 : ℝ) (by simp; norm_num)
  refine h.congr fun w => ?_
  rw [Real.rpow_neg (norm_nonneg _), inv_pow]
  norm_cast

lemma sum_box_inv_max_cube (n : ℕ) :
    ∑ x ∈ (Finset.box n : Finset (ℤ × ℤ)),
      (((max x.1.natAbs x.2.natAbs : ℕ) : ℝ))⁻¹ ^ 3 = 8 * (1 / (n : ℝ) ^ 2) := by
  have hc : ∀ x ∈ (Finset.box n : Finset (ℤ × ℤ)),
      (((max x.1.natAbs x.2.natAbs : ℕ) : ℝ))⁻¹ ^ 3 = ((n : ℝ))⁻¹ ^ 3 := by
    intro x hx
    rw [Int.mem_box.mp hx]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Int.card_box hn.ne']
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

lemma sum_inv_max_cube_le (S : Finset (ℤ × ℤ)) :
    ∑ x ∈ S, (((max x.1.natAbs x.2.natAbs : ℕ) : ℝ))⁻¹ ^ 3 ≤ 8 * (Real.pi ^ 2 / 6) := by
  classical
  set R := S.sup (fun x => max x.1.natAbs x.2.natAbs)
  have hsub : S ⊆ (Finset.range (R + 1)).biUnion (fun n => (Finset.box n : Finset (ℤ × ℤ))) := by
    intro x hx
    rw [Finset.mem_biUnion]
    refine ⟨max x.1.natAbs x.2.natAbs, ?_, Int.mem_box.mpr rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.le_sup (f := fun x : ℤ × ℤ => max x.1.natAbs x.2.natAbs) hx
  have hdisj : ((Finset.range (R + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun n => (Finset.box n : Finset (ℤ × ℤ))) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    exact hab ((Int.mem_box.mp hxa).symm.trans (Int.mem_box.mp hxb))
  calc ∑ x ∈ S, (((max x.1.natAbs x.2.natAbs : ℕ) : ℝ))⁻¹ ^ 3
      ≤ ∑ x ∈ (Finset.range (R + 1)).biUnion (fun n => (Finset.box n : Finset (ℤ × ℤ))),
          (((max x.1.natAbs x.2.natAbs : ℕ) : ℝ))⁻¹ ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ n ∈ Finset.range (R + 1), 8 * (1 / (n : ℝ) ^ 2) := by
        rw [Finset.sum_biUnion hdisj]
        exact Finset.sum_congr rfl fun n _ => sum_box_inv_max_cube n
    _ = 8 * ∑ n ∈ Finset.range (R + 1), (1 / (n : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ 8 * (Real.pi ^ 2 / 6) := by
        gcongr
        exact sum_le_hasSum _ (fun _ _ => by positivity) hasSum_zeta_two

end CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

theorem lattice_cube_sum_bound : CyclicIsogenyBounds.PeriodMethod.A.LatticeCubeSumBound := by
  intro L hL
  refine ⟨summable_lattice_inv_norm_cube L, ?_⟩
  have hA := lattice_norm_lower_bound2 L hL
  have hω := first_period_ne_zero6 L
  have hOmegaPos6 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr hω
  set s := Real.sqrt 3 with hsDef
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hSGt : 1.7 < s := by nlinarith
  set e := L.latticeEquivProd.toEquiv.symm
  rw [← e.tsum_eq]
  have hInvCubeBound : ∀ x : ℤ × ℤ, ‖((e x : L.lattice) : ℂ)‖⁻¹ ^ 3 ≤
      (8 / (3 * s)) * ‖L.ω₁‖⁻¹ ^ 3 * (((max x.1.natAbs x.2.natAbs : ℕ) : ℝ))⁻¹ ^ 3 := by
    intro x
    have hex : ((e x : L.lattice) : ℂ) = (x.1 : ℂ) * L.ω₁ + (x.2 : ℂ) * L.ω₂ :=
      L.latticeEquiv_symm_apply x
    rcases Nat.eq_zero_or_pos (max x.1.natAbs x.2.natAbs) with h0 | hpos
    · have hx1 : x.1 = 0 := by omega
      have hx2 : x.2 = 0 := by omega
      rw [hex, hx1, hx2]
      simp
    · set M : ℕ := max x.1.natAbs x.2.natAbs with hM
      have hMr : (M : ℝ) = max |(x.1 : ℝ)| |(x.2 : ℝ)| := by
        rw [hM, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
      have hBound := (hA.1 x.1 x.2)
      rw [← hex, ← hMr] at hBound
      have hMPos : (0 : ℝ) < M := by exact_mod_cast hpos
      have hScalePos : 0 < s / 2 * M * ‖L.ω₁‖ := by positivity
      have hinv : ‖((e x : L.lattice) : ℂ)‖⁻¹ ≤ (s / 2 * M * ‖L.ω₁‖)⁻¹ :=
        inv_anti₀ hScalePos hBound
      have hp := pow_le_pow_left₀ (by positivity) hinv 3
      calc ‖((e x : L.lattice) : ℂ)‖⁻¹ ^ 3 ≤ (s / 2 * M * ‖L.ω₁‖)⁻¹ ^ 3 := hp
        _ = (8 / (3 * s)) * ‖L.ω₁‖⁻¹ ^ 3 * ((M : ℝ))⁻¹ ^ 3 := by
          field_simp
          rw [hs]
          norm_num
  have hc : 0 ≤ 8 / (3 * s) * ‖L.ω₁‖⁻¹ ^ 3 := by positivity
  have hpi := Real.pi_lt_d2
  have hPiPos := Real.pi_pos
  have hconst : 8 / (3 * s) * (8 * (Real.pi ^ 2 / 6)) ≤ 21 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine tsum_le_of_sum_le' (by positivity) fun S => ?_
  calc ∑ x ∈ S, ‖((e x : L.lattice) : ℂ)‖⁻¹ ^ 3
      ≤ ∑ x ∈ S, (8 / (3 * s)) * ‖L.ω₁‖⁻¹ ^ 3 *
          (((max x.1.natAbs x.2.natAbs : ℕ) : ℝ))⁻¹ ^ 3 := Finset.sum_le_sum fun x _ => hInvCubeBound x
    _ = (8 / (3 * s)) * ‖L.ω₁‖⁻¹ ^ 3 *
          ∑ x ∈ S, (((max x.1.natAbs x.2.natAbs : ℕ) : ℝ))⁻¹ ^ 3 := by rw [Finset.mul_sum]
    _ ≤ (8 / (3 * s)) * ‖L.ω₁‖⁻¹ ^ 3 * (8 * (Real.pi ^ 2 / 6)) :=
        mul_le_mul_of_nonneg_left (sum_inv_max_cube_le S) hc
    _ ≤ 21 * ‖L.ω₁‖⁻¹ ^ 3 := by nlinarith [pow_pos (inv_pos.mpr hOmegaPos6) 3]

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

open CyclicIsogenyBounds.PeriodMethod

lemma norm_le_ratio_of_neighbor_bounds (u τ : ℂ) (h1 : |τ.re| ≤ 1 / 2) (h2 : 1 ≤ ‖τ‖) (hq : 0 < τ.im)
    (a1 : ‖u‖ ≤ ‖u - 1‖) (a2 : ‖u‖ ≤ ‖u + 1‖) (a3 : ‖u‖ ≤ ‖u - τ‖) (hMulLeftLe : ‖u‖ ≤ ‖u + τ‖) :
    ‖u‖ ≤ ‖τ‖ := by
  have normSq2 : ∀ {a b : ℂ}, ‖a‖ ≤ ‖b‖ → Complex.normSq a ≤ Complex.normSq b := by
    intro a b h
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hNormSqAOne := normSq2 a1
  have hNormSqATwo := normSq2 a2
  have hNormSqAThree := normSq2 a3
  have hNormSqIter := normSq2 hMulLeftLe
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im] at hNormSqAOne hNormSqATwo hNormSqAThree hNormSqIter
  have hT : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have h := Complex.sq_norm τ
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg τ]
  have hx : |u.re| ≤ 1 / 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hxy : |u.re * τ.re + u.im * τ.im| ≤ (τ.re ^ 2 + τ.im ^ 2) / 2 :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hxp : |u.re * τ.re| ≤ 1 / 4 := by
    rw [abs_mul]; nlinarith [abs_nonneg u.re, abs_nonneg τ.re]
  set T := τ.re ^ 2 + τ.im ^ 2
  have hAbsY := abs_le.mp hxy
  have hAbsP := abs_le.mp hxp
  have hImSqLower : T - 1 / 4 ≤ τ.im ^ 2 := by
    have : τ.re ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      linarith
    linarith
  have hy2 : u.im ^ 2 * τ.im ^ 2 ≤ (T / 2 + 1 / 4) ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (by linarith) (by linarith)
  have hc1 : (T / 2 + 1 / 4) ^ 2 ≤ (T - 1 / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hSqLeMul : (T - 1 / 4) ^ 2 ≤ (T - 1 / 4) * τ.im ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hImSqLower (by linarith)
  have hImUpper : u.im ^ 2 ≤ T - 1 / 4 :=
    le_of_mul_le_mul_right (by linarith) (by positivity : 0 < τ.im ^ 2)
  have hx2 : u.re ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    linarith
  have hu : ‖u‖ ^ 2 ≤ ‖τ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hu

lemma norm_inv_sq_sub_inv_sq_le (z w : ℂ) (hw : w ≠ 0) (hzw : ‖z‖ ≤ ‖z - w‖) (hNormLe39 : ‖w‖ ≤ 2 * ‖w - z‖)
    (hz : z ≠ 0) :
    ‖1 / (z - w) ^ 2 - 1 / w ^ 2‖ ≤ 6 * ‖z‖ * ‖w‖⁻¹ ^ 3 := by
  have hZNe2 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hA : 0 < ‖z - w‖ := lt_of_lt_of_le hZNe2 hzw
  have hSubNe : z - w ≠ 0 := norm_pos_iff.mp hA
  have hB : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have e : 1 / (z - w) ^ 2 - 1 / w ^ 2 = z * (2 * w - z) / ((z - w) ^ 2 * w ^ 2) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
  have h2 : ‖2 * w - z‖ ≤ ‖w‖ + ‖z - w‖ := by
    have : 2 * w - z = w - (z - w) := by ring
    rw [this]; exact norm_sub_le _ _
  rw [norm_sub_rev w z] at hNormLe39
  set A := ‖z - w‖
  set B := ‖w‖
  rw [div_le_iff₀ (by positivity), inv_pow]
  rw [show 6 * ‖z‖ * (B ^ 3)⁻¹ * (A ^ 2 * B ^ 2) = 6 * ‖z‖ * A ^ 2 / B by field_simp]
  rw [le_div_iff₀ hB]
  have : (B + A) * B ≤ 6 * A ^ 2 := by nlinarith
  calc ‖z‖ * ‖2 * w - z‖ * B ≤ ‖z‖ * (B + A) * B := by gcongr
    _ ≤ 6 * ‖z‖ * A ^ 2 := by nlinarith

end CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.ReducedPeriodEstimates

theorem weierstrass_p_principal_part_bound : CyclicIsogenyBounds.PeriodMethod.A.NearestLatticePointBounds := by
  intro L hL z hz hzNorm
  have hω := first_period_ne_zero6 L
  have hOmegaPos6 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr hω
  have hNormLe : ∀ w ∈ L.lattice, ‖w‖ ≤ 2 * ‖w - z‖ := by
    intro w hw
    have h1 := hzNorm w hw
    have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      have := norm_add_le (w - z) z
      simpa using this
    rw [norm_sub_rev] at h1
    linarith
  refine ⟨hNormLe, ?_, ?_⟩
  · obtain ⟨hq, h1, h2⟩ := hL
    set u := z / L.ω₁
    set τ := L.ω₂ / L.ω₁
    have hz' : z = L.ω₁ * u := by simp [u]; field_simp
    have h2' : L.ω₂ = L.ω₁ * τ := by simp [τ]; field_simp
    have key : ∀ w : ℂ, w * L.ω₁ ∈ L.lattice → ‖u‖ ≤ ‖u - w‖ := by
      intro w hw
      have := hzNorm _ hw
      rw [hz', show L.ω₁ * u - w * L.ω₁ = L.ω₁ * (u - w) by ring, norm_mul, norm_mul] at this
      exact le_of_mul_le_mul_left this hOmegaPos6
    have m1 : (1 : ℂ) * L.ω₁ ∈ L.lattice := by simpa using L.ω₁_mem_lattice
    have hNegOmegaMem : (-1 : ℂ) * L.ω₁ ∈ L.lattice := by simpa using L.lattice.neg_mem L.ω₁_mem_lattice
    have hTauOmegaMem : τ * L.ω₁ ∈ L.lattice := by rw [mul_comm, ← h2']; exact L.ω₂_mem_lattice
    have hNegTauMem : (-τ) * L.ω₁ ∈ L.lattice := by
      rw [neg_mul, mul_comm, ← h2']; exact L.lattice.neg_mem L.ω₂_mem_lattice
    have hMulLeftLe := key _ hNegTauMem
    have a2 := key _ hNegOmegaMem
    rw [sub_neg_eq_add] at hMulLeftLe a2
    exact norm_le_ratio_of_neighbor_bounds u τ h1 h2 hq (key _ m1) a2 (key _ hTauOmegaMem) hMulLeftLe
  ·
    have hS := L.hasSum_weierstrassPExcept 0 z
    have hExceptDef := L.weierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ z
    simp only [sub_zero] at hExceptDef
    have hExceptEq : L.weierstrassPExcept 0 z = PeriodPair.weierstrassP L z - 1 / z ^ 2 := by
      rw [hExceptDef]; simp; ring
    rw [hExceptEq] at hS
    have hsum := summable_lattice_inv_norm_cube L
    have hg : HasSum (fun w : L.lattice => 6 * ‖z‖ * ‖(w : ℂ)‖⁻¹ ^ 3)
        (6 * ‖z‖ * ∑' w : L.lattice, ‖(w : ℂ)‖⁻¹ ^ 3) := hsum.hasSum.mul_left _
    have hle := hS.norm_le_of_bounded hg (fun w => by
      split_ifs with h
      · simp only [norm_zero]; positivity
      · exact norm_inv_sq_sub_inv_sq_le z w h (hzNorm w w.2) (hNormLe w w.2) hz)
    have hB := (lattice_cube_sum_bound L hL).2
    have hZNe2 : 0 ≤ ‖z‖ := norm_nonneg z
    set a := ‖z / L.ω₁‖ with ha
    have ha' : a = ‖z‖ * ‖L.ω₁‖⁻¹ := by rw [ha, norm_div, div_eq_mul_inv]
    have hmax : a ≤ max a (a ^ 2) := le_max_left _ _
    have ha0 : 0 ≤ a := norm_nonneg _
    calc ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖
        ≤ 6 * ‖z‖ * ∑' w : L.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 := hle
      _ ≤ 6 * ‖z‖ * (21 * ‖L.ω₁‖⁻¹ ^ 3) := by gcongr
      _ = 126 * a * ‖L.ω₁‖⁻¹ ^ 2 := by rw [ha']; ring
      _ ≤ 252 * max a (a ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 := by
        have : 0 ≤ ‖L.ω₁‖⁻¹ ^ 2 := by positivity
        nlinarith

end CyclicIsogenyBounds.PeriodMethod
