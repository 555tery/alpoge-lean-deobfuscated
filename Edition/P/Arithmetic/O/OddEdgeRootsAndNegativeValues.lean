/- Reading edition
Uses negativity near an odd multiplicity root and the weighted edge approximation to
derive an even multiplicity criterion for positive edge roots.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

open Filter

namespace EdgeRootParity

theorem cast_int_pair_val_eq_aeval (f : BinaryPolynomial2) (u v : ℤ) :
    ((val f (u, v) : ℚ) : ℝ) = MvPolynomial.aeval ![(u : ℝ), (v : ℝ)] f := by
  have h := MvPolynomial.aeval_algebraMap_apply (B := ℝ) ![(u : ℚ), (v : ℚ)] f
  have hc : (algebraMap ℚ ℝ ∘ ![(u : ℚ), (v : ℚ)]) = ![(u : ℝ), (v : ℝ)] := by
    funext i; fin_cases i <;> simp
  rw [hc] at h
  rw [h, val, ev]
  simp

theorem edge_mult_zero_of_nonpos_weight (f : BinaryPolynomial2) {lam μ : ℚ} (a : ℝ) (hLamBound : 0 < lam) (hμ : μ ≤ 0) :
    edgeRootMultiplicity f lam μ a = 0 := by
  have hHouse : edgePolynomial f lam μ =
      Polynomial.C (∑ m ∈ f.support.filter (fun m => wt lam m = μ), f.coeff m) := by
    rw [edgePolynomial, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter] at hm
    have h1 := hm.2
    unfold wt at h1
    have h2 : ((m 0 : ℕ) : ℚ) * lam ≤ 0 := by
      have : (0 : ℚ) ≤ (m 1 : ℚ) := by positivity
      linarith
    have h3 : m 0 = 0 := by
      by_contra h
      have : (0 : ℚ) < (m 0 : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have := mul_pos this hLamBound
      linarith
    rw [h3, Polynomial.monomial_zero_left]
  rw [edgeRootMultiplicity, hHouse, Polynomial.map_C, Polynomial.rootMultiplicity_C]

theorem exists_negative_eval_near_odd_root {p : Polynomial ℝ} {a κ : ℝ} (hodd : Odd (p.rootMultiplicity a))
    (hκ : 0 < κ) : ∃ x₀ : ℝ, |x₀ - a| ≤ κ / 2 ∧ p.eval x₀ < 0 := by
  have hp : p ≠ 0 := by
    rintro rfl
    rw [Polynomial.rootMultiplicity_zero] at hodd
    exact absurd hodd (by simp)
  obtain ⟨q, hpq, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hqa : q.eval a ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h)
  have hRealization : ∀ x, p.eval x = (x - a) ^ p.rootMultiplicity a * q.eval x := by
    intro x
    conv_lhs => rw [hpq]
    simp
  obtain ⟨ρ, hρ, hq⟩ :=
    Metric.continuousAt_iff.mp q.continuous.continuousAt |q.eval a| (abs_pos.mpr hqa)
  have hApproxDist : ∀ x, |x - a| < ρ → |q.eval x - q.eval a| < |q.eval a| := fun x hx => by
    have h := hq (x := x) (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at h
  have hPos12 : 0 < min ρ κ / 2 := half_pos (lt_min hρ hκ)
  have htMemBall : min ρ κ / 2 < ρ := by have := min_le_left ρ κ; linarith
  have hMaxBound7 : min ρ κ / 2 ≤ κ / 2 := by have := min_le_right ρ κ; linarith
  rcases lt_or_gt_of_ne hqa with hneg | hpos
  · refine ⟨a + min ρ κ / 2, by rw [add_sub_cancel_left, abs_of_pos hPos12]; exact hMaxBound7, ?_⟩
    have h1 := hApproxDist (a + min ρ κ / 2) (by rw [add_sub_cancel_left, abs_of_pos hPos12]; exact htMemBall)
    rw [abs_of_neg hneg] at h1
    have hq' : q.eval (a + min ρ κ / 2) < 0 := by linarith [(abs_lt.mp h1).2]
    rw [hRealization, add_sub_cancel_left]
    exact mul_neg_of_pos_of_neg (pow_pos hPos12 _) hq'
  · refine ⟨a - min ρ κ / 2, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hPos12]; exact hMaxBound7, ?_⟩
    have h1 := hApproxDist (a - min ρ κ / 2)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hPos12]; exact htMemBall)
    rw [abs_of_pos hpos] at h1
    have hq' : 0 < q.eval (a - min ρ κ / 2) := by linarith [(abs_lt.mp h1).1]
    rw [hRealization, sub_sub_cancel_left, hodd.neg_pow]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hPos12 _)) hq'

theorem negative_interval_near_odd_root {p : Polynomial ℝ} {a κ : ℝ} (hodd : Odd (p.rootMultiplicity a))
    (hκ : 0 < κ) : ∃ x₀ δ e : ℝ, |x₀ - a| ≤ κ / 2 ∧ 0 < δ ∧ δ ≤ κ / 2 ∧ δ ≤ 1 ∧ 0 < e ∧
      ∀ x, |x - x₀| < δ → p.eval x ≤ -e := by
  obtain ⟨x₀, hXZeroSpec2, hx₀⟩ := exists_negative_eval_near_odd_root hodd hκ
  obtain ⟨δ', hDeltaPos, hNear3⟩ :=
    Metric.continuousAt_iff.mp p.continuous.continuousAt (-p.eval x₀ / 2) (by linarith)
  refine ⟨x₀, min δ' (min (κ / 2) 1), -p.eval x₀ / 2, hXZeroSpec2, by positivity,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    by linarith, fun x hx => ?_⟩
  have h := hNear3 (x := x) (by rw [Real.dist_eq]; exact lt_of_lt_of_le hx (min_le_left _ _))
  rw [Real.dist_eq] at h
  linarith [(abs_lt.mp h).2]

end EdgeRootParity

theorem even_edge_mult_of_edge_approx : ApproxImpliesEvenMult := by
  intro hEA f lam μ a κ c hTop hLamBound ha hκ hc hVSub2
  by_contra hNonzero
  have hodd : Odd (((edgePolynomial f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a) :=
    Nat.not_even_iff_odd.mp hNonzero
  have hμ : 0 < μ := by
    by_contra h
    have h0 := EdgeRootParity.edge_mult_zero_of_nonpos_weight f a hLamBound (not_lt.mp h)
    rw [edgeRootMultiplicity] at h0
    rw [h0] at hodd
    exact absurd hodd (by simp)
  obtain ⟨x₀, δ, e, hXZeroSpec2, hδ, hDeltaLeKappa, hδ1, he, hneg⟩ := EdgeRootParity.negative_interval_near_odd_root hodd hκ
  obtain ⟨c₁, hc₁, happ⟩ := hEA f lam μ (|x₀| + 1) (e / 2) hTop.1 (by positivity)
  obtain ⟨M, b, hM, hb⟩ := hVSub2
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hV : Tendsto (fun n : ℕ => ((M * n : ℤ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hMr).congr fun n => by push_cast; ring
  have hW := (tendsto_rpow_atTop (show (0 : ℝ) < (lam : ℝ) by exact_mod_cast hLamBound)).comp hV
  have hU := (tendsto_rpow_atTop (show (0 : ℝ) < (μ : ℝ) by exact_mod_cast hμ)).comp hV
  obtain ⟨n, hn1, hn2, hn3⟩ := ((hV.eventually_gt_atTop (max c₁ c)).and
    ((hW.eventually_gt_atTop (M / δ)).and (hU.eventually_gt_atTop (-2 * b / e)))).exists
  simp only [Function.comp_apply] at hn2 hn3
  generalize hWitness : (M * (n : ℤ) : ℤ) = v at hn1 hn2 hn3
  obtain ⟨W, hCast2⟩ : ∃ W : ℝ, (v : ℝ) ^ (lam : ℝ) = W := ⟨_, rfl⟩
  rw [hCast2] at hn2
  have hv1 : c₁ < (v : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn1
  have hvc : c < (v : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn1
  have hNz2 : 0 < (v : ℝ) := by linarith
  have hWNeZero : 0 < W := hCast2 ▸ Real.rpow_pos_of_pos hNz2 _
  have hMAux7 : (M : ℝ) < δ * W := by rw [div_lt_iff₀ hδ] at hn2; linarith
  have hu1 : ((M * ⌊x₀ * W / M⌋ : ℤ) : ℝ) ≤ x₀ * W := by
    push_cast
    calc (M : ℝ) * ⌊x₀ * W / M⌋ ≤ M * (x₀ * W / M) :=
          mul_le_mul_of_nonneg_left (Int.floor_le _) hMr.le
      _ = x₀ * W := by field_simp
  have hu2 : x₀ * W - M < ((M * ⌊x₀ * W / M⌋ : ℤ) : ℝ) := by
    push_cast
    have h := Int.lt_floor_add_one (x₀ * W / M)
    rw [div_lt_iff₀ hMr] at h
    linarith
  generalize hu : (M * ⌊x₀ * W / M⌋ : ℤ) = u at hu1 hu2
  have hMAux3 : M ∣ u := hu ▸ Dvd.intro _ rfl
  have hMove : M ∣ v := hWitness ▸ Dvd.intro _ rfl
  have hx : |(u : ℝ) / W - x₀| < δ := by
    have h1 : (u : ℝ) / W - x₀ = ((u : ℝ) - x₀ * W) / W := by field_simp
    rw [h1, abs_div, abs_of_pos hWNeZero, div_lt_iff₀ hWNeZero, abs_sub_lt_iff]
    constructor <;> linarith
  have hE := hneg _ hx
  have hxA : |(u : ℝ)| ≤ (|x₀| + 1) * (v : ℝ) ^ (lam : ℝ) := by
    rw [hCast2]
    have h1 : x₀ * W ≤ |x₀| * W := mul_le_mul_of_nonneg_right (le_abs_self _) hWNeZero.le
    have h2 : -|x₀| * W ≤ x₀ * W := mul_le_mul_of_nonneg_right (neg_abs_le _) hWNeZero.le
    have h3 : δ * W ≤ W := by nlinarith
    rw [abs_le]
    constructor <;> linarith
  have hApprox29 := happ (u : ℝ) (v : ℝ) hxA hv1
  rw [hCast2, ← Polynomial.eval_map_algebraMap] at hApprox29
  have hUApprox : ((u : ℚ), (v : ℚ)) ∈ curveNeighborhood lam a κ c := by
    simp only [curveNeighborhood, Set.mem_ofPred_eq, Rat.cast_intCast]
    refine ⟨?_, hvc⟩
    rw [hCast2]
    have h1 : (u : ℝ) - a * W = ((u : ℝ) / W - a) * W := by field_simp
    rw [h1, abs_mul, abs_of_pos hWNeZero]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_sub_le ((u : ℝ) / W) x₀ a]) hWNeZero.le
  have hbz : ((b : ℚ) : ℝ) ≤ ((val f (u, v) : ℚ) : ℝ) := Rat.cast_le.mpr (hb (u, v) hUApprox hMAux3 hMove)
  rw [EdgeRootParity.cast_int_pair_val_eq_aeval] at hbz
  have hU3 : 0 < (v : ℝ) ^ (μ : ℝ) := Real.rpow_pos_of_pos hNz2 _
  have hmul := mul_le_mul_of_nonneg_left hE hU3.le
  rw [div_lt_iff₀ he] at hn3
  linarith [(abs_le.mp hApprox29).2]

end ArithmeticCore.Deduction2.BinaryValues2
