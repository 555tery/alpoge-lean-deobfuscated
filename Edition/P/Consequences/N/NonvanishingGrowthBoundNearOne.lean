/- Reading edition
Bounds an entire function G near s = 1 by exp(δm) times an explicit constant, using a
holomorphic logarithm on Re s > 1, Borel–Carathéodory style estimates and Hadamard
three-lines interpolation.
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

namespace ArithmeticResults

open Complex.HadamardThreeLines

private lemma norm_one_sub_two_div_lt_one {s : ℂ} (hs : 1 < s.re) : ‖1 - 2 / s‖ < 1 := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have heq : 1 - 2 / s = (s - 2) / s := by field_simp
  rw [heq, norm_div, div_lt_one hsn, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  norm_num
  nlinarith

private lemma one_lt_re_two_div_one_sub {w : ℂ} (hw : ‖w‖ < 1) : 1 < (2 / (1 - w)).re := by
  have hWeightAux4 : w.re * w.re + w.im * w.im < 1 := by
    have := (sq_lt_one_iff₀ (norm_nonneg w)).mpr hw
    rwa [Complex.sq_norm, Complex.normSq_apply] at this
  have hTailBound : w.re < 1 := by nlinarith [sq_nonneg w.im, sq_nonneg (w.re - 1)]
  have hpos : 0 < (1 - w.re) ^ 2 + w.im ^ 2 := by
    have := sub_pos.mpr hTailBound
    positivity
  have key : (2 / (1 - w)).re = 2 * (1 - w.re) / ((1 - w.re) ^ 2 + w.im ^ 2) := by
    rw [Complex.div_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    norm_num
    ring
  rw [key, lt_div_iff₀ hpos]
  nlinarith

private lemma exists_holomorphic_log_on_disk {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0) {w₀ y : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1)
    (hy : Complex.exp y = g w₀) :
    ∃ L : ℂ → ℂ, L w₀ = y ∧ DifferentiableOn ℂ L (Metric.ball 0 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L w) = g w := by
  have hd : DifferentiableOn ℂ (fun w => deriv g w / g w) (Metric.ball 0 1) :=
    (hg.deriv Metric.isOpen_ball).div hg hg0
  obtain ⟨L, hLBound, hL⟩ := hd.isExactOn_ball.with_val_at w₀ y
  have hLocal : DifferentiableOn ℂ L (Metric.ball 0 1) :=
    fun w hw => (hL w hw).differentiableAt.differentiableWithinAt
  have hk : DifferentiableOn ℂ (fun w => g w * Complex.exp (-L w)) (Metric.ball 0 1) :=
    hg.mul hLocal.neg.cexp
  have hk' : Set.EqOn (deriv fun w => g w * Complex.exp (-L w)) 0 (Metric.ball 0 1) := by
    intro w hw
    have hMain : HasDerivAt g (deriv g w) w :=
      (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have := hMain.mul (hL w hw).neg.cexp
    refine this.deriv.trans ?_
    simp only [Pi.zero_apply]
    field_simp [hg0 w hw]
    ring
  refine ⟨L, hLBound, hLocal, fun w hw => ?_⟩
  have hc := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    hk hk' hw hw₀
  simp only [hLBound, ← hy] at hc
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Complex.exp_neg,
    mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at hc
  exact hc.symm

private lemma exists_holomorphic_log_right_half {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hz : ∀ s : ℂ, 1 < s.re → G s ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {s | 1 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → Complex.exp (h s) = G s) ∧ h 5 = Complex.log (G 5) := by
  have hNonzero : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) - w ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff, ← sub_eq_zero.mp h, norm_one] at hw
    exact lt_irrefl _ hw
  have hg : DifferentiableOn ℂ (fun w => G (2 / (1 - w))) (Metric.ball 0 1) := fun w hw =>
    (hG.differentiableAt.comp w ((differentiableAt_const 2).div
      ((differentiableAt_const 1).sub differentiableAt_id) (hNonzero w hw))).differentiableWithinAt
  have hg0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, G (2 / (1 - w)) ≠ 0 := fun w hw =>
    hz _ (one_lt_re_two_div_one_sub (mem_ball_zero_iff.mp hw))
  have hw₀ : (3 / 5 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have : (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  have h5 : (2 : ℂ) / (1 - 3 / 5) = 5 := by norm_num
  have hy : Complex.exp (Complex.log (G 5)) = G (2 / (1 - 3 / 5)) := by
    rw [h5, Complex.exp_log (hz 5 (by norm_num))]
  obtain ⟨L, hLBound, hLocal, hLSpec5⟩ := exists_holomorphic_log_on_disk hg hg0 hw₀ hy
  have hball : ∀ s : ℂ, 1 < s.re → 1 - 2 / s ∈ Metric.ball (0 : ℂ) 1 := fun s hs =>
    mem_ball_zero_iff.mpr (norm_one_sub_two_div_lt_one hs)
  have hs0 : ∀ s : ℂ, 1 < s.re → s ≠ 0 := fun s hs h => by
    rw [h, Complex.zero_re] at hs; linarith
  refine ⟨fun s => L (1 - 2 / s), fun s hs => ?_, fun s hs => ?_, ?_⟩
  · have hL := hLocal.differentiableAt (Metric.isOpen_ball.mem_nhds (hball s hs))
    exact (hL.comp s ((differentiableAt_const 1).sub
      ((differentiableAt_const 2).div differentiableAt_id (hs0 s hs)))).differentiableWithinAt
  · have hinv : 2 / (1 - (1 - 2 / s)) = s := by
      have := hs0 s hs
      field_simp
      ring
    simp only
    rw [hLSpec5 _ (hball s hs), hinv]
  · simp only
    rw [show (1 : ℂ) - 2 / 5 = 3 / 5 by norm_num, hLBound]

private lemma log_branch_eq_principal {G h : ℂ → ℂ} (hG : Differentiable ℂ G)
    (h4 : ∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) (hh : DifferentiableOn ℂ h {s | 1 < s.re})
    (hExp : ∀ s : ℂ, 1 < s.re → Complex.exp (h s) = G s) (h5 : h 5 = Complex.log (G 5))
    {s : ℂ} (hs : 4 < s.re) : h s = Complex.log (G s) := by
  have hV : IsOpen {z : ℂ | 4 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hMemSlitPlane : ∀ z ∈ {z : ℂ | 4 < z.re}, G z ∈ Complex.slitPlane := by
    intro z hz
    have h1 := h4 z (le_of_lt hz)
    rw [show G z = 1 + (G z - 1) by ring]
    exact Complex.mem_slitPlane_of_norm_lt_one (by linarith)
  have hGNonneg : ∀ z ∈ {z : ℂ | 4 < z.re}, G z ≠ 0 := fun z hz => Complex.slitPlane_ne_zero (hMemSlitPlane z hz)
  have h1 : ∀ z ∈ {z : ℂ | 4 < z.re}, 1 < z.re := fun z hz => by
    have : 4 < z.re := hz
    linarith
  have hRegularH : ∀ z ∈ {z : ℂ | 4 < z.re}, DifferentiableAt ℂ h z := fun z hz =>
    hh.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (h1 z hz))
  have hd : DifferentiableOn ℂ (fun z => h z - Complex.log (G z)) {z : ℂ | 4 < z.re} :=
    fun z hz => ((hRegularH z hz).sub ((hG z).clog (hMemSlitPlane z hz))).differentiableWithinAt
  have hd' : Set.EqOn (deriv fun z => h z - Complex.log (G z)) 0 {z : ℂ | 4 < z.re} := by
    intro z hz
    have hD := ((hRegularH z hz).sub ((hG z).clog (hMemSlitPlane z hz))).hasDerivAt
    have hE := hD.cexp
    have hRealization : (fun _ : ℂ => (1 : ℂ)) =ᶠ[nhds z]
        fun x => Complex.exp (h x - Complex.log (G x)) := by
      filter_upwards [hV.mem_nhds hz] with x hx
      rw [Complex.exp_sub, Complex.exp_log (hGNonneg x hx), hExp x (h1 x hx), div_self (hGNonneg x hx)]
    have h3 := (hE.congr_of_eventuallyEq hRealization).unique (hasDerivAt_const z 1)
    exact (mul_eq_zero.mp h3).resolve_left (Complex.exp_ne_zero _)
  have hFiveMem : (5 : ℂ) ∈ {z : ℂ | 4 < z.re} := by
    change (4 : ℝ) < (5 : ℂ).re
    norm_num
  have hc := hV.is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 4).isPreconnected hd hd' hs hFiveMem
  simp only [h5, sub_self] at hc
  exact sub_eq_zero.mp hc

private lemma norm_log_branch_le_one {G h : ℂ → ℂ} (hG : Differentiable ℂ G)
    (h4 : ∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) (hh : DifferentiableOn ℂ h {s | 1 < s.re})
    (hExp : ∀ s : ℂ, 1 < s.re → Complex.exp (h s) = G s) (h5 : h 5 = Complex.log (G 5))
    {s : ℂ} (hs : 4 < s.re) : ‖h s‖ ≤ 1 := by
  rw [log_branch_eq_principal hG h4 hh hExp h5 hs, show G s = 1 + (G s - 1) by ring]
  have := h4 s hs.le
  have := Complex.norm_log_one_add_half_le_self this
  linarith

private lemma abs_mul_exp_neg_sq_le_one (u : ℝ) : |u| * Real.exp (-u ^ 2) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (u ^ 2), sq_abs u, sq_nonneg (|u| - 1)]

private lemma rpow_le_linear_add_const {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hε : 0 < ε) {x : ℝ}
    (hx : 0 ≤ x) : x ^ p ≤ ε * x + ε ^ (-(p / (1 - p))) := by
  have hq : 1 - p ≠ 0 := by linarith
  set X : ℝ := ε ^ (-(1 / (1 - p))) with hX
  have hPowAux2 : X ^ p = ε ^ (-(p / (1 - p))) := by rw [hX, ← Real.rpow_mul hε.le]; congr 1; ring
  have hEvalOne4 : X ^ (p - 1) = ε := by
    rw [hX, ← Real.rpow_mul hε.le, show -(1 / (1 - p)) * (p - 1) = 1 by field_simp; ring,
      Real.rpow_one]
  have h4 : 0 ≤ ε ^ (-(p / (1 - p))) := Real.rpow_nonneg hε.le _
  rcases le_total x X with hxMem | hXAtx
  · nlinarith [Real.rpow_le_rpow hx hxMem hp0, mul_nonneg hε.le hx]
  · have hx0 : 0 < x := (Real.rpow_pos_of_pos hε _).trans_le hXAtx
    have h1 : x ^ (p - 1) ≤ ε :=
      hEvalOne4 ▸ Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε _) hXAtx (by linarith)
    have h2 : x ^ p = x ^ (p - 1) * x := by rw [Real.rpow_sub_one hx0.ne']; field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 hx0.le]

private lemma exp_le_three_pow (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  have := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at this ⊢; linarith) k

private lemma norm_log_le_on_strip {G h : ℂ → ℂ} {a m η : ℝ} (ha : 1 ≤ a)
    (hm : 0 ≤ m) (hη : 0 < η) (hEtaLe : η ≤ 1 / 2) (hh : DifferentiableOn ℂ h {s | 1 < s.re})
    (hExp : ∀ s : ℂ, 1 < s.re → Complex.exp (h s) = G s) (hLogLe58 : ∀ s : ℂ, 4 < s.re → ‖h s‖ ≤ 1)
    (hA : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ Real.exp (a * (1 + |s.im| + m)))
    {s : ℂ} (hs1 : 1 + η ≤ s.re) (hLeFifth : s.re ≤ 5) :
    ‖h s‖ ≤ 16 * (a * (5 + |s.im| + m) + 1) / η := by
  set c : ℂ := 5 + s.im * Complex.I with hc
  have hM : 0 < a * (5 + |s.im| + m) := mul_pos (by linarith) (by positivity)
  have hR : 0 < 4 - η / 2 := by linarith
  have hcRePos : ∀ z : ℂ, (c + z).re = 5 + z.re := fun z => by simp [hc]
  have hcAux13 : ∀ z : ℂ, (c + z).im = s.im + z.im := fun z => by simp [hc]
  have hFirstAux2 : ∀ z ∈ Metric.ball (0 : ℂ) (4 - η / 2), 1 < (c + z).re ∧ (c + z).re ≤ 12 := by
    intro z hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm z).trans (mem_ball_zero_iff.mp hz).le))
    rw [hcRePos]
    constructor <;> linarith [h1.1, h1.2]
  have hdiff : DifferentiableOn ℂ (fun z => h (c + z)) (Metric.ball 0 (4 - η / 2)) := by
    intro z hz
    have hU : {s : ℂ | 1 < s.re} ∈ nhds (c + z) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hFirstAux2 z hz).1
    exact ((hh.differentiableAt hU).comp z (differentiableAt_id.const_add c)).differentiableWithinAt
  have hmaps : Set.MapsTo (fun z => h (c + z)) (Metric.ball 0 (4 - η / 2))
      {w | w.re ≤ a * (5 + |s.im| + m)} := by
    intro z hz
    obtain ⟨h1, h12⟩ := hFirstAux2 z hz
    have hGZero2 := hA (c + z) (by linarith) h12
    rw [← hExp _ h1, Complex.norm_exp, Real.exp_le_exp] at hGZero2
    have hMapAux4 : |(c + z).im| ≤ |s.im| + 4 := by
      rw [hcAux13]
      have := (Complex.abs_im_le_norm z).trans (mem_ball_zero_iff.mp hz).le
      have := abs_add_le s.im z.im
      linarith
    change (h (c + z)).re ≤ a * (5 + |s.im| + m)
    nlinarith
  have hSubCenter : s - c = ((s.re - 5 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hc]
  have hnz : ‖s - c‖ = 5 - s.re := by
    rw [hSubCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hzb : s - c ∈ Metric.ball (0 : ℂ) (4 - η / 2) := by
    rw [mem_ball_zero_iff, hnz]
    linarith
  have key := Complex.borelCaratheodory hM hdiff hmaps hR hzb
  simp only [add_sub_cancel, add_zero] at key
  have hc1 : ‖h c‖ ≤ 1 := hLogLe58 c (by norm_num [hc])
  rw [hnz] at key
  have hd : η / 2 ≤ 4 - η / 2 - (5 - s.re) := by linarith
  have hdNonneg : 0 < η / 2 := by linarith
  have t1 : 2 * (a * (5 + |s.im| + m)) * (5 - s.re) / (4 - η / 2 - (5 - s.re)) ≤
      2 * (a * (5 + |s.im| + m)) * 4 / (η / 2) :=
    div_le_div₀ (by nlinarith) (by nlinarith) hdNonneg hd
  have t2 : ‖h c‖ * (4 - η / 2 + (5 - s.re)) / (4 - η / 2 - (5 - s.re)) ≤ 1 * 8 / (η / 2) :=
    div_le_div₀ (by norm_num) (mul_le_mul hc1 (by linarith) (by linarith) (by norm_num)) hdNonneg hd
  calc ‖h s‖ ≤ 2 * (a * (5 + |s.im| + m)) * 4 / (η / 2) + 1 * 8 / (η / 2) := by linarith
    _ = 16 * (a * (5 + |s.im| + m) + 1) / η := by field_simp; ring

private lemma norm_log_le_on_interpolated_line {G h : ℂ → ℂ} {a m η : ℝ} (ha : 1 ≤ a) (hm : 0 ≤ m) (hη : 0 < η)
    (hEtaLe : η ≤ 1 / 2) (hh : DifferentiableOn ℂ h {s | 1 < s.re})
    (hExp : ∀ s : ℂ, 1 < s.re → Complex.exp (h s) = G s) (hLogLe58 : ∀ s : ℂ, 4 < s.re → ‖h s‖ ≤ 1)
    (hA : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ Real.exp (a * (1 + |s.im| + m)))
    {z : ℂ} (hz : z.re = 1 + 2 * η) :
    ‖h z‖ ≤ Real.exp 25 *
      (16 * Real.exp 25 * (a * (6 + |z.im| + m) + 1) / η) ^ (1 - η / (4 - η)) := by
  set t := z.im with ht
  set B := 16 * Real.exp 25 * (a * (6 + |t| + m) + 1) / η with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    have : 0 ≤ a * (6 + |t| + m) + 1 := by
      have := abs_nonneg t
      nlinarith
    positivity
  set F : ℂ → ℂ := fun s => h s * Complex.exp ((s - t * Complex.I) ^ 2) with hF
  have hNormExpSq : ∀ s : ℂ, ‖Complex.exp ((s - t * Complex.I) ^ 2)‖ =
      Real.exp (s.re ^ 2 - (s.im - t) ^ 2) := by
    intro s
    rw [Complex.norm_exp]
    congr 1
    simp [sq]
  have hbound : ∀ s ∈ verticalClosedStrip (1 + η) 5, ‖F s‖ ≤ B := by
    intro s hs
    obtain ⟨hs1, hLeFifth⟩ := hs
    have hNormAux2 := norm_log_le_on_strip ha hm hη hEtaLe hh hExp hLogLe58 hA hs1 hLeFifth
    simp only [hF, norm_mul, hNormExpSq]
    have hu := abs_mul_exp_neg_sq_le_one (s.im - t)
    have mul_exp_mono : Real.exp (s.re ^ 2 - (s.im - t) ^ 2) ≤
        Real.exp 25 * Real.exp (-(s.im - t) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have habs : |s.im| ≤ |t| + |s.im - t| := by
      have := abs_sub_abs_le_abs_sub s.im t
      linarith
    have he1 : Real.exp (-(s.im - t) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (s.im - t)])
    have ha0 : 0 ≤ a := by linarith
    have hFifthPowerBound : 0 ≤ a * (5 + |t| + m) + 1 := by
      have := abs_nonneg t
      nlinarith
    have key : (a * (5 + |s.im| + m) + 1) * Real.exp (-(s.im - t) ^ 2) ≤
        a * (6 + |t| + m) + 1 := by
      calc (a * (5 + |s.im| + m) + 1) * Real.exp (-(s.im - t) ^ 2)
          ≤ (a * (5 + |t| + m) + 1 + a * |s.im - t|) * Real.exp (-(s.im - t) ^ 2) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
        _ = (a * (5 + |t| + m) + 1) * Real.exp (-(s.im - t) ^ 2) +
            a * (|s.im - t| * Real.exp (-(s.im - t) ^ 2)) := by ring
        _ ≤ (a * (5 + |t| + m) + 1) * 1 + a * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left he1 hFifthPowerBound) (mul_le_mul_of_nonneg_left hu ha0)
        _ = a * (6 + |t| + m) + 1 := by ring
    calc ‖h s‖ * Real.exp (s.re ^ 2 - (s.im - t) ^ 2)
        ≤ 16 * (a * (5 + |s.im| + m) + 1) / η * (Real.exp 25 * Real.exp (-(s.im - t) ^ 2)) :=
          mul_le_mul hNormAux2 mul_exp_mono (Real.exp_pos _).le ((norm_nonneg _).trans hNormAux2)
      _ = 16 * Real.exp 25 / η * ((a * (5 + |s.im| + m) + 1) * Real.exp (-(s.im - t) ^ 2)) := by
          ring
      _ ≤ 16 * Real.exp 25 / η * (a * (6 + |t| + m) + 1) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = B := by rw [hB]; ring
  have hright : ∀ s ∈ Complex.re ⁻¹' {(5 : ℝ)}, ‖F s‖ ≤ Real.exp 25 := by
    intro s hs
    have hLeFifth : s.re = 5 := hs
    simp only [hF, norm_mul, hNormExpSq, hLeFifth]
    have h1 := hLogLe58 s (by rw [hLeFifth]; norm_num)
    have h2 : Real.exp (5 ^ 2 - (s.im - t) ^ 2) ≤ Real.exp 25 :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s.im - t)])
    calc ‖h s‖ * Real.exp (5 ^ 2 - (s.im - t) ^ 2) ≤ 1 * Real.exp 25 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = Real.exp 25 := one_mul _
  have hdc : DiffContOnCl ℂ F (verticalStrip (1 + η) 5) := by
    apply DifferentiableOn.diffContOnCl
    have hClosed4 : closure (verticalStrip (1 + η) 5) ⊆ {s : ℂ | 1 < s.re} := by
      refine (closure_minimal (s := verticalStrip (1 + η) 5) (t := verticalClosedStrip (1 + η) 5)
        (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)).trans ?_
      intro s hs
      have hs' : s.re ∈ Set.Icc (1 + η) 5 := hs
      change 1 < s.re
      linarith [hs'.1]
    exact (hh.mono hClosed4).mul (by fun_prop : Differentiable ℂ
      fun s : ℂ => Complex.exp ((s   - t * Complex.I) ^ 2)).differentiableOn
  have hzs : z ∈ verticalClosedStrip (1 + η) 5 := by
    change z.re ∈ Set.Icc (1 + η) 5
    rw [hz]
    constructor <;> linarith
  have h3 := norm_le_interp_of_mem_verticalClosedStrip' (f := F) (a := B) (b := Real.exp 25)
    (by linarith : 1 + η < (5 : ℝ)) hzs hdc ⟨B, by rintro _ ⟨s, hs, rfl⟩; exact hbound s hs⟩
    (fun s hs => hbound s (by
      have hs' : s.re = 1 + η := hs
      change s.re ∈ Set.Icc (1 + η) 5
      rw [hs']
      constructor <;> linarith)) hright
  have hLamBound : (z.re - (1 + η)) / (5 - (1 + η)) = η / (4 - η) := by
    rw [hz]
    congr 1 <;> ring
  rw [hLamBound] at h3
  have hOneLeLam : η / (4 - η) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h4 : Real.exp 25 ^ (η / (4 - η)) ≤ Real.exp 25 := by
    calc Real.exp 25 ^ (η / (4 - η)) ≤ Real.exp 25 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by norm_num)) hOneLeLam
      _ = Real.exp 25 := Real.rpow_one _
  have h5 : ‖h z‖ ≤ ‖F z‖ := by
    have h0 : z.im - t = 0 := by rw [ht, sub_self]
    simp only [hF, norm_mul]
    rw [hNormExpSq z, h0]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by nlinarith))
  calc ‖h z‖ ≤ B ^ (1 - η / (4 - η)) * Real.exp 25 ^ (η / (4 - η)) := h5.trans h3
    _ ≤ B ^ (1 - η / (4 - η)) * Real.exp 25 :=
        mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hB0 _)
    _ = Real.exp 25 * B ^ (1 - η / (4 - η)) := mul_comm _ _

private lemma norm_le_exp_on_shifted_vertical_line {G h : ℂ → ℂ} {a m η δ T : ℝ} (ha : 1 ≤ a) (hm : 0 ≤ m)
    (hη : 0 < η) (hEtaLe : η ≤ 1 / 2) (hδ : 0 < δ) (hh : DifferentiableOn ℂ h {s | 1 < s.re})
    (hExp : ∀ s : ℂ, 1 < s.re → Complex.exp (h s) = G s) (hLogLe58 : ∀ s : ℂ, 4 < s.re → ‖h s‖ ≤ 1)
    (hA' : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ Real.exp (a * (1 + |s.im| + m)))
    (hT : ∀ x : ℝ, 0 ≤ x → x ^ (1 - η / (4 - η)) ≤
      δ / 2 * η / (16 * (Real.exp 25 * Real.exp 25) * a) * x + T)
    {z : ℂ} (hz' : z.re = 1 + 2 * η) :
    ‖G z‖ ≤ Real.exp (δ / 2 * (|z.im| + m) + (7 * (δ / 2) + Real.exp 25 * T)) := by
  have h1 : 1 < z.re := by rw [hz']; linarith
  have hb := norm_log_le_on_interpolated_line ha hm hη hEtaLe hh hExp hLogLe58 hA' hz'
  have hB0 : 0 ≤ 16 * Real.exp 25 * (a * (6 + |z.im| + m) + 1) / η := by
    have : 0 ≤ a * (6 + |z.im| + m) + 1 := by
      have := abs_nonneg z.im
      nlinarith
    positivity
  have hY := hT _ hB0
  have hinv : δ / 2 * (1 / a) ≤ δ / 2 * 1 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [div_le_one (by linarith)]
    exact ha
  have hH3 : ‖h z‖ ≤ δ / 2 * (|z.im| + m) + (7 * (δ / 2) + Real.exp 25 * T) := by
    calc ‖h z‖ ≤ Real.exp 25 *
          (16 * Real.exp 25 * (a * (6 + |z.im| + m) + 1) / η) ^ (1 - η / (4 - η)) := hb
      _ ≤ Real.exp 25 * (δ / 2 * η / (16 * (Real.exp 25 * Real.exp 25) * a) *
            (16 * Real.exp 25 * (a * (6 + |z.im| + m) + 1) / η) + T) :=
          mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le
      _ = δ / 2 * (|z.im| + m) + 6 * (δ / 2) + δ / 2 * (1 / a) + Real.exp 25 * T := by
          have : a ≠ 0 := by linarith
          have : η ≠ 0 := hη.ne'
          field_simp
          ring
      _ ≤ δ / 2 * (|z.im| + m) + (7 * (δ / 2) + Real.exp 25 * T) := by linarith
  rw [← hExp z h1, Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hH3)

private lemma norm_le_exp_near_one {G : ℂ → ℂ} {a m η κ D : ℝ} (ha : 1 ≤ a) (hm : 0 ≤ m)
    (hη : 0 < η) (hEtaLe : η ≤ 1 / 2) (hκ : 0 ≤ κ) (hD : 0 ≤ D) (hG : Differentiable ℂ G)
    (hA' : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ Real.exp (a * (1 + |s.im| + m)))
    (hright : ∀ z : ℂ, z.re = 1 + 2 * η → ‖G z‖ ≤ Real.exp (κ * (|z.im| + m) + D))
    {s : ℂ} (hs : ‖s - 1‖ ≤ η) :
    ‖G s‖ ≤ Real.exp ((a * m + (a + 1 + a ^ 2)) * (3 * η) + (κ * m + (D + 1 + κ ^ 2)) + 1) := by
  set H : ℂ → ℂ := fun s => G s * Complex.exp ((s - 1) ^ 2) with hH
  have hNormExpSq : ∀ s : ℂ, ‖Complex.exp ((s - 1) ^ 2)‖ = Real.exp ((s.re - 1) ^ 2 - s.im ^ 2) := by
    intro s
    rw [Complex.norm_exp]
    congr 1
    simp [sq]
  have hLift3 : ∀ s ∈ verticalClosedStrip 0 (1 + 2 * η),
      ‖H s‖ ≤ Real.exp (a * m + (a + 1 + a ^ 2)) := by
    intro s hs
    obtain ⟨h0, hσ⟩ := hs
    simp only [hH, norm_mul, hNormExpSq]
    calc ‖G s‖ * Real.exp ((s.re - 1) ^ 2 - s.im ^ 2)
        ≤ Real.exp (a * (1 + |s.im| + m)) * Real.exp ((s.re - 1) ^ 2 - s.im ^ 2) :=
          mul_le_mul_of_nonneg_right (hA' s h0 (by linarith)) (Real.exp_pos _).le
      _ = Real.exp (a * (1 + |s.im| + m) + ((s.re - 1) ^ 2 - s.im ^ 2)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (a * m + (a + 1 + a ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have hNondeg9 : 0 ≤ s.re * (2 - s.re) := mul_nonneg h0 (by linarith)
          nlinarith [sq_abs s.im, sq_nonneg (|s.im| - a)]
  have hHouse : ∀ s ∈ Complex.re ⁻¹' {1 + 2 * η},
      ‖H s‖ ≤ Real.exp (κ * m + (D + 1 + κ ^ 2)) := by
    intro s hs
    have hs' : s.re = 1 + 2 * η := hs
    simp only [hH, norm_mul, hNormExpSq]
    calc ‖G s‖ * Real.exp ((s.re - 1) ^ 2 - s.im ^ 2)
        ≤ Real.exp (κ * (|s.im| + m) + D) * Real.exp ((s.re - 1) ^ 2 - s.im ^ 2) :=
          mul_le_mul_of_nonneg_right (hright s hs') (Real.exp_pos _).le
      _ = Real.exp (κ * (|s.im| + m) + D + ((s.re - 1) ^ 2 - s.im ^ 2)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (κ * m + (D + 1 + κ ^ 2)) := by
          apply Real.exp_le_exp.mpr
          rw [hs']
          nlinarith [sq_abs s.im, sq_nonneg (|s.im| - κ)]
  have hdc : DiffContOnCl ℂ H (verticalStrip 0 (1 + 2 * η)) :=
    (hG.mul (by fun_prop : Differentiable ℂ fun s : ℂ => Complex.exp ((s - 1) ^ 2))).diffContOnCl
  have hsre : |s.re - 1| ≤ η := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have hDiffSize : |s.im| ≤ η := by
    have := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith
  obtain ⟨hr1, hR5⟩ := abs_le.mp hsre
  have hss : s ∈ verticalClosedStrip 0 (1 + 2 * η) := by
    change s.re ∈ Set.Icc 0 (1 + 2 * η)
    constructor <;> linarith
  have h3 := norm_le_interp_of_mem_verticalClosedStrip' (f := H)
    (by linarith : (0 : ℝ) < 1 + 2 * η) hss hdc
    ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact hLift3 z hz⟩
    (fun z hz => hLift3 z (by
      have hz' : z.re = 0 := hz
      change z.re ∈ Set.Icc 0 (1 + 2 * η)
      rw [hz']
      constructor <;> linarith)) hHouse
  simp only [sub_zero] at h3
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at h3
  have hσ : 0 < 1 + 2 * η := by linarith
  have hLamNonneg : 0 ≤ s.re / (1 + 2 * η) := div_nonneg (by linarith) hσ.le
  have hOneLeLam : s.re / (1 + 2 * η) ≤ 1 := by
    rw [div_le_one hσ]
    linarith
  have hUpper31 : 1 - s.re / (1 + 2 * η) ≤ 3 * η := by
    rw [one_sub_div hσ.ne', div_le_iff₀ hσ]
    nlinarith
  have hα : 0 ≤ a * m + (a + 1 + a ^ 2) := by nlinarith
  have hβ : 0 ≤ κ * m + (D + 1 + κ ^ 2) := by nlinarith
  have hAuxStep : (a * m + (a + 1 + a ^ 2)) * (1 - s.re / (1 + 2 * η)) +
      (κ * m + (D + 1 + κ ^ 2)) * (s.re / (1 + 2 * η)) ≤
      (a * m + (a + 1 + a ^ 2)) * (3 * η) + (κ * m + (D + 1 + κ ^ 2)) :=
    add_le_add (mul_le_mul_of_nonneg_left hUpper31 hα)
      (le_of_le_of_eq (mul_le_mul_of_nonneg_left hOneLeLam hβ) (mul_one _))
  have hGH : ‖G s‖ ≤ ‖H s‖ * Real.exp 1 := by
    have hi : s.im ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hDiffSize 2
    have hEtaSmall2 : η ^ 2 ≤ 1 := by nlinarith
    have hq : -1 ≤ (s.re - 1) ^ 2 - s.im ^ 2 := by
      linarith [sq_nonneg (s.re - 1)]
    have : ‖G s‖ * Real.exp (-1) ≤ ‖H s‖ := by
      simp only [hH, norm_mul, hNormExpSq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (norm_nonneg _)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)] at this
    exact this
  calc ‖G s‖ ≤ ‖H s‖ * Real.exp 1 := hGH
    _ ≤ Real.exp ((a * m + (a + 1 + a ^ 2)) * (3 * η) +
          (κ * m + (D + 1 + κ ^ 2))) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (h3.trans (Real.exp_le_exp.mpr hAuxStep)) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

theorem norm_le_exp_near_one_of_growth {G : ℂ → ℂ} {a m η δ Q R : ℝ} (ha : 1 ≤ a) (hm : 0 ≤ m)
    (hη : 0 < η) (hEtaLe : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hEtaBound17 : 6 * a * η ≤ δ)
    (hQLower : 1 ≤ Q) (hEpsIdem : (δ / 2 * η / (16 * (Real.exp 25 * Real.exp 25) * a))⁻¹ ≤ Q)
    (hR : (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) ≤ R) (hG : Differentiable ℂ G)
    (hz : ∀ s : ℂ, 1 < s.re → G s ≠ 0) (h4 : ∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2)
    (hA : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ Real.exp (a * (1 + |s.im| + m)))
    {s : ℂ} (hs : ‖s - 1‖ ≤ η) :
    ‖G s‖ ≤ Real.exp (3 * (a + 1 + a ^ 2) + 6 + 3 ^ 25 * Q ^ R) * Real.exp (δ * m) := by
  have hFourSubEta : 0 < 4 - η := by linarith
  have hp0 : 0 ≤ 1 - η / (4 - η) := by rw [sub_nonneg, div_le_one hFourSubEta]; linarith
  have hp1 : 1 - η / (4 - η) < 1 := by linarith [div_pos hη hFourSubEta]
  have hε : 0 < δ / 2 * η / (16 * (Real.exp 25 * Real.exp 25) * a) := by
    have : 0 < a := by linarith
    positivity
  obtain ⟨T, hTDef2⟩ : ∃ T : ℝ, T = (δ / 2 * η / (16 * (Real.exp 25 * Real.exp 25) * a)) ^
      (-((1 - η / (4 - η)) / (1 - (1 - η / (4 - η))))) := ⟨_, rfl⟩
  have hT : ∀ x : ℝ, 0 ≤ x → x ^ (1 - η / (4 - η)) ≤
      δ / 2 * η / (16 * (Real.exp 25 * Real.exp 25) * a) * x + T := fun x hx => by
    rw [hTDef2]
    exact rpow_le_linear_add_const hp0 hp1 hε hx
  have hT0 : 0 ≤ T := by rw [hTDef2]; exact Real.rpow_nonneg hε.le _
  have hPowLeT : T ≤ Q ^ R := by
    rw [hTDef2, Real.rpow_neg hε.le, ← Real.inv_rpow hε.le]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hε.le) hEpsIdem (div_nonneg hp0 (by linarith))).trans
      (Real.rpow_le_rpow_of_exponent_le hQLower hR)
  have hD : 0 ≤ 7 * (δ / 2) + Real.exp 25 * T :=
    add_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le hT0)
  obtain ⟨h, hh, hExp, h5⟩ := exists_holomorphic_log_right_half hG hz
  have hLogLe58 : ∀ s : ℂ, 4 < s.re → ‖h s‖ ≤ 1 := fun s hs => norm_log_branch_le_one hG h4 hh hExp h5 hs
  have hright := fun (z : ℂ) (hz' : z.re = 1 + 2 * η) =>
    norm_le_exp_on_shifted_vertical_line ha hm hη hEtaLe hδ hh hExp hLogLe58 hA hT hz'
  have hApproxDist := norm_le_exp_near_one ha hm hη hEtaLe (by linarith : (0 : ℝ) ≤ δ / 2) hD hG hA hright hs
  have hExpBound22 : Real.exp 25 ≤ 3 ^ 25 := by
    have := exp_le_three_pow 25
    rwa [Nat.cast_ofNat] at this
  have hEBound : a * m * (3 * η) ≤ δ / 2 * m := by linarith [mul_le_mul_of_nonneg_right hEtaBound17 hm]
  have hTwoLeE : (a + 1 + a ^ 2) * (3 * η) ≤ 3 * (a + 1 + a ^ 2) :=
    le_of_le_of_eq (mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)) (mul_comm _ _)
  have hEThree : Real.exp 25 * T ≤ 3 ^ 25 * Q ^ R :=
    mul_le_mul hExpBound22 hPowLeT hT0 (by positivity)
  have hEAux2 : (δ / 2) ^ 2 ≤ 1 / 4 := by nlinarith only [hδ, hδ1]
  rw [← Real.exp_add]
  refine hApproxDist.trans (Real.exp_le_exp.mpr ?_)
  linarith only [hEBound, hTwoLeE, hEThree, hEAux2, hδ1]

end ArithmeticResults
