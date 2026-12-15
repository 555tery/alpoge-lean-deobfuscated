/- Reading edition
Combines maximizer integral identities, Gram indicator estimates and truncation arguments
to show a degree function bounded on finite filtrations is dominated by Gram pairings with
a single filtration of controlled norm.
-/

module

public import P.Auxiliary.M.MaximizingFiltrationsOnValuedLattices
public import P.Auxiliary.I.IntegratedDegreeSumsAndTailBounds
public import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
public import P.Auxiliary.F.FiltrationFirstMomentIntegrals
public import P.Auxiliary.R.RealConvexityAndIntegralBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FiltrationCost
open MetricCone Filtration2
variable {L : Type*} [CompleteValuedLattice L] {P : Sublattice L} {d : L → ℝ}

theorem sub_le_integral_of_antitone {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have step : ∀ δ, 0 ≤ δ → ∀ n : ℕ,
      V (a + n * δ) - V a - ∫ b in a..(a + n * δ), r b ≤ δ * (r a - r (a + n * δ)) := fun δ hδ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : a + n * δ ≤ a + n * δ + δ := le_add_of_nonneg_right hδ
      have h₁ := h _ _ hy
      have h₂ := intervalIntegral_antitone_bounds anti hy
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := a + n * δ) anti.intervalIntegrable anti.intervalIntegrable]
      rw [add_sub_cancel_left] at h₁ h₂
      linarith [h₂.1]
  have lim : Tendsto (fun n : ℕ => (c - a) / n * (r a - r c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c - a)).mul_const (r a - r c)
  rw [← sub_nonpos]
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := step ((c - a) / n) (div_nonneg (sub_nonneg.2 hac) n.cast_nonneg) n
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), add_sub_cancel] at this

theorem maximizer_sub_eq_integral {s : ℝ → L} (anti : Antitone s) (max : ∀ a, IsMaximizer P d a (s a)) {a c : ℝ} (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have := sub_eq_intervalIntegral_of_antitone (V := fun b => b * val (s b) - d (s b)) (r := fun b => val (s b))
    (fun x y e => val_mono (anti e)) h fun x y _ _ =>
      ⟨by linarith [(max x).2 _ (max y).1], by linarith [(max y).2 _ (max x).1]⟩
  linarith

theorem isMaximizer_step (x : Filtration2 L) (a : ℝ) : IsMaximizer ⊤ (fun S => pairing2 (indicator2 S) x) a (x.step a) :=
  ⟨trivial, fun S _ => (step_greatest_maximizer x a S).1⟩

theorem gram_indicator_bot (x : Filtration2 L) : pairing2 (indicator2 ⊥) x = 0 := by rw [indicator_bot, inner_zero_left2]

theorem gram_indicator_le_norm_mul_sqrt (S : L) (x : Filtration2 L) : pairing2 (indicator2 S) x ≤ norm2 x * √(val S) := by
  have := abs_inner_indicator_sub_le S ⊥ x
  rw [gram_indicator_bot, sub_zero, ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le bot_le,
      CompleteValuedLattice.val_bot, sub_zero] at this
  exact (le_abs_self _).trans this

theorem isFiltration_truncated {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ} (hR : 0 ≤ R) :
    IsFiltration fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ → L, t = fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := ⟨_, rfl⟩
  have low : ∀ a ≤ -R, t a = ⊤ := fun a ha => by simp [ht, ha]
  have high : ∀ a > R, t a = ⊥ := fun a ha => by simp [ht, ha.not_ge, show ¬a ≤ -R by linarith]
  have mid : ∀ a, -R < a → a ≤ R → t a = s a := fun a h₁ h₂ => by simp [ht, h₁.not_ge, h₂]
  have hAntitone6 : Antitone t := fun a b hab => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [low a h₁]; exact le_top
    rcases le_or_gt b R with h₂ | h₂
    · rw [mid a h₁ (hab.trans h₂), mid b (h₁.trans_le hab) h₂]; exact anti hab
    · rw [high b h₂]; exact bot_le
  rw [← ht]
  refine ⟨hAntitone6, fun a => le_antisymm (le_iInf₂ fun b hb => hAntitone6 (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (integrable_moments hAntitone6 low high).1, (integrable_moments hAntitone6 low high).2⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · rw [low a h₁]; exact le_top
  rcases le_or_gt a R with h₂ | h₂
  · rw [mid a h₁ h₂, left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨c, hc, hca⟩ := exists_between (max_lt h₁ hb)
    exact iInf₂_le_of_le c hca ((mid c ((le_max_left _ _).trans_lt hc) (hca.le.trans h₂)).trans_le
      (anti ((le_max_right _ _).trans hc.le)))
  · obtain ⟨c, hc, hca⟩ := exists_between h₂
    exact iInf₂_le_of_le c hca ((high c hc).trans_le bot_le)

section Cut
variable {s : ℝ → L} (hd : DegreeConditions P d) (anti : Antitone s) (max : ∀ a, IsMaximizer P d a (s a)) {R : ℝ} {x : Filtration2 L}
  (hx : SupportedIn x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem gram_indicator_le_deg {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    pairing2 (indicator2 (s a)) x ≤ d (s a) ∧ pairing2 (indicator2 (s a)) x - pairing2 (indicator2 ⊤) x ≤ d (s a) - d ⊤ := by
  have hIntervalIntegralEq : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → ∫ b in u..v, val (x.step b) = ∫ b in u..v, val (s b) :=
    fun u v hu huv hvLeR => by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      exact setIntegral_congr_fun measurableSet_Ioc fun b hb => by rw [mid b (hu.trans_lt hb.1) (hb.2.trans hvLeR)]
  constructor
  · have e₁ := maximizer_sub_eq_integral anti max h₂
    have e₂ := maximizer_sub_eq_integral x.anti (isMaximizer_step x) h₂
    have h₃ := (max R).2 ⊥ hd.bot_mem
    have h₄ : pairing2 (indicator2 (s R)) x ≤ R * val (s R) := by
      refine (inner_indicator_mono _ (y := const R) fun b => ?_).trans_eq (by rw [inner_comm, inner_const_left, degree_indicator])
      rcases le_or_gt b R with h | h
      · rw [step_const_of_le h]; exact le_top
      · rw [hx.high b h]; exact bot_le
    rw [hIntervalIntegralEq a R h₁.le h₂ le_rfl, mid a h₁ h₂, mid R (h₁.trans_le h₂) le_rfl] at e₂
    rw [hd.bot, CompleteValuedLattice.val_bot] at h₃
    linarith
  · have e₁ := maximizer_sub_eq_integral anti max h₁.le
    have e₂ := maximizer_sub_eq_integral x.anti (isMaximizer_step x) h₁.le
    rw [hIntervalIntegralEq (-R) a le_rfl h₁.le h₂, mid a h₁ h₂, hx.low _ le_rfl] at e₂
    linarith [(max (-R)).2 ⊤ hd.top_mem]

theorem normFromZero_le_abs_bound (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : Filtration2 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDegree d y ≤ B * norm2 y) : norm2 x ≤ |B| := by
  have mem : ∀ a, x.step a ∈ P := fun a => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hx.low a h₁]; exact hd.top_mem
    rcases le_or_gt a R with h₂ | h₂
    · rw [mid a h₁ h₂]; exact (max a).1
    · rw [hx.high a h₂]; exact hd.bot_mem
  have pos : ∀ a > 0, pairing2 (indicator2 (x.step a)) x ≤ d (x.step a) := fun a ha => by
    rcases le_or_gt a R with h | h
    · rw [mid a (by linarith) h]; exact (gram_indicator_le_deg hd anti max hx mid (by linarith) h).1
    · rw [hx.high a h, gram_indicator_bot, hd.bot]
  have neg : ∀ a ≤ 0, pairing2 (indicator2 (x.step a)) x - pairing2 (indicator2 ⊤) x ≤ d (x.step a) - d ⊤ := fun a ha => by
    rcases le_or_gt a (-R) with h | h
    · rw [hx.low a h, sub_self, sub_self]
    · rw [mid a h (by linarith)]; exact (gram_indicator_le_deg hd anti max hx mid h (by linarith)).2
  have key : ∀ δ (hδ : 0 < δ), pairing2 (x.discretize δ 0 hδ) x ≤ B * norm2 (x.discretize δ 0 hδ) := fun δ hδ => by
    rw [inner_eq_indicator_extension]
    refine (integratedDegree_le_of_step_le (gram_indicator_bot x) hd.bot (hx.finite_range_discretize hδ) (fun a ha => pos _ ?_)
      fun a ha => neg _ ?_).trans (hB _ (hx.finite_range_discretize hδ) fun a => mem _)
    · have : 0 < ⌈(a - 0) / δ⌉ := Int.ceil_pos.2 (by rw [sub_zero]; positivity)
      rw [zero_add]; positivity
    · have : ⌈(a - 0) / δ⌉ ≤ 0 := Int.ceil_nonpos.2 (by rw [sub_zero]; exact div_nonpos_of_nonpos_of_nonneg ha hδ.le)
      rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
  have lim : Tendsto (fun n : ℕ => x.discretize (1 / (n + 1)) 0 Nat.one_div_pos_of_nat) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (dist_discretize_le _ x)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const √(mass2 L)
  have sq : pairing2 x x ≤ B * norm2 x := le_of_tendsto_of_tendsto'
    (((continuous_inner2.comp (Continuous.prodMk_left x)).tendsto x).comp lim) ((lim.dist tendsto_const_nhds).const_mul B)
    fun n => key _ _
  rw [inner_self] at sq
  nlinarith [le_abs_self B, normOf_nonneg x, abs_nonneg B]
end Cut

theorem integrableOn_moments_of_bounded {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → Filtration2 L} (hx : ∀ n, norm2 (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧ IntegrableOn (fun a => a * (mass2 L - val (s a))) (Iio 0) := by
  have ev : ∀ a, ∀ᶠ n in atTop, (x n).step a = s a := fun a => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
    exact mid n a (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
  have hValMeasurable : ∀ t : ℝ → L, Antitone t → Measurable fun a => val (t a) := fun t ht =>
    Antitone.measurable fun a b h => val_mono (ht h)
  have hMeasurableEstimate : ∀ (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ), (∀ n, Measurable (F n)) → Measurable G → (∀ a > 0, 0 ≤ G a) →
      (∀ a, ∀ᶠ n in atTop, F n a = G a) →
      (∀ n, ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a) ≤ ENNReal.ofReal (norm2 (x n) ^ 2)) → IntegrableOn G (Ioi 0) :=
    fun F G hF hG pos ev bound => by
      refine ⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi pos)).2 (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C ^ 2)))⟩
      calc ∫⁻ a in Ioi 0, ENNReal.ofReal (G a) = ∫⁻ a in Ioi 0, liminf (fun n => ENNReal.ofReal (F n a)) atTop :=
            lintegral_congr fun a => ((tendsto_const_nhds.congr' ((ev a).mono fun n hn => by rw [hn])).liminf_eq).symm
        _ ≤ liminf (fun n => ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a)) atTop :=
            lintegral_liminf_le fun n => (hF n).ennreal_ofReal
        _ ≤ ENNReal.ofReal (C ^ 2) := liminf_le_of_frequently_le' (.of_forall fun n => (bound n).trans
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (normOf_nonneg _) (hx n) 2)))
  refine ⟨hMeasurableEstimate (fun n a => a * val ((x n).step a)) _ (fun n => measurable_id.mul (hValMeasurable _ (x n).anti))
    (measurable_id.mul (hValMeasurable _ anti)) (fun a ha => mul_nonneg ha.le (val_nonneg _))
    (fun a => (ev a).mono fun n hn => by rw [hn]) fun n => upper_tail_le_normFromZero_sq _, ?_⟩
  have neg := hMeasurableEstimate (fun n a => a * (mass2 L - val ((x n).step (-a)))) (fun a => a * (mass2 L - val (s (-a))))
    (fun n => measurable_id.mul (((hValMeasurable _ (x n).anti).comp measurable_neg).const_sub _))
    (measurable_id.mul (((hValMeasurable _ anti).comp measurable_neg).const_sub _))
    (fun a ha => mul_nonneg ha.le (sub_nonneg.2 (val_le_total _)))
    (fun a => (ev (-a)).mono fun n hn => by rw [hn]) fun n => lower_tail_le_normFromZero_sq _
  rw [← neg_zero] at neg
  simpa using neg.comp_neg_Iio.neg

section Max
variable (hd : DegreeConditions P d) {h : Filtration2 L} (max : ∀ a, IsMaximizer P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem deg_le_gram_indicator {S : L} (hS : S ∈ P) : d S ≤ pairing2 (indicator2 S) h := by
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.inf_mem hS (max b).1
  have anti : Antitone fun b => val (S ⊓ h.step b) := fun a b e => val_mono (inf_le_inf_left S (h.anti e))
  have hIncrementLe : ∀ x y, x ≤ y → y * val (S ⊓ h.step y) - d (S ⊓ h.step y) - (x * val (S ⊓ h.step x) - d (S ⊓ h.step x)) ≤
      (y - x) * val (S ⊓ h.step x) := fun x y hxy => by
    have h₁ := hd.sup _ (mem x) _ (max y).1
    have h₂ := (max y).2 _ (P.sup_mem (mem x) (max y).1)
    have h₃ := ValuedLattice.val_sup_add_val_inf2 (S ⊓ h.step x) (h.step y)
    rw [inf_assoc, inf_eq_right.2 (h.anti hxy)] at h₁ h₃
    rw [eq_sub_of_add_eq h₃] at h₂
    linarith
  have bound : ∀ n : ℕ, d S ≤ |B| * √(val (h.step n)) +
      ∫ b in (-n : ℝ)..n, (val (S ⊓ h.step b) - if b ≤ 0 then val S else 0) := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h₁ := sub_le_integral_of_antitone (V := fun b => b * val (S ⊓ h.step b) - d (S ⊓ h.step b)) anti
      (show (-n : ℝ) ≤ n by linarith) hIncrementLe
    have h₂ := hd.sup _ hS _ (max (-n)).1
    have h₃ := (max (-n)).2 _ (P.sup_mem hS (max (-n)).1)
    have h₄ : d (S ⊓ h.step n) ≤ |B| * √(val (h.step n)) := (hB _ (mem n)).trans (mul_le_mul (le_abs_self B)
      (Real.sqrt_le_sqrt (val_mono inf_le_right)) (Real.sqrt_nonneg _) (abs_nonneg B))
    have h₅ := mul_nonneg hn (val_nonneg (S ⊓ h.step n))
    have hAntitone6 : Antitone fun b : ℝ => if b ≤ 0 then val S else 0 := fun a b e => by
      dsimp only
      split_ifs with hb ha ha
      exacts [le_rfl, absurd (e.trans hb) ha, val_nonneg S, le_rfl]
    have h₆ : ∫ b in (-n : ℝ)..n, (if b ≤ 0 then val S else 0) = n * val S := by
      have e : (fun b : ℝ => if b ≤ 0 then val S else 0) = (Iic 0).indicator fun _ => val S := by
        ext b; simp [indicator]
      rw [intervalIntegral.integral_of_le (by linarith), e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        min_eq_right hn, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [eq_sub_of_add_eq (ValuedLattice.val_sup_add_val_inf2 S (h.step (-n)))] at h₃
    rw [intervalIntegral.integral_sub anti.intervalIntegrable hAntitone6.intervalIntegrable, h₆]
    linarith
  have lim := (((tendsto_val_step_atTop h).sqrt).const_mul |B|).add (intervalIntegral_tendsto_integral
    (integrable_centered_val_inf_step S h) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    tendsto_natCast_atTop_atTop)
  rw [Real.sqrt_zero, mul_zero, zero_add, ← inner_indicator_eq_integral] at lim
  exact ge_of_tendsto' lim bound

omit hB in
theorem gram_indicator_step_le_deg (a : ℝ) : pairing2 (indicator2 (h.step a)) h ≤ d (h.step a) := by
  have lim := (((tendsto_val_step_atTop h).sqrt).const_mul (norm2 h)).const_add (d (h.step a))
  rw [Real.sqrt_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn
  have e₁ := maximizer_sub_eq_integral h.anti max hn
  have e₂ := maximizer_sub_eq_integral h.anti (isMaximizer_step h) hn
  have h₃ := (max n).2 ⊥ hd.bot_mem
  have h₄ := gram_indicator_le_norm_mul_sqrt (h.step n) h
  have h₅ := mul_nonneg (n.cast_nonneg (α := ℝ)) (val_nonneg (h.step n))
  rw [hd.bot, CompleteValuedLattice.val_bot] at h₃
  linarith
end Max

theorem deg_le_bound_mul_sqrt (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : Filtration2 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDegree d y ≤ B * norm2 y) {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have := hB (indicator2 S) (finite_range_boolIndicator S) fun a => by rw [step_indicator]; split_ifs <;> assumption
  rwa [integratedDegree_boolIndicator h0, ← Real.sqrt_sq (normOf_nonneg _), norm_indicator_sq] at this

theorem DegreeConditions.exists_filtration_ultralimit (hd : DegreeConditions P d) {B : ℝ}
    (hB : ∀ y : Filtration2 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDegree d y ≤ B * norm2 y) :
    ∃ h : Filtration2 L, (∀ S ∈ P, d S ≤ pairing2 (indicator2 S) h) ∧ (∀ a, h.step a ∈ P ∧ d (h.step a) =
        pairing2 (indicator2 (h.step a)) h) ∧
      norm2 h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.exists_maximizing_filtration
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  let x : ℕ → Filtration2 L := fun n => .of_dist_le2 _ (isFiltration_truncated anti left (pos n).le)
  have hStepProperties : ∀ n, SupportedIn (x n) (n + 1) := fun n => ⟨fun a ha => ite_eq_left ha, fun a ha =>
    (ite_eq_right (by linarith [pos n])).trans (ite_eq_right ha.not_ge)⟩
  have mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a := fun n a h₁ h₂ =>
    (ite_eq_right h₁.not_ge).trans (ite_eq_left h₂)
  have norm : ∀ n, norm2 (x n) ≤ |B| := fun n => normFromZero_le_abs_bound hd anti max (hStepProperties n) (mid n) (pos n) hB
  have int := integrableOn_moments_of_bounded anti norm mid
  let h : Filtration2 L := ⟨s, anti, left, top, bot, int.1, int.2⟩
  have le : ∀ S ∈ P, d S ≤ pairing2 (indicator2 S) h := fun S hS =>
    deg_le_gram_indicator (h := h) hd max (fun _ => deg_le_bound_mul_sqrt hd.bot hd.bot_mem hd.top_mem hB) hS
  refine ⟨h, le, fun a => ⟨(max a).1, (le _ (max a).1).antisymm (gram_indicator_step_le_deg (h := h) hd max a)⟩, ?_⟩
  have cut : ∀ n : ℕ, h.truncate2 (n + 1 : ℕ) = x n := fun n => by
    ext a
    rw [step_truncate, NNReal.coe_natCast, Nat.cast_succ]
  have lim := ((tendsto_dist_truncate h).comp (tendsto_add_atTop_nat 1)).add_const |B|
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun n => ?_
  rw [Function.comp_apply, cut]
  exact (dist_triangle h (x n) 0).trans (add_le_add le_rfl (norm n))

end FiltrationCost
end AuxiliaryTheory
