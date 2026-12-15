/- Reading edition
Collects small helper facts on Levi traces, smoothness downgrades and ball membership,
then assembles a plurisubharmonicity consequence from mollification and disc mean value
inputs on balls in ℂⁿ.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.B.BallScalingCoveringBounds
import P.Hyperbolicity.R.RadialMollificationBoundsAndLimits
import P.Hyperbolicity.L.LeviTraceLocalMassBound
import P.Hyperbolicity.M.MollifiedLeviTrace
import P.Hyperbolicity.M.MollifierSubharmonicEstimate

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

open ArithmeticCore.Hyperbolic2.LeviEnergyComparison ArithmeticCore.Hyperbolic2.RadialMollification ArithmeticCore.Hyperbolic2.LeviTraceMassBound ArithmeticCore.Hyperbolic2.MollifiedLeviTrace ArithmeticCore.Hyperbolic2.MollifierSubharmonicEstimate


private theorem limit_le_of_frequently_le {u : ℕ → ℝ} {L c : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∃ᶠ k in atTop, u k ≤ c) : L ≤ c := by
  by_contra hc
  replace hc := not_le.1 hc
  obtain ⟨k, hkFreq, hkLt⟩ := (h.and_eventually (hu.eventually (lt_mem_nhds hc))).exists
  linarith

private theorem levi_trace_congr_of_eventuallyEq {n : ℕ} {f g : ComplexVec n → ℝ} {z : ComplexVec n} (h : f =ᶠ[𝓝 z] g) :
    leviTrace f z = leviTrace g z := by
  unfold leviTrace leviForm2
  rw [h.fderiv.fderiv_eq]

private theorem ennreal_mul_le_mul_left {a c : ENNReal} (h : a ≤ c) (d : ENNReal) : d * a ≤ d * c := by
  gcongr

private theorem contDiffAt_two_of_smooth {n : ℕ} {f : ComplexVec n → ℝ} {x : ComplexVec n} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ 2 f x :=
  h.of_le (by norm_num)

private theorem levi_trace_nonneg_of_levi_nonneg {n : ℕ} {f : ComplexVec n → ℝ} {x : ComplexVec n} (h : ∀ v, 0 ≤ leviForm2 f x v) :
    0 ≤ leviTrace f x :=
  Finset.sum_nonneg fun _ _ => h _

private theorem mem_ball_of_dist_lt_of_le {n : ℕ} {x y : ComplexVec n} {a c : ℝ} (h : dist x y < a) (hac : a ≤ c) :
    x ∈ ball y c := lt_of_lt_of_le h hac

theorem regularized_levi_trace_bound_step : LeftBaseConditionStep := by
  intro hL hG hS n y₀ r b w ρ hr hw hb hρ
  obtain ⟨hconv, hEstimate⟩ := (hS n).2 (ball y₀ r) w ρ isOpen_ball hw hρ
  obtain ⟨C₂, hCTwoPos, hC₂⟩ :=
    exists_leviTrace_integral_bound y₀ (r₁ := 4 * r / 5) (r₂ := 9 * r / 10) (by positivity) (by linarith)
  obtain ⟨C₃, hCThree⟩ := mollify_sub_le_of_levi_trace_average hL hG hρ
  obtain ⟨C₄, hCFourPos, hCFour⟩ := leviTrace_mollify_le_average hρ
  have hcb : ∀ (x : ComplexVec n) (c t : ℝ), dist x y₀ < c → c + t ≤ r → closedBall x t ⊆ ball y₀ r := by
    intro x c t hx hct z hz
    rw [mem_ball]
    rw [mem_closedBall] at hz
    linarith [dist_triangle z x y₀]
  set K : ENNReal := ENNReal.ofReal (3 ^ (2 * n)) * (ENNReal.ofReal b * C₂) with hK
  have hKNeTop : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCTwoPos)
  set B : Set (ComplexVec n) := ball y₀ (r / 2) with hB
  have hBPos : 0 < volume B := isOpen_ball.measure_pos _ (nonempty_ball.2 (by positivity))
  have hBNeTop : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hBRealPos : 0 < (volume B).toReal := ENNReal.toReal_pos hBPos.ne' hBNeTop
  set Λ : ℝ := (K.toReal + 1) / (volume B).toReal with hΛ
  have hLamPos : 0 < Λ := by positivity
  have hKLt : K < ENNReal.ofReal Λ * volume B := by
    have h1 : ENNReal.ofReal Λ * volume B = ENNReal.ofReal (K.toReal + 1) := by
      rw [← ENNReal.ofReal_toReal hBNeTop, ← ENNReal.ofReal_mul hLamPos.le, hΛ, div_mul_cancel₀ _ hBRealPos.ne']
    rw [h1]
    calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hKNeTop).symm
      _ < ENNReal.ofReal (K.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  set Λ₂ : ℝ := (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ).toReal with hBetaPowLeLambda
  have hProdNeTop : C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hCFourPos ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  set Λ' : ℝ := max (C₃ * Λ) Λ₂ with hLambdaBound
  set ε : ℕ → ℝ := fun k => r / (200 * ((k : ℝ) + 1)) with hε
  have hEpsPos : ∀ k, 0 < ε k := fun k => by positivity
  have hEpsLe : ∀ k, ε k ≤ r / 200 := fun k => by
    simp only [hε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hEpsTendsto : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => hEpsPos k⟩
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  set v : ℕ → ComplexVec n → ℝ := fun k => convolve ρ (ε k) w with hWitness
  have hLocalBound : ∀ k, ∀ x : ComplexVec n, dist x y₀ < 9 * r / 10 →
      ContDiffAt ℝ ∞ (v k) x ∧ w x ≤ v k x ∧ ∀ u, 0 ≤ leviForm2 (v k) x u := fun k x hx =>
    hEstimate (ε k) (hEpsPos k) x (hcb x _ _ hx (by linarith [hEpsLe k]))
  set f : ℕ → ComplexVec n → ENNReal :=
    fun k => (ball y₀ (4 * r / 5)).indicator fun z => ENNReal.ofReal (leviTrace (v k) z) with hf
  set badSet : ℕ → Set (ComplexVec n) := fun k => {y | y ∈ B ∧ ∃ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
    ENNReal.ofReal Λ * volume (ball y τ) < ∫⁻ z in ball y τ, f k z} with hBadDef
  have hBadVolume : ∀ k, ENNReal.ofReal Λ * volume (badSet k) ≤ K := by
    intro k
    refine (volume_le_of_local_average_exceeds (f k) (badSet k) _ _ fun y hy => hy.2).trans
      (ennreal_mul_le_mul_left ?_ _)
    rw [lintegral_indicator measurableSet_ball]
    refine hC₂ b (v k) (fun x hx => contDiffAt_two_of_smooth (hLocalBound k x hx).1) (fun x hx => ?_)
      (fun x hx => levi_trace_nonneg_of_levi_nonneg (hLocalBound k x hx).2.2)
    refine abs_mollify_le_of_ball_bound hρ (hEpsPos k) fun z hz => hb z ?_
    exact ball_subset_closedBall.trans (hcb x _ _ (mem_ball.1 hx) (by linarith [hEpsLe k])) hz
  refine ⟨Λ', ?_⟩
  set G : Set (ComplexVec n) := {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    convolve ρ s w y ≤ w y + Λ' * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), leviTrace (convolve ρ s w) z ≤ Λ'}
    with hGEq2
  have key : ∀ y ∈ B, y ∉ G → ∀ᶠ k in atTop, y ∈ badSet k := by
    intro y hy hyAux
    have hyr : dist y y₀ < r / 2 := hy
    by_contra hRealization
    rw [Filter.not_eventually] at hRealization
    apply hyAux
    refine ⟨hy, fun s hs => ?_⟩
    obtain ⟨hs0, hs1⟩ := hs
    have hFreqSmall : ∃ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
        ∫⁻ z in ball y τ, ENNReal.ofReal (leviTrace (v k) z) ≤ ENNReal.ofReal Λ * volume (ball y τ) := by
      refine hRealization.mono fun k hk τ hτ => ?_
      have hsub : ball y τ ⊆ ball y₀ (4 * r / 5) :=
        ball_subset_ball' (by linarith [hτ.2, hyr.le])
      rw [← setLIntegral_congr_fun measurableSet_ball
        (fun z hz => indicator_of_mem (hsub hz) (fun z => ENNReal.ofReal (leviTrace (v k) z)))]
      by_contra hlt
      replace hlt := not_le.1 hlt
      exact hk ⟨hy, τ, hτ, hlt⟩
    constructor
    · have hlim : Tendsto (fun k => convolve ρ s (v k) y - v k y) atTop
          (𝓝 (convolve ρ s w y - w y)) := by
        have h1 : (fun k => convolve ρ s (v k) y) = fun k => convolve ρ (ε k) (convolve ρ s w) y :=
          funext fun k => mollify_comm_of_closedBall_subset hρ isOpen_ball hw.1.1 hb hs0 (hEpsPos k)
            (hcb y _ _ hyr (by linarith [hEpsLe k]))
        have h2 : Tendsto (fun k => convolve ρ s (v k) y) atTop (𝓝 (convolve ρ s w y)) := by
          rw [h1]
          refine (tendsto_mollify_of_continuousOn hρ (δ := r / 10) (by positivity) ?_).comp hEpsTendsto
          intro x hx
          have hx' : dist x y₀ < 6 * r / 10 := by linarith [dist_triangle x y y₀, mem_ball.1 hx]
          exact (hEstimate s hs0 x (hcb x _ _ hx' (by linarith))).1.continuousAt.continuousWithinAt
        exact h2.sub ((hconv y (ball_subset_ball (by linarith) hy)).comp hEpsTendsto)
      have hle := limit_le_of_frequently_le hlim (hFreqSmall.mono fun k hk => hCThree (v k) y s Λ hs0 hLamPos.le
        (fun z hz => contDiffAt_two_of_smooth (hLocalBound k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).1)
        (fun z hz => (hLocalBound k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).2.2)
        (fun τ hτ => hk τ ⟨hτ.1, by linarith [hτ.2]⟩))
      have h2 : C₃ * s ^ 2 * Λ ≤ Λ' * s ^ 2 := by
        have := le_max_left (C₃ * Λ) Λ₂
        nlinarith [sq_nonneg s]
      linarith
    · intro z hz
      have hzy : dist z y < 10 * s := hz
      have hFreqBound : ∃ᶠ k in atTop, leviTrace (convolve ρ s (v k)) z ≤ Λ₂ := by
        refine hFreqSmall.mono fun k hk => ?_
        have hV0 : volume (ball z s) ≠ 0 := (isOpen_ball.measure_pos _ (nonempty_ball.2 hs0)).ne'
        have hBallNeTop : volume (ball z s) ≠ ⊤ := measure_ball_lt_top.ne
        have h1 := hCFour (v k) z s hs0
          (fun x hx => contDiffAt_two_of_smooth (hLocalBound k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).1)
          (fun x hx => levi_trace_nonneg_of_levi_nonneg (hLocalBound k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).2.2)
        have h2 : ∫⁻ x in ball z s, ENNReal.ofReal (leviTrace (v k) x) ≤
            ENNReal.ofReal Λ * volume (ball y (11 * s)) :=
          (lintegral_mono_set (ball_subset_ball' (by linarith))).trans
            (hk (11 * s) ⟨by positivity, by linarith⟩)
        have h3 : volume (ball y (11 * s)) = ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s) := by
          rw [volume_ball_mul_radius y (by norm_num) hs0, Measure.addHaar_ball_center volume y,
            Measure.addHaar_ball_center volume z]
        rw [h3] at h2
        have h4 : ENNReal.ofReal (leviTrace (convolve ρ s (v k)) z) * volume (ball z s) ≤
            (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ) * volume (ball z s) := by
          calc _ ≤ _ := h1
            _ ≤ C₄ * (ENNReal.ofReal Λ * (ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s))) :=
              ennreal_mul_le_mul_left h2 _
            _ = _ := by ring
        exact (ENNReal.ofReal_le_iff_le_toReal hProdNeTop).1 ((ENNReal.mul_le_mul_iff_left hV0 hBallNeTop).1 h4)
      have hlim : Tendsto (fun k => leviTrace (convolve ρ s (v k)) z) atTop
          (𝓝 (leviTrace (convolve ρ s w) z)) := by
        have heq : ∀ k, leviTrace (convolve ρ s (v k)) z =
            convolve ρ (ε k) (leviTrace (convolve ρ s w)) z := by
          intro k
          rw [levi_trace_congr_of_eventuallyEq (g := convolve ρ (ε k) (convolve ρ s w)) ?_,
            leviTrace_mollify_comm hρ (hEpsPos k) (fun x hx => contDiffAt_two_of_smooth (hEstimate s hs0 x
              (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx, hEpsLe k])
                (by linarith))).1)]
          filter_upwards [ball_mem_nhds z (show 0 < r / 100 by positivity)] with x hx
          exact mollify_comm_of_closedBall_subset hρ isOpen_ball hw.1.1 hb hs0 (hEpsPos k)
            (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])
              (by linarith [hEpsLe k]))
        simp_rw [heq]
        refine (tendsto_mollify_of_continuousOn hρ (δ := r / 100) (by positivity)
          (continuousOn_leviTrace isOpen_ball fun x hx => contDiffAt_two_of_smooth (hEstimate s hs0 x ?_).1)).comp hEpsTendsto
        exact hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx]) (by linarith)
      exact (limit_le_of_frequently_le hlim hFreqBound).trans (le_max_right _ _)
  set A : ℕ → Set (ComplexVec n) := fun N => ⋂ k, ⋂ (_ : N ≤ k), badSet k with hA
  have hAMono : Monotone A := by
    intro N M hNM y hy
    simp only [hA, mem_iInter] at hy ⊢
    exact fun k hk => hy k (hNM.trans hk)
  have hcover : B ⊆ G ∪ ⋃ N, A N := by
    intro y hy
    by_cases hyAux : y ∈ G
    · exact Or.inl hyAux
    right
    obtain ⟨N, hN⟩ := eventually_atTop.1 (key y hy hyAux)
    exact mem_iUnion.2 ⟨N, by simp only [hA, mem_iInter]; exact fun k hk => hN k hk⟩
  have hUnion : ENNReal.ofReal Λ * volume (⋃ N, A N) ≤ K := by
    rw [hAMono.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun N => (ennreal_mul_le_mul_left (measure_mono fun y hy => ?_) _).trans (hBadVolume N)
    simp only [hA, mem_iInter] at hy
    exact hy N le_rfl
  intro hAssume
  have hVolLeUnion : volume B ≤ volume (⋃ N, A N) :=
    calc volume B ≤ volume (G ∪ ⋃ N, A N) := measure_mono hcover
      _ ≤ volume G + volume (⋃ N, A N) := measure_union_le _ _
      _ = volume (⋃ N, A N) := by rw [hAssume, zero_add]
  exact lt_irrefl _ (hKLt.trans_le ((ennreal_mul_le_mul_left hVolLeUnion _).trans hUnion))


end ArithmeticCore.Hyperbolic2
