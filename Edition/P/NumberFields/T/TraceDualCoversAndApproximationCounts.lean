/- Reading edition
Constructs bounded finite covers for trace integrality conditions using dual bases and
discriminant estimates, then combines covering and separation bounds to count
approximations.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

private theorem infinite_place_le_house15 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (x : F) : w x ≤ house x := by
  rw [← w.norm_embedding_eq x]
  exact norm_embedding_le_house x w.embedding

private theorem house_le_of_infinite_places_le {F : Type} [Field F] [NumberField F] {x : F}
    {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h _

private theorem log_root_discriminant_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem two_le_ideal_approximation_constant (F : Type) [Field F] [NumberField F] :
    2 ≤ idealApproximationConstant F := by
  unfold idealApproximationConstant
  have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (log_root_discriminant_nonneg F)
  have h3 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ h1
  nlinarith

private theorem finite_integers_of_house_le (hb : houseBallCardLowerBound) (F : Type) [Field F] [NumberField F]
    {R : ℝ} (hR : 0 < R) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  by_contra h
  have hc := hb F R hR.le
  rw [Set.Infinite.ncard h, Nat.cast_zero] at hc
  have hμ := two_le_ideal_approximation_constant F
  have : 0 < (R / (4 * idealApproximationConstant F)) ^ finrank ℚ F := by positivity
  linarith

private theorem le_exp_neg_pos_log_of_mul_le {a r R ε : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hε : 0 < ε)
    (h1 : a ≤ R) (h2 : a * r ≤ 2 * ε) :
    a ≤ 2 * R * Real.exp (-Real.posLog (R * r / ε)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rcases le_or_gt (R * r / ε) 1 with h | h
  · rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (by positivity)]; exact h),
      Real.exp_zero]
    linarith
  · rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact h.le),
      Real.exp_log (by linarith), mul_div_assoc', div_le_iff₀ hε]
    nlinarith [mul_le_mul_of_nonneg_left h2 hR]

private theorem scaled_error_lt_exp_neg {L D ε : ℝ} (hL : 0 ≤ L) (hD : 2 * L + 5 ≤ D)
    (hε : ε ≤ Real.exp (-9 * D)) : 8 * Real.exp (7 * D) * ε < Real.exp (-L) := by
  have h1 : Real.exp (10 + 7 * D + -9 * D) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_add] at h1
  have h2 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
  have h3 : 0 < Real.exp (7 * D) * Real.exp (-9 * D) := by positivity
  have h4 : Real.exp (7 * D) * ε ≤ Real.exp (7 * D) * Real.exp (-9 * D) :=
    mul_le_mul_of_nonneg_left hε (Real.exp_pos _).le
  nlinarith

private theorem quadratic_factor_mul_exp_lt {A μ L D : ℝ} (hA : 2 ≤ A) (hμ : 2 ≤ μ) (hL : 0 ≤ L)
    (hD : 2 * Real.log A + 2 * (Real.log (3 * μ) + L) + 5 ≤ D) :
    A ^ 2 * (1 + 8 * Real.exp (6 * D)) < Real.exp (7 * D) / 2 / (4 * μ) := by
  have hAPos : 0 < A := by linarith
  have h3μ : 0 < 3 * μ := by linarith
  have hSqProductExpLe : A * A * (3 * μ * (3 * μ)) * Real.exp 5 ≤ Real.exp D := by
    have h := Real.exp_le_exp.mpr (show (Real.log A + Real.log A) +
      (Real.log (3 * μ) + Real.log (3 * μ)) + 5 ≤ D by linarith)
    simp only [Real.exp_add, Real.exp_log hAPos, Real.exp_log h3μ] at h
    linarith
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have hμA : 0 < μ * A ^ 2 := by positivity
  have s1 : A * A * (3 * μ * (3 * μ)) * 6 ≤ A * A * (3 * μ * (3 * μ)) * Real.exp 5 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have s2 : 72 * μ * A ^ 2 < A * A * (3 * μ * (3 * μ)) * 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hμ hμA.le]
  have hLogANonneg := Real.log_nonneg (show (1 : ℝ) ≤ A by linarith)
  have hLogThreeMuNonneg := Real.log_nonneg (show (1 : ℝ) ≤ 3 * μ by linarith)
  have hE : 1 ≤ Real.exp (6 * D) := Real.one_le_exp (by linarith)
  have hSqExpProductLe : A ^ 2 * (1 + 8 * Real.exp (6 * D)) * (2 * (4 * μ)) ≤
      72 * μ * A ^ 2 * Real.exp (6 * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 8 * μ * A ^ 2)]
  have hScaledExpLt : 72 * μ * A ^ 2 * Real.exp (6 * D) < Real.exp D * Real.exp (6 * D) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  rw [div_div, lt_div_iff₀ (by positivity), show 7 * D = D + 6 * D by ring, Real.exp_add]
  linarith

section Dual
variable {F : Type} [Field F] [NumberField F]

private theorem trace_integral_mul_integer {ι : Type} (b : ι → 𝓞 F) (x : 𝓞 F) {z : F}
    (hz : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) z) : hasIntegralTracePairings b ((x : F) * z) := fun i => by
  obtain ⟨m, hm⟩ := hz (x * b i)
  exact ⟨m, by rw [← hm]; congr 1; simp only [id]; push_cast; ring⟩

private theorem trace_integral_add {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : hasIntegralTracePairings b x)
    (hy : hasIntegralTracePairings b y) : hasIntegralTracePairings b (x + y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem trace_integral_sub {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : hasIntegralTracePairings b x)
    (hy : hasIntegralTracePairings b y) : hasIntegralTracePairings b (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

end Dual

private theorem approximation_count_le_of_cover (hb : houseBallCardLowerBound) (hi : idealBoxCardUpperBound) (hn : traceDualApproximationCountBound)
    (hm : commonTraceDualApproximationStatement) {F : Type} [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (T : Finset F) (hT : ∀ l, hasIntegralTracePairings b l → ∃ t ∈ T, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (l - t))
    (t : F) {D ε : ℝ} (hε : 0 < ε)
    (hEpsSmall5 : 8 * Real.exp (7 * D) * ε < Real.exp (-logRootDiscriminant F))
    (hNotSmall2 : ¬ hasBoundedDenominatorApproximation t (Real.exp (7 * D)) ε D) :
    (({s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      nearTraceDual b ((s : F) * t) ε}.ncard : ℕ) : ℝ) ≤
      T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
  have hExpSevenDPos : 0 < Real.exp (7 * D) := Real.exp_pos _
  have h1 := hn F b T t (Real.exp (7 * D) / 2) ε hT
  rw [show 2 * (Real.exp (7 * D) / 2) = Real.exp (7 * D) by ring] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  obtain ⟨y, I, hI, hmem, hIdealSpec⟩ :=
    hm F t (Real.exp (7 * D)) (2 * ε) hExpSevenDPos.le (by positivity) (by linarith)
  set ρ : InfinitePlace F → ℝ := fun w =>
    2 * Real.exp (7 * D) * Real.exp (-Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) with hρ
  have hRhoNonneg : ∀ w, 0 ≤ ρ w := fun w => by positivity
  have hRhoLe : ∀ w, ρ w ≤ 2 * Real.exp (7 * D) := fun w =>
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr Real.posLog_nonneg))
  have hsub : {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) ∧ ∃ η,
      hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * t - η) ≤ 2 * ε} ⊆
      {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} := by
    rintro s ⟨hs, hη⟩
    obtain ⟨target, hst⟩ := hIdealSpec s hs hη
    refine ⟨target, fun w => le_exp_neg_pos_log_of_mul_le (by positivity) hExpSevenDPos.le hε
      ((infinite_place_le_house15 w _).trans hs) ?_⟩
    rw [← map_mul]
    exact (infinite_place_le_house15 w _).trans hst
  have hfin : {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.Finite :=
    (finite_integers_of_house_le hb F (R := 2 * Real.exp (7 * D)) (by positivity)).subset fun s hs =>
      house_le_of_infinite_places_le fun w => (hs.2 w).trans (hRhoLe w)
  have hN : (0 : ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hRankDMulLt : (finrank ℚ F : ℝ) * D < Real.log (Ideal.absNorm I) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε) := by
    by_contra hle
    exact hNotSmall2 ⟨y, I, hI, hmem, not_lt.mp hle⟩
  have hRhoProdEq : ∏ w, ρ w ^ w.mult = (2 * Real.exp (7 * D)) ^ finrank ℚ F *
      Real.exp (-∑ w : InfinitePlace F,
        w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) := by
    rw [hρ, Finset.prod_congr rfl (fun w _ => mul_pow _ _ _), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Finset.prod_congr rfl (fun w _ => (Real.exp_nat_mul _ _).symm), ← Real.exp_sum,
      ← Finset.sum_neg_distrib]
    simp only [mul_neg]
  have hRhoProdDivNormLe : (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) ≤
      (2 * Real.exp (6 * D)) ^ finrank ℚ F := by
    have e1 : (2 * Real.exp (6 * D)) ^ finrank ℚ F = (2 * Real.exp (7 * D)) ^ finrank ℚ F *
        Real.exp (-((finrank ℚ F : ℝ) * D)) := by
      rw [show -((finrank ℚ F : ℝ) * D) = (finrank ℚ F : ℝ) * (-D) by ring, Real.exp_nat_mul,
        ← mul_pow, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hRhoProdEq, div_le_iff₀ hN, e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_log hN, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hRankNe : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hRhoProdDivNormNonneg : 0 ≤ (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) :=
    div_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (hRhoNonneg w) _) (Nat.cast_nonneg _)
  have hRhoRatioRootLe : ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹) ≤
      2 * Real.exp (6 * D) := by
    calc _ ≤ ((2 * Real.exp (6 * D)) ^ finrank ℚ F) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow hRhoProdDivNormNonneg hRhoProdDivNormLe (by positivity)
      _ = _ := Real.pow_rpow_inv_natCast (by positivity) hRankNe
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans
    ((hi F I ρ hI hRhoNonneg).trans (pow_le_pow_left₀ (by positivity) ?_ _))
  linarith

theorem assemble_approximation_count_bound : traceDualMultiplierReduction := by
  intro hb hc hi hn hm F _ _ b G D ε hG hbG hD hε hExtraCondition
  classical
  obtain ⟨T, hTCondition, hTBound, hT⟩ := hc F b G hbG
  have hL := log_root_discriminant_nonneg F
  have hμ := two_le_ideal_approximation_constant F
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hRankNe : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hA : 2 ≤ 2 * (finrank ℚ F : ℝ) * G := by nlinarith
  have hLogTwoRankGNonneg := Real.log_nonneg (show (1 : ℝ) ≤ 2 * finrank ℚ F * G by linarith)
  have hLogThreeFactorNonneg := Real.log_nonneg (show (1 : ℝ) ≤ 3 * idealApproximationConstant F by linarith)
  unfold logApproximationScale at hD
  have hEpsSmall5 : 8 * Real.exp (7 * D) * ε < Real.exp (-logRootDiscriminant F) :=
    scaled_error_lt_exp_neg hL (by linarith) hExtraCondition
  set badLocus := T.filter (fun t => ¬ hasBoundedDenominatorApproximation t (Real.exp (7 * D)) ε D) with hNotSmall2
  have hex : ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      ∀ t ∈ badLocus, ¬ nearTraceDual b ((s : F) * t) ε := by
    by_contra hcon
    push Not at hcon
    have hfin := finite_integers_of_house_le hb F (R := Real.exp (7 * D) / 2) (by positivity)
    set S : F → Set (𝓞 F) := fun t =>
      {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧ nearTraceDual b ((s : F) * t) ε} with hS
    have hFinsetSubsetBiUnion : hfin.toFinset ⊆ badLocus.biUnion (fun t => hfin.toFinset.filter (· ∈ S t)) := by
      intro s hs
      obtain ⟨t, ht, hst⟩ := hcon s (hfin.mem_toFinset.mp hs)
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hs, hfin.mem_toFinset.mp hs, hst⟩⟩
    have hFilterCardLe : ∀ t ∈ badLocus, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) ≤
        T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
      intro t ht
      have heq : ((hfin.toFinset.filter (· ∈ S t) : Finset (𝓞 F)) : Set (𝓞 F)) = S t := by
        ext s
        rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      rw [← Set.ncard_coe_finset, heq]
      exact approximation_count_le_of_cover hb hi hn hm b T hT t hε hEpsSmall5 (Finset.mem_filter.mp ht).2
    have hball := hb F (Real.exp (7 * D) / 2) (by positivity)
    rw [Set.ncard_eq_toFinset_card _ hfin] at hball
    have hCardLeBadMul : (hfin.toFinset.card : ℝ) ≤
        badLocus.card * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) := by
      calc (hfin.toFinset.card : ℝ)
          ≤ ((badLocus.biUnion (fun t => hfin.toFinset.filter (· ∈ S t))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hFinsetSubsetBiUnion
        _ ≤ ∑ t ∈ badLocus, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ badLocus, (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
            Finset.sum_le_sum hFilterCardLe
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hBadCardLe : (badLocus.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_filter_le _ _
    have hY : (0 : ℝ) ≤ (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by positivity
    have hBadCardMulLe : (badLocus.card : ℝ) * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) ≤
        ((2 * finrank ℚ F * G) ^ 2 * (1 + 8 * Real.exp (6 * D))) ^ finrank ℚ F := by
      calc _ ≤ (2 * (finrank ℚ F : ℝ) * G) ^ finrank ℚ F *
            ((2 * finrank ℚ F * G) ^ finrank ℚ F * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
            mul_le_mul (hBadCardLe.trans hTCondition) (mul_le_mul_of_nonneg_right hTCondition hY)
              (by positivity) (by positivity)
        _ = _ := by
            have e : ∀ (a y : ℝ) (n : ℕ), a ^ n * (a ^ n * y ^ n) = (a ^ 2 * y) ^ n := by
              intro a y n
              rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
              ring
            exact e _ _ _
    have hlt := pow_lt_pow_left₀ (quadratic_factor_mul_exp_lt hA hμ hL hD) (by positivity) hRankNe
    linarith
  obtain ⟨s, hs, hSProperty⟩ := hex
  refine ⟨s, hs.trans (by linarith [Real.exp_pos (7 * D)]), fun g hg hExistsWitness => ?_⟩
  obtain ⟨t, htT, hgt⟩ := hT g hg
  have hnt : nearTraceDual b ((s : F) * t) ε := by
    obtain ⟨h, hh, hWitnessSpec⟩ := hExistsWitness
    refine ⟨h - (s : F) * (g - t), trace_integral_sub hh (trace_integral_mul_integer b s hgt), ?_⟩
    rw [show (s : F) * t - (h - (s : F) * (g - t)) = (s : F) * g - h by ring]
    exact hWitnessSpec
  have hden : hasBoundedDenominatorApproximation t (Real.exp (7 * D)) ε D := by
    by_contra hno
    exact hSProperty t (Finset.mem_filter.mpr ⟨htT, hno⟩) hnt
  obtain ⟨y, I, hI, hmem, hsum⟩ := hden
  refine ⟨y + (g - t), I, hI, fun x => ?_, ?_⟩
  · rw [hmem x]
    constructor
    · intro h
      rw [mul_add]
      exact trace_integral_add h (trace_integral_mul_integer id x hgt)
    · intro h
      have h' := trace_integral_sub h (trace_integral_mul_integer id x hgt)
      rwa [mul_add, add_sub_cancel_right] at h'
  · rw [show g - (y + (g - t)) = t - y by ring]
    exact hsum

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem linear_independent_of_trace_dual {v w : Fin (finrank ℚ F) → F}
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun x => Algebra.trace ℚ F (x * w j)) hc
  simpa [Finset.sum_mul, map_sum, smul_mul_assoc, h] using this

private theorem repr_eq_trace_mul_dual (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0)
    (x : F) (i : Fin (finrank ℚ F)) : v.repr x i = Algebra.trace ℚ F (x * w i) := by
  have key : Algebra.trace ℚ F ((∑ j, v.repr x j • v j) * w i) = v.repr x i := by
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, h, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [v.sum_repr] at key
  exact key.symm

private theorem trace_integral_of_mem_add_closure {ι : Type} (c : ι → 𝓞 F) {S : Set F}
    (hS : ∀ x ∈ S, hasIntegralTracePairings c x) {g : F} (hg : g ∈ AddSubgroup.closure S) : hasIntegralTracePairings c g := by
  unfold hasIntegralTracePairings at hS ⊢
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact hS x hx
  | zero =>
    intro i
    exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
  | neg x _ hx =>
    intro i
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by rw [neg_mul, map_neg, hm]; push_cast; ring⟩

private theorem mem_dual_span_of_trace_integral (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → 𝓞 F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * (w j : F)) = if i = j then 1 else 0) {g : F}
    (hg : hasIntegralTracePairings w g) : g ∈ AddSubgroup.closure (Set.range v) := by
  rw [← v.sum_repr g]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ := hg i
  rw [repr_eq_trace_mul_dual v (fun j => (w j : F)) h g i, hm, Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) m

private theorem abs_trace_le_degree_mul_house (x : F) :
    |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  classical
  have h2 : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
    rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ), eq_ratCast]
  calc |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ :=
        (Complex.norm_ratCast _).symm
    _ = ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ := by rw [h2]
    _ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x :=
        Finset.sum_le_sum fun σ _ => norm_embedding_le_house x σ.toRingHom
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

private theorem abs_discr_le_of_house_bound (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ)
    (hb : ∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) (hG : 0 ≤ G) :
    |((Algebra.discr ℚ (fun i => (b i : F)) : ℚ) : ℝ)| ≤
      (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := by
  have hentry : ∀ i j, |((Algebra.traceMatrix ℚ (fun i => (b i : F))).map
      (Rat.castHom ℝ) i j)| ≤ finrank ℚ F * (2 * G) ^ 2 := by
    intro i j
    rw [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, Rat.coe_castHom]
    refine (abs_trace_le_degree_mul_house _).trans ?_
    gcongr
    calc house ((b i : F) * b j) ≤ house (b i : F) * house (b j : F) := house_mul_le _ _
      _ ≤ (2 * G) * (2 * G) := mul_le_mul (hb i) (hb j) (house_nonneg _) (by linarith)
      _ = (2 * G) ^ 2 := (sq _).symm
  have hDetLe := Matrix.det_le (abv := AbsoluteValue.abs) hentry
  rw [Fintype.card_fin, nsmul_eq_mul] at hDetLe
  rw [Algebra.discr_def, ← Rat.coe_castHom, RingHom.map_det]
  exact hDetLe

theorem exists_bounded_trace_integral_cover : traceDualCosetRepresentatives := by
  classical
  intro F _ _ b G hb
  obtain ⟨hbSpec, b', hbLinIndep, -⟩ := hb
  have hd : 0 < finrank ℚ F := finrank_pos
  have : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, hd⟩⟩
  have hG : 0 ≤ G := by
    have := hbSpec ⟨0, hd⟩
    linarith [house_nonneg ((b ⟨0, hd⟩ : 𝓞 F) : F)]
  have hcard : Fintype.card (Fin (finrank ℚ F)) = finrank ℚ F := Fintype.card_fin _
  have hTraceDual2 : ∀ i j, Algebra.trace ℚ F ((b i : F) * b' j) = if i = j then 1 else 0 := by
    intro i j
    rw [mul_comm, hbLinIndep j i]
    simp [eq_comm]
  let basisPrime : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (linear_independent_of_trace_dual hbLinIndep) hcard
  let basisInd : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (linear_independent_of_trace_dual hTraceDual2) hcard
  have hBasisEq : ∀ i, basisPrime i = b' i := fun i => by simp [basisPrime]
  have hbf : ⇑basisInd = fun i => (b i : F) := by ext i; simp [basisInd]
  have hTraceDualSymm : ∀ i j, Algebra.trace ℚ F (basisPrime i * (b j : F)) = if i = j then 1 else 0 := by
    intro i j
    rw [hBasisEq]
    exact hbLinIndep i j
  let integralBasisRe : Basis (Fin (finrank ℚ F)) ℚ F :=
    (integralBasis F).reindex ((integralBasis F).indexEquiv basisPrime)
  let traceDualBasis : Basis (Fin (finrank ℚ F)) ℚ F :=
    (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) integralBasisRe
  have hTraceDualPair : ∀ i j, Algebra.trace ℚ F (integralBasisRe i * traceDualBasis j) = if i = j then 1 else 0 := by
    intro i j
    have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate ℚ F) integralBasisRe j i
    rw [Algebra.traceForm_apply, mul_comm] at this
    exact this
  have hDualIntegral : ∀ j, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (traceDualBasis j) := by
    intro j y
    refine ⟨(RingOfIntegers.basis F).repr y (((integralBasis F).indexEquiv basisPrime).symm j), ?_⟩
    change Algebra.trace ℚ F (traceDualBasis j * (y : F)) = _
    rw [mul_comm, ← repr_eq_trace_mul_dual integralBasisRe traceDualBasis hTraceDualPair]
    simp [integralBasisRe]
  set L₁ : AddSubgroup F := AddSubgroup.closure (Set.range traceDualBasis) with hPathSumDef
  set L₂ : AddSubgroup F := AddSubgroup.closure (Set.range basisPrime) with hLTwoDef
  have hmem : ∀ g, hasIntegralTracePairings b g → g ∈ L₂ := fun g hg =>
    mem_dual_span_of_trace_integral basisPrime b hTraceDualSymm hg
  have hL2Mem : ∀ g ∈ L₂, hasIntegralTracePairings b g := fun g hg => trace_integral_of_mem_add_closure b (by
    rintro _ ⟨i, rfl⟩ j
    exact ⟨if i = j then 1 else 0, by rw [hTraceDualSymm]; split_ifs <;> simp⟩) hg
  have hL1Mem : ∀ g ∈ L₁, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) g := fun g hg =>
    trace_integral_of_mem_add_closure id (by rintro _ ⟨j, rfl⟩; exact hDualIntegral j) hg
  have hL : L₁ ≤ L₂ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨j, rfl⟩
    exact hmem _ fun i => hDualIntegral j (b i))
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁ L₂ hL traceDualBasis basisPrime rfl rfl
  have hA : Matrix.mulVec ((basisPrime.toMatrix traceDualBasis).map (algebraMap ℚ F)) ⇑integralBasisRe = fun i => (b i : F) := by
    funext i
    conv_rhs => rw [← integralBasisRe.sum_repr (b i : F)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Basis.toMatrix_apply,
      Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [repr_eq_trace_mul_dual basisPrime (fun j => (b j : F)) hTraceDualSymm, repr_eq_trace_mul_dual integralBasisRe traceDualBasis hTraceDualPair,
      mul_comm (traceDualBasis k)]
  have hdisc : Algebra.discr ℚ (fun i => (b i : F)) =
      (basisPrime.toMatrix traceDualBasis).det ^ 2 * (discr F : ℚ) := by
    rw [← hA, Algebra.discr_of_matrix_mulVec, coe_discr, Basis.coe_reindex,
      Algebra.discr_reindex]
  have hDiscrNeZero : Algebra.discr ℚ (fun i => (b i : F)) ≠ 0 := by
    rw [← hbf]
    exact Algebra.discr_not_zero_of_basis ℚ basisInd
  have hD : (basisPrime.toMatrix traceDualBasis).det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at hdisc
    exact hDiscrNeZero hdisc
  have hD' : |((basisPrime.toMatrix traceDualBasis).det : ℝ)| ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have h2 := abs_discr_le_of_house_bound b G hbSpec hG
    rw [hdisc, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow] at h2
    have h3 : |((basisPrime.toMatrix traceDualBasis).det : ℝ)| ^ 2 ≤
        ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by
      have hf : ((finrank ℚ F).factorial : ℝ) ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F := by
        exact_mod_cast Nat.factorial_le_pow _
      calc |((basisPrime.toMatrix traceDualBasis).det : ℝ)| ^ 2
          ≤ |((basisPrime.toMatrix traceDualBasis).det : ℝ)| ^ 2 * |(discr F : ℝ)| :=
            le_mul_of_one_le_right (by positivity) h1
        _ ≤ (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := h2
        _ ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F *
              (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F :=
            mul_le_mul_of_nonneg_right hf (by positivity)
        _ = ((finrank ℚ F * (2 * G)) ^ finrank ℚ F) ^ 2 := by
            generalize 2 * G = a
            ring
        _ = ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by ring_nf
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 h3
  have hrel : L₁.relIndex L₂ ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, eq_comm, abs_eq_zero, Basis.det_apply] at hidx
    exact hD hidx
  have : Finite (↥L₂ ⧸ L₁.addSubgroupOf L₂) := Nat.finite_of_card_ne_zero hrel
  let _ : Fintype (↥L₂ ⧸ L₁.addSubgroupOf L₂) := Fintype.ofFinite _
  refine ⟨Finset.univ.image
    (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F)), ?_, ?_, ?_⟩
  · have h1 : (Finset.univ.image
        (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F))).card ≤
        L₁.relIndex L₂ :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_eq_nat_card]; rfl)
    have h2 : (L₁.relIndex L₂ : ℝ) = |((basisPrime.toMatrix traceDualBasis).det : ℝ)| := by
      rw [← Basis.det_apply, ← Rat.cast_abs, ← hidx, Rat.cast_natCast]
    calc _ ≤ (L₁.relIndex L₂ : ℝ) := by exact_mod_cast h1
      _ = |((basisPrime.toMatrix traceDualBasis).det : ℝ)| := h2
      _ ≤ _ := hD'
  · intro t ht
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
    exact hL2Mem _ (Quotient.out q).2
  · intro g hg
    set q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ := QuotientAddGroup.mk ⟨g, hmem g hg⟩
    refine ⟨((Quotient.out q : ↥L₂) : F), Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    have hq : (QuotientAddGroup.mk (Quotient.out q) : ↥L₂ ⧸ L₁.addSubgroupOf L₂) =
        QuotientAddGroup.mk ⟨g, hmem g hg⟩ := QuotientAddGroup.out_eq' q
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    apply hL1Mem
    convert hq using 1
    push_cast
    abel

end ArithmeticCore.NumberFields

end
