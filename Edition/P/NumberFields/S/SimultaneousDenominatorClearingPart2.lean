/- Reading edition
Finds a nonzero algebraic integer of bounded house clearing denominators of a set of field
elements, by bounding ideal norms of approximants and applying a Minkowski-type small
element lemma.
-/

import P.NumberFields.T.TraceIdealApproximationAdditivityPart2
import P.NumberFields.T.TwoSidedFractionalIdealPlaceBounds

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module TraceApproximation

section Lemmas
variable {F : Type} [Field F] [NumberField F]

private lemma house_le_of_forall_infinite_place_le7 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hB : 0 ≤ B := by
    have h0 := h (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at h0
    exact (norm_nonneg _).trans h0
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun ψ => ?_
  rw [canonicalEmbedding.apply_at]
  have h1 := h (InfinitePlace.mk ψ)
  rwa [InfinitePlace.apply] at h1

private lemma le_exp_pos_log (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := Real.exp_le_exp.mpr (le_max_right _ _)

private lemma exists_small_ideal_element2 {D ε : ℝ} (hD : 2 * logApproximationScale F + 5 ≤ D) (hε : 0 < ε)
    (J : Ideal (𝓞 F)) (hIndexJ : J ≠ ⊥) (Z : InfinitePlace F → ℝ) (hDataZ : ∀ w, 0 ≤ Z w)
    (hsum : Real.log (Ideal.absNorm J) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) ≤
        2 * finrank ℚ F * D) :
    ∃ a ∈ J, a ≠ 0 ∧ ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D) ∧ w (a : F) * Z w ≤ ε := by
  obtain ⟨-, hCov, -, hDLarge⟩ := discriminant_constants_bounds hD
  have hμ : 0 < idealApproximationConstant F := by
    unfold idealApproximationConstant
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  obtain ⟨p, hp⟩ : ∃ p : InfinitePlace F → ℝ,
      p = fun w => Real.posLog (Real.exp (4 * D) * Z w / ε) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : InfinitePlace F → ℝ,
      N = fun w => Real.exp (4 * D - p w - Real.log (3 * idealApproximationConstant F)) := ⟨_, rfl⟩
  have hNPos : ∀ w, 0 < N w := fun w => by rw [hN]; exact Real.exp_pos _
  have hNEq : ∀ w, 3 * idealApproximationConstant F * N w = Real.exp (4 * D - p w) := by
    intro w
    rw [hN]
    dsimp only
    rw [Real.exp_sub (4 * D - p w), Real.exp_log (by positivity)]
    field_simp
  have hp0 : ∀ w, 0 ≤ p w := fun w => by rw [hp]; exact Real.posLog_nonneg
  have hJNe : (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
    simpa [FractionalIdeal.coeIdeal_eq_zero] using hIndexJ
  have hSumMult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hDGeFive : 5 ≤ D := by linarith
  have h4 : 4 * Real.exp (4 * D) ≤ Real.exp (7 * D) := by
    have he : Real.exp (7 * D) = Real.exp (3 * D) * Real.exp (4 * D) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (4 : ℝ) ≤ Real.exp (3 * D) := by
      have := Real.add_one_le_exp (3 * D); linarith
    rw [he]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have hPosLogLe : ∀ w, p w ≤ Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) := by
    intro w
    rw [hp]
    have hW := hDataZ w
    apply Real.posLog_le_posLog
    · have : 0 ≤ Real.exp (4 * D) * Z w / ε := by positivity
      linarith
    · rw [div_le_div_iff₀ hε (by positivity)]
      have := mul_le_mul_of_nonneg_right h4 (mul_nonneg hW hε.le)
      nlinarith
  have hnorm : ((FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w, N w ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm]
    have hNormPos : (0 : ℝ) < Ideal.absNorm J := by
      exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hIndexJ)
    have hProd10 : ∏ w, N w ^ w.mult = Real.exp (∑ w : InfinitePlace F,
        (w.mult : ℝ) * (4 * D - p w - Real.log (3 * idealApproximationConstant F))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [hN]
      dsimp only
      rw [← Real.exp_nat_mul]
    rw [hProd10]
    push_cast
    have hExpBound28 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (4 * D - p w - Real.log (3 * idealApproximationConstant F)) =
        finrank ℚ F * (4 * D - Real.log (3 * idealApproximationConstant F)) - ∑ w : InfinitePlace F,
          (w.mult : ℝ) * p w := by
      rw [← hSumMult, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * p w ≤ ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hPosLogLe w) (Nat.cast_nonneg _)
    have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have hNonneg : 0 ≤ (finrank ℚ F : ℝ) * (2 * D - Real.log (3 * idealApproximationConstant F)) :=
      mul_nonneg hFinrankNonneg (by linarith)
    calc (Ideal.absNorm J : ℝ) = Real.exp (Real.log (Ideal.absNorm J)) := (Real.exp_log hNormPos).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [hExpBound28]; nlinarith)
  obtain ⟨u, hu, hUBound⟩ :=
    small_ideal_element_of_approximation F (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) N hJNe hNPos hnorm
  obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hwa : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D - p w) := fun w => by
    rw [← hNEq]; exact (hUBound w).2
  refine ⟨a, ha, ?_, fun w => ⟨?_, ?_⟩⟩
  · intro h0
    have somePlace : InfinitePlace F := Classical.arbitrary _
    have h1 := (hUBound somePlace).1
    rw [h0] at h1
    simp only [map_zero] at h1
    have := mul_pos hμ (hNPos somePlace)
    linarith
  · exact (hwa w).trans (Real.exp_le_exp.mpr (by linarith [hp0 w]))
  · have hx' : p w = Real.posLog (Real.exp (4 * D) * Z w / ε) := by rw [hp]
    have h1 : w (a : F) * Z w ≤ Real.exp (4 * D - p w) * Z w :=
      mul_le_mul_of_nonneg_right (hwa w) (hDataZ w)
    have h2 : Real.exp (4 * D - p w) * Z w =
        (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) := by
      rw [sub_eq_add_neg, Real.exp_add]; field_simp
    have h3 : (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) ≤
        Real.exp (p w) * ε * Real.exp (- p w) := by
      rw [hx']
      gcongr
      exact le_exp_pos_log _
    have h5 : Real.exp (p w) * ε * Real.exp (- p w) = ε := by
      rw [mul_comm (Real.exp (p w)), mul_assoc, ← Real.exp_add]; simp
    linarith

private lemma denominatorIdeal_zero_eq_top : traceDenominatorIdeal (0 : F) = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 ?_
  rw [mem_traceDenominatorIdeal_iff]
  intro i
  exact ⟨0, by simp⟩

private lemma place_sub_le_of_approx {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) {g y : F}
    (h : GoodApproximant R ε D g y) (w : InfinitePlace F) :
    w (g - y) ≤ ε / R * Real.exp (finrank ℚ F * D) := by
  obtain ⟨-, hb⟩ := h
  have hN : 0 ≤ Real.log (Ideal.absNorm (traceDenominatorIdeal y)) := Real.log_natCast_nonneg _
  have hMultLog : (w.mult : ℝ) * Real.posLog (R * w (g - y) / ε) ≤
      ∑ v : InfinitePlace F, v.mult * Real.posLog (R * v (g - y) / ε) :=
    Finset.single_le_sum
      (f := fun v : InfinitePlace F => (v.mult : ℝ) * Real.posLog (R * v (g - y) / ε))
      (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ w)
  have hPosLogDegree : Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
    have h1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h0 := Real.posLog_nonneg (x := R * w (g - y) / ε)
    nlinarith
  have hx0 : 0 ≤ w (g - y) := apply_nonneg w _
  rcases hx0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hq : 0 < R * w (g - y) / ε := by positivity
    have hLogLe49 : Real.log (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
      rw [Real.posLog_apply] at hPosLogDegree
      exact le_trans (le_max_right _ _) hPosLogDegree
    have hExpBound28 : R * w (g - y) / ε ≤ Real.exp (finrank ℚ F * D) := by
      rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 hLogLe49
    rw [div_le_iff₀ hε] at hExpBound28
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    nlinarith

private lemma log_norm_inf_add_posLog_le {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) (t : Finset F) (y : F → F)
    (ht : ∀ u ∈ t.powerset, GoodApproximant R ε D (∑ g ∈ u, g) (∑ g ∈ u, y g))
    (V : InfinitePlace F → ℝ) (hV : ∀ w, V w = 0 ∨ ∃ g ∈ t, 0 ≤ V w ∧ V w ≤ w (g - y g)) :
    Real.log (Ideal.absNorm (t.inf fun g => traceDenominatorIdeal (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε)) ≤ 2 * finrank ℚ F * D := by
  have hN : (0 : ℝ) < 2 ^ t.card := by positivity
  have hLogNorm : (2 : ℝ) ^ t.card * Real.log (Ideal.absNorm (t.inf fun g => traceDenominatorIdeal (y g))) ≤
      2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (traceDenominatorIdeal (∑ g ∈ u, y g))) := by
    have hle := powerset_trace_ideal_prod_le t y 0
    simp only [zero_add] at hle
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    simp only [map_pow, map_prod] at hdvd
    have hProd10 : (∏ u ∈ t.powerset, Ideal.absNorm (traceDenominatorIdeal (∑ g ∈ u, y g)) ^ 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact pow_ne_zero _ fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h)
    have hpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hProd10 hdvd)
    have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hProd10) hdvd
    have hNormPow : ((Ideal.absNorm (t.inf fun g => traceDenominatorIdeal (y g)) ^ 2 ^ t.card : ℕ) : ℝ) ≤
        ((∏ u ∈ t.powerset, Ideal.absNorm (traceDenominatorIdeal (∑ g ∈ u, y g)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hle'
    have hLogLe49 := Real.log_le_log (by exact_mod_cast hpos) hNormPow
    push_cast at hLogLe49
    rw [Real.log_pow, Real.log_prod] at hLogLe49
    · simp only [Real.log_pow] at hLogLe49
      rw [Finset.mul_sum]
      push_cast at hLogLe49
      exact hLogLe49
    · intro u hu
      exact pow_ne_zero _ (by exact_mod_cast fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h))
  have hPlaceBound : ∀ w : InfinitePlace F, (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε)) ≤
      2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
    intro w
    rcases hV w with h0 | ⟨g, hg, hV0, hProp10⟩
    · rw [h0]
      simp only [mul_zero, zero_div, Real.posLog_zero]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun u _ => Real.posLog_nonneg)
    · have hc : 0 ≤ R / ε := by positivity
      have key := posLog_le_powerset_sum        t (fun h => h - y h) 0 w hc hg
      have h1 : Real.posLog (R * V w / (2 * ε)) ≤ Real.posLog (R / ε * w (g - y g) / 2) := by
        apply Real.posLog_le_posLog
        · have : 0 ≤ R * V w / (2 * ε) := by positivity
          linarith
        · rw [show R * V w / (2 * ε) = R / ε * V w / 2 by ring]
          gcongr
      have h2 : ∀ u ∈ t.powerset, Real.posLog (R / ε * w (0 + ∑ h ∈ u, (h - y h))) =
          Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
        intro u _
        rw [zero_add, Finset.sum_sub_distrib]
        ring_nf
      rw [Finset.sum_congr rfl h2] at key
      calc (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε))
          ≤ 2 ^ t.card * Real.posLog (R / ε * w (g - y g) / 2) := by gcongr
        _ ≤ _ := key
  have hSumPowerset : ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (traceDenominatorIdeal (∑ g ∈ u, y g))) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) ≤
      2 ^ t.card * (finrank ℚ F * D) := by
    calc _ ≤ ∑ u ∈ t.powerset, ((finrank ℚ F : ℝ) * D) :=
          Finset.sum_le_sum fun u hu => (ht u hu).2
      _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
  have hScaled : (2 : ℝ) ^ t.card * (Real.log (Ideal.absNorm (t.inf fun g => traceDenominatorIdeal (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε))) ≤
      2 ^ t.card * (2 * finrank ℚ F * D) := by
    rw [mul_add, Finset.mul_sum]
    calc _ ≤ 2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (traceDenominatorIdeal (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            (2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          refine add_le_add hLogNorm (Finset.sum_le_sum fun w _ => ?_)
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hPlaceBound w) (by positivity)
      _ = 2 * ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (traceDenominatorIdeal (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          rw [Finset.sum_add_distrib, mul_add]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 ^ t.card * (finrank ℚ F * D)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left hScaled hN

private lemma approx_sum_of_approx_parts {S : Set F} {D ε : ℝ} (hD : 2 * logApproximationScale F + 5 ≤ D) (hε : 0 < ε)
    (hEpsLeOne3 : ε ≤ 1) (y : F → F) (hy : ∀ g ∈ S, GoodApproximant (Real.exp (7 * D)) ε D g (y g))
    (hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, GoodApproximant (Real.exp (7 * D)) ε D (∑ g ∈ t, g) z)
    (t : Finset F) (ht : (t : Set F) ⊆ S) (hc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1) :
    GoodApproximant (Real.exp (7 * D)) ε D (∑ g ∈ t, g) (∑ g ∈ t, y g) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h5 : (5 : ℝ) ≤ D := by obtain ⟨h1, -, h2, -⟩ := discriminant_constants_bounds hD; linarith
    have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ F := by positivity
    obtain ⟨z, hz⟩ := hB ∅ (by simp) (by simp; nlinarith)
    have h0 : GoodApproximant (Real.exp (7 * D)) ε D ((0 : F) + 0) z := by simpa using hz
    have := bounded_approximations_add hD hε hEpsLeOne3 hz hz h0
    have hzZero : z = 0 := by simpa using this
    simpa [hzZero] using hz
  | insert a t ha ih =>
    have htSub : (t : Set F) ⊆ S := fun x hx => ht (by simp [hx])
    have hct : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
      refine le_trans ?_ hc
      exact_mod_cast Finset.card_le_card (Finset.subset_insert a t)
    obtain ⟨z, hz⟩ := hB (insert a t) ht hc
    rw [Finset.sum_insert ha] at hz ⊢
    have hz' := bounded_approximations_add hD hε hEpsLeOne3 (hy a (ht (by simp))) (ih htSub hct) hz
    rw [Finset.sum_insert ha, ← hz']
    exact hz

end Lemmas

theorem simultaneous_integral_approximation : SimultaneousIntegralApproximation := by
  intro F _ _ S D ε hD hε hEpsLeOne3 hS
  classical
  obtain ⟨hdisc, hcov, hD1, hDLarge2⟩ := discriminant_constants_bounds hD
  set R := Real.exp (7 * D) with hRDef
  have hR : 0 < R := Real.exp_pos _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, GoodApproximant R ε D (∑ g ∈ t, g) z := fun t ht hc => exists_bounded_approximation (hS t ht hc)
  have hExistsZ : ∀ g ∈ S, ∃ z, GoodApproximant R ε D g z := by
    intro g hg
    obtain ⟨z, hz⟩ := hB {g} (by simpa using hg) (by simp; nlinarith)
    exact ⟨z, by simpa using hz⟩
  set y : F → F := fun g => if h : g ∈ S then Classical.choose (hExistsZ g h) else 0 with hyDef2
  have hy : ∀ g ∈ S, GoodApproximant R ε D g (y g) := by
    intro g hg
    simp only [hyDef2, hg, ↓reduceDIte]
    exact Classical.choose_spec (hExistsZ g hg)
  have hI : ∀ g, traceDenominatorIdeal (y g) ≠ ⊥ := by
    intro g
    by_cases hg : g ∈ S
    · exact (hy g hg).1
    · simp [hyDef2, hg, denominatorIdeal_zero_eq_top]
  have hsum := approx_sum_of_approx_parts hD hε hEpsLeOne3 y hy hB
  rcases S.eq_empty_or_nonempty with hSEmpty | hNonzero
  · refine ⟨1, one_ne_zero, house_le_of_forall_infinite_place_le7 fun w => ?_, by simp [hSEmpty]⟩
    simpa using Real.one_le_exp (by linarith)
  have hbdd : ∀ w : InfinitePlace F, BddAbove ((fun g => w (g - y g)) '' S) := by
    intro w
    refine ⟨ε / R * Real.exp (finrank ℚ F * D), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact place_sub_le_of_approx hR hε (hy g hg) w
  set Z : InfinitePlace F → ℝ := fun w => sSup ((fun g => w (g - y g)) '' S) with hZDef
  have hLeZ : ∀ w, ∀ g ∈ S, w (g - y g) ≤ Z w :=
    fun w g hg => le_csSup (hbdd w) ⟨g, hg, rfl⟩
  have hZNonneg : ∀ w, 0 ≤ Z w := by
    intro w
    obtain ⟨g, hg⟩ := hNonzero
    exact le_trans (by positivity) (hLeZ w g hg)
  have hHalfZ : ∀ w : InfinitePlace F, ∃ g ∈ S, Z w / 2 ≤ w (g - y g) := by
    intro w
    rcases (hZNonneg w).eq_or_lt with h0 | hpos
    · obtain ⟨g, hg⟩ := hNonzero
      exact ⟨g, hg, by rw [← h0]; simp⟩
    · obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (hNonzero.image _) (show Z w / 2 < Z w by linarith)
      exact ⟨g, hg, hlt.le⟩
  choose levelProduct hPlace4 hHalfZ using hHalfZ
  set k₀ : ℕ := ⌈3 * finrank ℚ F * D⌉₊ with hk₀
  have hKZeroLe : (k₀ : ℝ) ≤ 3 * finrank ℚ F * D + 1 :=
    (Nat.ceil_lt_add_one (by nlinarith)).le
  have hSubsetBound : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      Real.log (Ideal.absNorm (t.inf fun g => traceDenominatorIdeal (y g))) ≤ 2 * finrank ℚ F * D := by
    intro t ht hc
    have := log_norm_inf_add_posLog_le hR hε t y
      (fun u hu => hsum u (fun x hx => ht (Finset.mem_powerset.1 hu hx))
        (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) hc))
      (fun _ => 0) (fun _ => Or.inl rfl)
    simpa using this
  obtain ⟨t₀, htZeroSub, htZeroCard, ht₀⟩ := exists_small_inf_of_absNorm_bound S (fun g => traceDenominatorIdeal (y g)) hI
    (Real.exp (2 * finrank ℚ F * D)) k₀ (by
      have hDegDPos : 0 < (finrank ℚ F : ℝ) * D := by nlinarith
      have hl : (2 : ℝ) / 3 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hk : 3 * (finrank ℚ F : ℝ) * D ≤ k₀ := Nat.le_ceil _
      calc Real.exp (2 * finrank ℚ F * D) < Real.exp (Real.log 2 * k₀) :=
            Real.exp_lt_exp.2 (by nlinarith)
        _ = 2 ^ k₀ := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]) (by
      intro t ht hc
      have hpos : 0 < (Ideal.absNorm (t.inf fun g => traceDenominatorIdeal (y g)) : ℝ) :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h =>
          finset_inf_ideal_ne_bot _ hI _ (Ideal.absNorm_eq_zero_iff.1 h))
      have := hSubsetBound t ht (by
        have : (t.card : ℝ) ≤ k₀ := by exact_mod_cast hc
        nlinarith)
      calc (Ideal.absNorm (t.inf fun g => traceDenominatorIdeal (y g)) : ℝ)
          = Real.exp (Real.log (Ideal.absNorm (t.inf fun g => traceDenominatorIdeal (y g)))) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp (2 * finrank ℚ F * D) := Real.exp_le_exp.2 this)
  set t := t₀ ∪ Finset.univ.image levelProduct with htDef2
  have htS : (t : Set F) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact htZeroSub h
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
      exact hPlace4 w
  have hCardPlaces : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  have htc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
    have h1 : t.card ≤ t₀.card + (Finset.univ.image levelProduct).card := Finset.card_union_le _ _
    have h2 : (Finset.univ.image levelProduct).card ≤ Fintype.card (InfinitePlace F) :=
      Finset.card_image_le.trans (by simp)
    have : (t.card : ℝ) ≤ k₀ + finrank ℚ F := by
      exact_mod_cast h1.trans (add_le_add htZeroCard (h2.trans hCardPlaces))
    nlinarith
  have hMain2 := log_norm_inf_add_posLog_le hR hε t y
    (fun u hu => hsum u (fun x hx => htS (Finset.mem_powerset.1 hu hx))
      (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) htc))
    (fun w => Z w / 2) (fun w => Or.inr ⟨levelProduct w, by simp [htDef2], by linarith [hZNonneg w], hHalfZ w⟩)
  set J := t.inf fun g => traceDenominatorIdeal (y g) with hJDef2
  have hIndexJ : J ≠ ⊥ := finset_inf_ideal_ne_bot _ hI _
  have hJLe : ∀ g ∈ S, J ≤ traceDenominatorIdeal (y g) := fun g hg =>
    le_trans (Finset.inf_mono Finset.subset_union_left) (ht₀ g hg)
  obtain ⟨a, haJ, ha0, ha⟩ := exists_small_ideal_element2 hD hε J hIndexJ Z hZNonneg (by
    convert hMain2 using 4 with w
    rw [hRDef]
    ring_nf)
  refine ⟨a, ha0, house_le_of_forall_infinite_place_le7 fun w => (ha w).1, fun g hg => ?_⟩
  refine ⟨(a : F) * y g, (mem_traceDenominatorIdeal_iff).1 (hJLe g hg haJ), house_le_of_forall_infinite_place_le7 fun w => ?_⟩
  have : (a : F) * g - (a : F) * y g = (a : F) * (g - y g) := by ring
  rw [this, map_mul]
  calc w (a : F) * w (g - y g) ≤ w (a : F) * Z w :=
        mul_le_mul_of_nonneg_left (hLeZ w g hg) (by positivity)
    _ ≤ ε := (ha w).2


theorem bounded_denominator_clearing : SimultaneousIntegralApproximation := simultaneous_integral_approximation

end ArithmeticCore.NumberFields
