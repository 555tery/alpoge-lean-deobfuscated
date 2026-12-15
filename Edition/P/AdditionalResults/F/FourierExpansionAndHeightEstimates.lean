/- Reading edition
Develops arithmetic height bounds for homogeneous equations and proves Fourier expansion
identities, analyticity, coefficient estimates, uniqueness, and a finite vanishing
criterion.
-/

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Topology.Separation.CompletelyRegular
import P.ExplicitBounds.H.HeightsDiscriminantsAndPrimitiveElements
import P.ExplicitBounds.A.AnalyticityFromComplexLineDerivatives
import P.AdditionalResults.F.FourierSystemsAndProjectedCones

section

open ArithBounds.NumberFieldHeights3
namespace BoundedFourierSystems

open MvPolynomial Height Module

theorem pure_coeff_mul_abs_le_of_eval_zero {K κ : Type} [Field K] [Fintype κ] (v : AbsoluteValue K ℝ)
    {P : MvPolynomial (Option κ) K}
    {n : ℕ} (hP : P.IsHomogeneous n) {u : K} {w : κ → K} (h : eval (fun o => o.elim u w) P = 0)
      {b l : ℝ}
    (hb : ∀ d, v (P.coeff d) ≤ b) (hl : 1 ≤ l) (hWitness : ∀ s ⊆ P.support, ∀ (x : (Option κ →₀ ℕ) →
      K) (r : ℝ), 0 ≤ r →
      (∀ d ∈ s, v (x d) ≤ r) → v (∑ d ∈ s, x d) ≤ l * r) :
    v (P.coeff (Finsupp.single none n)) * v u ≤ l * b * ⨆ i, v (w i) := by
  classical
  set W := ⨆ i, v (w i) with hW
  have hWNonneg : 0 ≤ W := Real.iSup_nonneg fun i => v.nonneg _
  have hw : ∀ i, v (w i) ≤ W := fun i => Finite.le_ciSup_of_le (f := fun i => v (w i)) i le_rfl
  have prodB : 0 ≤ b := (v.nonneg _).trans (hb 0)
  by_cases hc : P.coeff (Finsupp.single none n) = 0
  · rw [hc, map_zero, zero_mul]
    positivity
  rcases le_or_gt (v u) W with hu | hu
  · refine (mul_le_mul (hb _) hu (v.nonneg _) prodB).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hl
  have hvuPos : 0 < v u := hWNonneg.trans_lt hu
  rw [eval_eq', ← Finset.add_sum_erase _ _ (mem_support_iff.2 hc)] at h
  have e : ∏ o : Option κ, (o.elim u w) ^ (Finsupp.single none n : Option κ →₀ ℕ) o = u ^ n := by
    simp [Fintype.prod_option]
  have := hWitness _ (Finset.erase_subset (Finsupp.single none n) _)
    (fun d => P.coeff d * ∏ o : Option κ, (o.elim u w) ^ d o) (b * W * v u ^ n / v u) (by
      positivity)
    fun d hd => by
      obtain ⟨hdNe, hdMem⟩ := Finset.mem_erase.1 hd
      have hDegreeSum : d none + ∑ i, d (some i) = n := by
        by_contra hNonzero
        refine mem_support_iff.1 hdMem (hP.coeff_eq_zero ?_)
        rwa [Finsupp.degree_eq_sum, Fintype.sum_option]
      have hk : ∑ i, d (some i) ≠ 0 := fun hk => hdNe (Finsupp.ext fun o => by
        cases o with
        | none => simpa [hk] using hDegreeSum
        | some i => simpa using Finset.sum_eq_zero_iff.1 hk i (Finset.mem_univ _))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have h1 : v (∏ i, w i ^ d (some i)) ≤ v u ^ k * W := by
        rw [map_prod]
        refine (Finset.prod_le_prod₀ (g := fun i => W ^ d (some i)) (fun _ _ => v.nonneg _)
          fun i _ => ?_).trans ?_
        · rw [map_pow]
          exact pow_le_pow_left₀ (v.nonneg _) (hw i) _
        · rw [Finset.prod_pow_eq_pow_sum, hk, pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hWNonneg hu.le _) hWNonneg
      rw [Fintype.prod_option, map_mul, map_mul, map_pow, ← hDegreeSum, hk]
      refine (mul_le_mul (hb d) (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        prodB).trans_eq ?_
      simp only [Option.elim_none, Nat.succ_eq_add_one]
      field_simp
      ring
  rw [eq_neg_of_add_eq_zero_right h, v.map_neg, e, map_mul, map_pow, ← mul_div_assoc,
    le_div_iff₀ hvuPos] at this
  refine le_of_mul_le_mul_right ?_ (pow_pos hvuPos n)
  linarith

theorem log_height_le_of_homogeneous_system {K κ J : Type} [Field K] [NumberField K] [Fintype κ]
    [Fintype J]
    {P : J → MvPolynomial (Option κ) K} {n l b B : ℕ} (hIndexJ : Fintype.card J ≤ B) (hP : ∀ j,
      (P j).IsHomogeneous n)
    (hn : ∀ j, (P j).coeff (Finsupp.single none n) ≠ 0) (hl : ∀ j, (P j).support.card ≤ l)
    (hb : ∀ (v : AbsoluteValue K ℝ) j d, v ((P j).coeff d) ≤ b ∧ (IsNonarchimedean v →
      v ((P j).coeff d) ≤ 1))
    {u : J → K} {w : κ → K} (h : ∀ j, eval (fun o => o.elim (u j) w) (P j) = 0) :
    logHeight u ≤ logHeight w + (l + b * B : ℕ) * finrank ℚ K := by
  classical
  rcases isEmpty_or_nonempty J with hE | ⟨⟨j₀⟩⟩
  · rw [Subsingleton.elim u 0, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  have l1 : 1 ≤ l := (Finset.card_pos.2 ⟨_, mem_support_iff.2 (hn j₀)⟩).trans_le (hl j₀)
  have key : ∀ (v : AbsoluteValue K ℝ) (j : J),
      v ((P j).coeff (Finsupp.single none n)) * v (u j) ≤ l * b * ⨆ i, v (w i) := fun v j =>
    pure_coeff_mul_abs_le_of_eval_zero v (hP j) (h j) (fun d => (hb v j d).1) (by exact_mod_cast l1)
      fun s hs x r hDivNe hx => by
        refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r hx).trans ?_)
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_card hs).trans (hl j)) hDivNe
  have b1 : 1 ≤ b := by
    have := (AbsoluteValue.trivial.pos (hn j₀)).trans_le
      (hb (AbsoluteValue.trivial (S := ℝ)) j₀ _).1
    exact_mod_cast this
  rcases eq_or_ne w 0 with rfl | hw
  · have : u = 0 := funext fun j => by
      have h1 := key AbsoluteValue.trivial j
      simp only [Pi.zero_apply, map_zero, Real.iSup_const_zero, mul_zero] at h1
      rw [← map_mul] at h1
      exact (mul_eq_zero.1 ((AbsoluteValue.nonpos_iff _).1 h1)).resolve_left (hn j)
    rw [this, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  have C0 : ∏ j, (P j).coeff (Finsupp.single none n) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => hn j
  have split : ∀ (v : AbsoluteValue K ℝ) (j : J) (c : ℝ), 1 ≤ c → (∀ i d, v ((P i).coeff d) ≤ c) →
      v (((∏ j, (P j).coeff (Finsupp.single none n)) • u) j) ≤
        c ^ (B - 1) * (v ((P j).coeff (Finsupp.single none n)) * v (u j)) := fun v j c hc H => by
    rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), map_mul,
      map_mul,
      mul_assoc, map_prod]
    refine mul_le_mul_of_nonneg_right ((Finset.prod_le_prod₀ (g := fun _ => c)
      (fun _ _ => v.nonneg _) fun i _ => H i _).trans
      ((Finset.prod_const c).trans_le (pow_le_pow_right₀ hc ?_))) (by positivity)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    exact Nat.sub_le_sub_right hIndexJ 1
  have hBGeOne : 1 ≤ B := (Fintype.card_pos_iff.2 ⟨j₀⟩).trans_le hIndexJ
  have hlGeOne : (1 : ℝ) ≤ l := by exact_mod_cast l1
  have hAuxLe3 : (1 : ℝ) ≤ b := by exact_mod_cast b1
  have main := logHeight_le_of_absValue_bound (x := (∏ j, (P j).coeff (Finsupp.single none n)) • u) hw
    (N := (l : ℝ) * b ^ B) (one_le_mul_of_one_le_of_one_le hlGeOne (one_le_pow₀ hAuxLe3))
    (fun v j => by
      refine (split v j b hAuxLe3 fun i d => (hb v i d).1).trans
        ((mul_le_mul_of_nonneg_left (key v j) (by positivity)).trans_eq ?_)
      obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' hBGeOne
      rw [Nat.add_sub_cancel]
      ring)
    fun v hWitness j => by
      refine (split v j 1 le_rfl fun i d => (hb v i d).2 hWitness).trans ?_
      simpa using pure_coeff_mul_abs_le_of_eval_zero v (hP j) (h j) (fun d => (hb v j d).2 hWitness) le_rfl
        fun s _ x r hDivNe hx => by
          rcases s.eq_empty_or_nonempty with rfl | hs
          · simpa using hDivNe
          · obtain ⟨d, hd, H⟩ := hWitness.finset_image_add_of_nonempty x hs
            simpa using H.trans (hx d hd)
  rw [logHeight_smul_eq_logHeight _ C0, Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at main
  have h1 : Real.log l ≤ l := Real.log_le_self (by positivity)
  have h2 : Real.log b ≤ b := Real.log_le_self (by positivity)
  have h3 : Real.log l + B * Real.log b ≤ (l + b * B : ℕ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  have h4 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith

end BoundedFourierSystems

end

section

open ArithBounds.HolomorphicDivision
namespace BoundedFourierSystems

open Complex MvPolynomial

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {a b : MvPowerSeries σ ℂ} {F G : (σ → ℂ) → ℂ}

private theorem fourier_monomial_zero (ξ : σ → ℂ) : fourierMonomial 0 ξ = 1 := by
  simp [fourierMonomial]

private theorem fourier_monomial_add (d e : σ →₀ ℕ) (ξ : σ → ℂ) :
    fourierMonomial (d + e) ξ = fourierMonomial d ξ * fourierMonomial e ξ := by
  simp only [fourierMonomial, ← exp_add, ← mul_add, ← Finset.sum_add_distrib, Finsupp.add_apply,
    Nat.cast_add, add_mul]

theorem fourier_monomial_diagonal_shift (d : σ →₀ ℕ) (ξ : σ → ℂ) (t : ℂ) :
    fourierMonomial d (fun j => ξ j + t) = fourierMonomial d ξ * exp (Real.pi * I * t) ^ d.degree := by
  simp only [fourierMonomial, ← exp_nat_mul, ← exp_add, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul,
    Finsupp.degree_eq_sum, Nat.cast_sum]
  congr 1
  ring

theorem HasFourierExpansion.const (c : ℂ) : HasFourierExpansion H (MvPowerSeries.C c) fun _ => c := by
  classical
  intro ξ _
  have := hasSum_single (f := fun d : σ →₀ ℕ =>
    MvPowerSeries.coeff d (MvPowerSeries.C c) * fourierMonomial d ξ) 0
    fun d hd => by simp [MvPowerSeries.coeff_C, hd]
  simpa [fourier_monomial_zero] using this

theorem HasFourierExpansion.add (ha : HasFourierExpansion H a F) (hb : HasFourierExpansion H b G) :
    HasFourierExpansion H (a + b) fun ξ => F ξ + G ξ := by
  intro ξ hξ
  simpa only [map_add, add_mul] using (ha ξ hξ).add (hb ξ hξ)

private theorem has_sum_antidiagonal_mul {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A]
    {f g : A → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * g p.2) (s * t) := by
  have h : Summable fun p : A × A => f p.1 * g p.2 :=
    summable_mul_of_summable_norm (summable_norm_iff.2 hf.summable)
      (summable_norm_iff.2 hg.summable)
  rw [← hf.tsum_eq, ← hg.tsum_eq, hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable h]
  exact (summable_sum_mul_antidiagonal_of_summable_mul h).hasSum

theorem HasFourierExpansion.mul (ha : HasFourierExpansion H a F) (hb : HasFourierExpansion H b G) :
    HasFourierExpansion H (a * b) fun ξ => F ξ * G ξ := by
  classical
  intro ξ hξ
  convert has_sum_antidiagonal_mul (ha ξ hξ) (hb ξ hξ) using 2 with d
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, fourier_monomial_add]
  ring

theorem HasFourierExpansion.aeval {ι : Type} {a : ι → MvPowerSeries σ ℂ} {F : (σ → ℂ) → ι → ℂ}
    (h : ∀ i, HasFourierExpansion H (a i) fun ξ => F ξ i) (P : MvPolynomial ι ℂ) :
    HasFourierExpansion H (aeval a P) fun ξ => eval (F ξ) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPowerSeries.algebraMap_apply] using HasFourierExpansion.const c
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (h i)

private theorem fourier_monomial_norm_antitone_im (d : σ →₀ ℕ) {ξ η : σ → ℂ} (h : ∀ j, (η j).im ≤ (ξ j).im) :
    ‖fourierMonomial d ξ‖ ≤ ‖fourierMonomial d η‖ := by
  simp only [fourierMonomial, norm_exp, Real.exp_le_exp, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
    I_im, im_sum,
    natCast_re, natCast_im, mul_zero, zero_mul, add_zero, mul_one, sub_zero, zero_sub,
      neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _))
    Real.pi_pos.le

theorem HasFourierExpansion.analytic_on_nhd (ha : HasFourierExpansion H a F) (hH : IsOpen H) :
    AnalyticOnNhd ℂ F H := by
  have h1 : AnalyticOnNhd ℂ (fun ξ => ∑' d, MvPowerSeries.coeff d a * fourierMonomial d ξ) H := by
    refine analyticOnNhd_tsum_of_local_bound2 hH (fun d =>
      Differentiable.differentiableOn ?_) fun ξ hξ => ?_
    · unfold fourierMonomial
      fun_prop
    · have hc : Continuous fun t : ℝ => fun j => ξ j - t * I := by fun_prop
      have hm : ∀ᶠ t : ℝ in nhds 0, (fun j => ξ j - t * I) ∈ H :=
        hc.continuousAt.eventually (hH.mem_nhds (by simpa using hξ))
      obtain ⟨t, ht, t0⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      refine ⟨_, summable_norm_iff.2 (ha _ ht).summable, ?_⟩
      have hx : ∀ᶠ x : σ → ℂ in nhds ξ, ∀ j, (ξ j).im - t < (x j).im :=
        Filter.eventually_all.2 fun j => ContinuousAt.eventually_lt continuousAt_const
          (continuous_im.comp (continuous_apply j)).continuousAt (sub_lt_self _ t0)
      filter_upwards [hx] with x hx d
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (fourier_monomial_norm_antitone_im d fun j => by
        simpa using (hx j).le) (norm_nonneg _)
  exact h1.congr hH fun ξ hξ => (ha ξ hξ).tsum_eq

end BoundedFourierSystems

end

namespace BoundedFourierSystems

open Complex MvPolynomial

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {a : MvPowerSeries σ ℂ} {F : (σ → ℂ) → ℂ}

private theorem integral_fourier_character (n : ℤ) :
    ∫ t in (0 : ℝ)..2, exp (Real.pi * I * n * t) = if n = 0 then 2 else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (Real.pi * I * n : ℂ) ≠ 0 := by simp [h, Real.pi_ne_zero]
    rw [integral_exp_mul_complex hc, show (Real.pi * I * n * (2 : ℝ) : ℂ) = n * (2 * Real.pi * I) by
      push_cast; ring,
      exp_int_mul_two_pi_mul_I]
    simp

private theorem norm_fourier_character (n : ℤ) (t : ℝ) : ‖exp (Real.pi * I * n * t)‖ = 1 := by
  rw [show (Real.pi * I * n * t : ℂ) = (Real.pi * n * t : ℝ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I]

theorem norm_sum_fixed_frequency_le {ι : Type} [Countable ι] {c : ι → ℂ} {n : ι → ℕ} {h : ℝ → ℂ} {m : ℝ}
    (hs : ∀ t : ℝ, HasSum (fun i => c i * exp (Real.pi * I * t) ^ n i) (h t)) (hm : ∀ t,
      ‖h t‖ ≤ m) {k : ℕ}
    {s : Finset ι} (hk : ∀ i, i ∈ s ↔ n i = k) : ‖∑ i ∈ s, c i‖ ≤ m := by
  have hc : Summable fun i => ‖c i‖ := summable_norm_iff.2 (by simpa using (hs 0).summable)
  have h1 (t : ℝ) : ∑' i, c i * exp (Real.pi * I * ((n i : ℤ) - k : ℤ) * t) =
      h t * exp (Real.pi * I * (-k : ℤ) * t) := by
    refine HasSum.tsum_eq (((hs t).mul_right _).congr_fun fun i => ?_)
    rw [mul_assoc (c i), ← exp_nat_mul, ← exp_add]
    congr 2
    push_cast
    ring
  have h2 := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 2))
    (F := fun i (t : ℝ) => c i * exp (Real.pi * I * ((n i : ℤ) - k : ℤ) * t))
    (fun i => (Continuous.integrableOn_Ioc (by fun_prop))) (by
      simp only [norm_mul, norm_fourier_character, mul_one, MeasureTheory.integral_const, smul_eq_mul]
      exact hc.mul_left _)
  simp only [← intervalIntegral.integral_of_le (zero_le_two (α := ℝ)), h1,
    intervalIntegral.integral_const_mul,
    integral_fourier_character, sub_eq_zero, Nat.cast_inj] at h2
  have h3 := h2.unique (hasSum_sum_of_ne_finset_zero (s := s) fun i hi => by simp [← hk, hi])
  rw [Finset.sum_congr rfl (g := fun i => c i * 2) fun i hi => by
    rw [ite_eq_left ((hk i).1 hi)], ← Finset.sum_mul] at h3
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2) (C := m)
    (f := fun t : ℝ => h t * exp (Real.pi * I * (-k : ℤ) * t)) fun t _ => by
      rw [norm_mul, norm_fourier_character, mul_one]
      exact hm t
  rw [h3, norm_mul] at h4
  norm_num at h4
  exact h4

private theorem HasFourierExpansion.norm_degree_sum_le_of_translate_bound (ha : HasFourierExpansion H a F) {ξ : σ → ℂ} {m : ℝ}
    (hm : ∀ t : ℝ, (fun j => ξ j + t) ∈ H ∧ ‖F fun j => ξ j + t‖ ≤ m) (k : ℕ) :
    ‖∑ d ∈ (Finsupp.finite_of_degree_eq k).toFinset,
      MvPowerSeries.coeff d a * fourierMonomial d ξ‖ ≤ m :=
  norm_sum_fixed_frequency_le (n := fun d : σ →₀ ℕ => d.degree) (k := k)
    (fun t => by simpa only [fourier_monomial_diagonal_shift, mul_assoc] using ha _ (hm t).1) (fun t =>
      (hm t).2) (by simp)

private theorem fourier_monomial_eq_prod (d : σ →₀ ℕ) (ξ : σ → ℂ) :
    fourierMonomial d ξ = d.prod fun j e => exp (Real.pi * I * ξ j) ^ e := by
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, fourierMonomial, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← exp_nat_mul, mul_left_comm]

theorem HasFourierExpansion.eq_zero_of_represents_zero (ha : HasFourierExpansion H a fun _ => 0) (hH : IsOpen H) (hNonzero : H.Nonempty)
    (hs : ∀ ξ ∈ H, ∀ t : ℝ, (fun j => ξ j + t) ∈ H) : a = 0 := by
  classical
  obtain ⟨ξ, hξ⟩ := hNonzero
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hH ξ hξ
  ext e
  have h : ∑ d ∈ (Finsupp.finite_of_degree_eq e.degree).toFinset,
    monomial d (MvPowerSeries.coeff d a) =
      (0 : MvPolynomial σ ℂ) := by
    refine funext_set (fun j => (fun t : ℝ => exp (Real.pi * I * (ξ j + t * I))) '' Set.Ioo 0 r)
      (fun j => ?_)
      fun x hx => ?_
    · refine (Set.Ioo_infinite hr).image fun t _ u _ htu => ?_
      simpa [norm_exp, Real.pi_ne_zero] using congrArg norm htu
    · choose t ht hx using fun j => hx j (Set.mem_univ j)
      have hm : (fun j => ξ j + t j * I) ∈ H := hb ((dist_pi_lt_iff hr).2 fun j => by
        simpa [abs_of_pos (ht j).1] using (ht j).2)
      have h0 := ha.norm_degree_sum_le_of_translate_bound (m := 0) (fun u => ⟨hs _ hm u, norm_zero.le⟩) e.degree
      rw [map_zero, map_sum, ← norm_le_zero_iff]
      simpa only [eval_monomial, fourier_monomial_eq_prod, ← funext hx] using h0
  simpa [coeff_sum, coeff_monomial] using congrArg (fun P : MvPolynomial σ ℂ => P.coeff e) h

theorem HasFourierExpansion.norm_le_geometric_tail_of_coeff_vanishing (ha : HasFourierExpansion H a F) {k : ℕ}
    (hk : ∀ d : σ →₀ ℕ, d.degree < k → MvPowerSeries.coeff d a = 0) {ξ : σ →
      ℂ} (hξ : ξ ∈ H) {ε m : ℝ} (hε : 0 < ε)
    (hm : ∀ t : ℂ, t.im = -ε → (fun j => ξ j + t) ∈ H ∧ ‖F fun j => ξ j + t‖ ≤ m) :
    ‖F ξ‖ ≤ m * Real.exp (-(Real.pi * ε)) ^ k / (1 - Real.exp (-(Real.pi * ε))) := by
  have h1 (n : ℕ) : ∑' d :
    (fun d : σ →₀ ℕ => d.degree) ⁻¹' {n}, MvPowerSeries.coeff d.1 a * fourierMonomial d.1 ξ =
      ∑ d ∈ (Finsupp.finite_of_degree_eq n).toFinset,
        MvPowerSeries.coeff d a * fourierMonomial d ξ := by
    rw [← Finset.tsum_subtype', Set.Finite.coe_toFinset]
    rfl
  have h2 := (ha ξ hξ).tsum_fiberwise fun d : σ →₀ ℕ => d.degree
  simp only [h1] at h2
  have h3 (n : ℕ) :
    ‖∑ d ∈ (Finsupp.finite_of_degree_eq n).toFinset, MvPowerSeries.coeff d a * fourierMonomial d ξ‖ ≤
      m * Real.exp (-(Real.pi * ε)) ^ n := by
    have h4 := ha.norm_degree_sum_le_of_translate_bound (ξ := fun j => ξ j + -(ε * I)) (m := m)
      (fun t => by simpa only [add_assoc] using hm (-(ε * I) + t) (by simp)) n
    have h5 (d : σ →₀ ℕ) (hd : d ∈ (Finsupp.finite_of_degree_eq n).toFinset) :
        MvPowerSeries.coeff d a * fourierMonomial d ξ = MvPowerSeries.coeff d a *
          fourierMonomial d (fun j => ξ j + -(ε * I)) * exp (Real.pi * I * (ε * I)) ^ n := by
      rw [mul_assoc, ← show d.degree = n by simpa using hd, ← fourier_monomial_diagonal_shift]
      simp
    rw [Finset.sum_congr rfl h5, ← Finset.sum_mul, norm_mul, norm_pow, norm_exp]
    simpa using mul_le_mul_of_nonneg_right h4 (pow_nonneg (Real.exp_pos (-(Real.pi * ε))).le n)
  have hHasSum := (hasSum_nat_add_iff' k).2 h2
  rw [Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun d hd => by
    rw [hk d (by simpa [show d.degree = n by simpa using hd] using hn), zero_mul], sub_zero] at hHasSum
  refine hHasSum.norm_le_of_bounded ((hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hε)))).mul_left _) fun n =>
      (h3 _).trans_eq ?_
  ring

end BoundedFourierSystems

section

namespace BoundedFourierSystems

open Complex MvPolynomial

private theorem eval_smul_of_is_homogeneous7 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (c : ℂ) (p : ι → ℂ) : eval (c • p) P = c ^ k * eval p P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : d.degree = k := by_contra fun n => mem_support_iff.1 hd (hP.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, e]
  ring

private theorem norm_eval_le_sum_coeff_mul_pow {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k)
    (p : ι → ℂ) : ‖eval p P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖p‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine norm_sum_le_of_le _ fun d hd => ?_
  have e : d.degree = k := by_contra fun n => mem_support_iff.1 hd (hP.coeff_eq_zero n)
  rw [norm_mul, norm_prod, ← e, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  gcongr
  exact norm_le_pi_norm p i

private theorem scaled_geometric_tail_le_half {B k : ℕ} (hB : 0 < B) (hk : k ≠ 0) :
    (B : ℝ) ^ k * Real.exp (-(Real.pi * (1 / B))) ^ (B ^ 2 * k + 1) /
      (1 - Real.exp (-(Real.pi * (1 / B)))) ≤
      1 / 2 := by
  have b1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have prodB : (0 : ℝ) < B := by linarith
  have pi := Real.pi_gt_three
  set q := Real.exp (-(Real.pi * (1 / B))) with hq
  have q0 : 0 < q := Real.exp_pos _
  have h₁ : q * (Real.pi * (1 / B) + 1) ≤ 1 := by
    calc _ ≤ q * Real.exp (Real.pi * (1 / B)) := by gcongr; exact Real.add_one_le_exp _
      _ = 1 := by rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h₂ : q * Real.pi ≤ B * (1 - q) := by
    have : q * Real.pi = B * (q * (Real.pi * (1 / B))) := by field_simp
    rw [this]
    gcongr
    linarith
  have hOneSubQPos : 0 < 1 - q := pos_of_mul_pos_left (a := 1 - q) (b := B) (by nlinarith) prodB.le
  have h₃ : B * q ^ (B ^ 2) ≤ 1 / B := by
    have e : q ^ (B ^ 2) = Real.exp (-(Real.pi * B)) := by
      rw [hq, ← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have l : (B : ℝ) ≤ Real.exp B := by linarith [Real.add_one_le_exp (B : ℝ)]
    have l₂ : (B : ℝ) * B ≤ Real.exp (Real.pi * B) := by
      calc _ ≤ Real.exp B * Real.exp B := by gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    rw [e, Real.exp_neg, le_div_iff₀ prodB, mul_right_comm, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact l₂
  have h₄ : (B * q ^ (B ^ 2)) ^ k ≤ 1 / B :=
    (pow_le_of_le_one (by positivity) (h₃.trans ((div_le_one prodB).2 b1)) hk).trans h₃
  rw [div_le_iff₀ hOneSubQPos, pow_succ, pow_mul, ← mul_assoc, ← mul_pow]
  calc _ ≤ 1 / B * q := by gcongr
    _ ≤ _ := by
      rw [one_div_mul_eq_div, div_le_iff₀ prodB]
      nlinarith

namespace System

variable {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)

noncomputable def expansion2 (s : S) (i : ι) : MvPowerSeries σ ℂ := (X.boundedFourier s i).choose

theorem has_fourier_expansion_value (s : S) (i : ι) :
    HasFourierExpansion X.domain (X.expansion2 s i) fun ξ => X.value s ξ i :=
  (X.boundedFourier s i).choose_spec.1

theorem coeff_is_sum_of_roots_of_unity (s : S) (i : ι) (d : σ →₀ ℕ) :
    IsSumOfRootsOfUnity ((d.degree + 2) ^ B) (MvPowerSeries.coeff d (X.expansion2 s i)) :=
  (X.boundedFourier s i).choose_spec.2 d

private theorem value_mem_cone (s : S) {ξ : σ → ℂ} (h : ξ ∈ X.domain) : X.value s ξ ∈ X.cone2 :=
  ⟨s, ξ, h, 1, one_ne_zero, (one_smul _ _).symm⟩

private theorem halve_eval_bound_of_coeff_vanishing {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (hk : k ≠ 0)
    (h : ∀ s (d : σ →₀ ℕ), d.degree ≤ B ^ 2 * k → MvPowerSeries.coeff d (aeval (X.expansion2 s) P) = 0)
      {m : ℝ}
    (m0 : 0 ≤ m) (hm : ∀ p ∈ X.cone2, ‖eval p P‖ ≤ m * ‖p‖ ^ k) :
    ∀ p ∈ X.cone2, ‖eval p P‖ ≤ m * (1 / 2) * ‖p‖ ^ k := by
  rintro _ ⟨s, ξ, hξ, c, -, rfl⟩
  obtain ⟨s', η, hη, c', -, e⟩ := X.reduce s ξ hξ
  have prodB : (0 : ℝ) < B := by exact_mod_cast X.pos
  have key := (HasFourierExpansion.aeval (X.has_fourier_expansion_value s') P).norm_le_geometric_tail_of_coeff_vanishing (k := B ^ 2 * k + 1)
    (fun d hd => h s' d (Nat.lt_succ_iff.1 hd)) (X.hSiegel4 hη) (ε := 1 / B)
    (m := m * (B * ‖X.value s' η‖) ^ k) (by positivity) fun t ht => by
      obtain ⟨l₁, l₂⟩ := X.lower η hη t (by rw [ht, neg_div])
      refine ⟨l₁, (hm _ (X.value_mem_cone s' l₁)).trans ?_⟩
      gcongr
      exact l₂ s'
  have hPosAux := scaled_geometric_tail_le_half X.pos hk
  have fin : ‖eval (X.value s' η) P‖ ≤ m * (1 / 2) * ‖X.value s' η‖ ^ k := by
    refine key.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPosAux m0)
      (by positivity)))
    ring
  rw [e, smul_smul, eval_smul_of_is_homogeneous7 hP, norm_mul, norm_pow, norm_smul, mul_pow,
    mul_left_comm]
  gcongr

theorem eval_eq_zero {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (h : ∀ s (d : σ →₀ ℕ), d.degree ≤ B ^ 2 * k →
      MvPowerSeries.coeff d (aeval (X.expansion2 s) P) = 0) :
    ∀ p ∈ X.cone2, eval p P = 0 := by
  by_cases hk : k = 0
  · rintro _ ⟨s, -⟩
    rw [hk, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
    have := h s 0 (by simp)
    rw [hP, aeval_C] at this
    rw [hP, eval_C]
    simpa [MvPowerSeries.algebraMap_apply] using this
  have all (n : ℕ) :
    ∀ p ∈ X.cone2, ‖eval p P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * (1 / 2) ^ n * ‖p‖ ^ k := by
    induction n with
    | zero => simpa using fun p _ => norm_eval_le_sum_coeff_mul_pow hP p
    | succ n ih =>
      simpa only [pow_succ, mul_assoc] using X.halve_eval_bound_of_coeff_vanishing hP hk h (by positivity) ih
  intro p hp
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by
    norm_num)).const_mul
    (∑ d ∈ P.support, ‖P.coeff d‖)).mul_const (‖p‖ ^ k)
  simpa using ge_of_tendsto' lim fun n => all n p hp

theorem aeval_expansion_eq_zero_of_vanishes_on_cone (hNonzero : X.cone2.Nonempty) {P : MvPolynomial ι ℂ} (h : ∀ p ∈ X.cone2,
    eval p P = 0) (s : S) :
    aeval (X.expansion2 s) P = 0 := by
  obtain ⟨-, -, ξ, hξ, -⟩ := hNonzero
  refine HasFourierExpansion.eq_zero_of_represents_zero (fun η hη => ?_) X.isOpen ⟨ξ, hξ⟩ fun η hη t => X.stageCompat η hη t (by
    simp)
  simpa only [h _ (X.value_mem_cone s hη)] using HasFourierExpansion.aeval (X.has_fourier_expansion_value s) P η hη

end System

end BoundedFourierSystems

end
