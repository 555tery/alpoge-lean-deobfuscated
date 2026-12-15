/- Reading edition
Uses ramification indices and inertia degrees to compare adic absolute values across
number fields, construct compatible additive valuations and prove weighted radical
monotonicity.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.H.HeightAndAdicTransferProperties
import P.AdditionalResults.R.RadicalFormulaAndWittHenselDescent
import P.AdditionalResults.J.JointHeightAndAdicAbsoluteValues

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace CyclicIsogenyBounds.G.AdicRamification

open NumberField IsDedekindDomain WithZeroMulInt

noncomputable section

theorem to_nnreal_congr_base {b b' : NNReal} (h : b = b') (hb : b ≠ 0) (hb' : b' ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hb m = toNNReal hb' m := by
  subst h; rfl

theorem to_nnreal_pow_base {b : NNReal} (hb : b ≠ 0) {f : ℕ} (hf : f ≠ 0) (hbf : b ^ f ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hbf m = toNNReal hb m ^ f := by
  by_cases hm : m = 0
  · rw [toNNReal_pos_apply hbf hm, toNNReal_pos_apply hb hm, zero_pow hf]
  · rw [toNNReal_neg_apply hbf hm, toNNReal_neg_apply hb hm, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]

section GramInvariance

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem adic_abs_and_norm_of_lies_over (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] :
    0 < v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal ∧
    (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ v.asIdeal.inertiaDeg' w.asIdeal ∧
    ∀ x : E, Core.adicAbs2 w (algebraMap E F x) =
      Core.adicAbs2 v x ^ (v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal) := by
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have hN : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDeg' w.asIdeal :=
    Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  have hf : v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 := by
    intro h0
    have h1 := HeightOneSpectrum.one_lt_absNorm w
    rw [hN, h0, pow_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero he hf), by exact_mod_cast hN, fun x => ?_⟩
  have hAbsNormEqPow : (Ideal.absNorm w.asIdeal : NNReal) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    exact_mod_cast hN
  show (NumberField.HeightOneSpectrum.adicAbv F w (algebraMap E F x)) =
    (NumberField.HeightOneSpectrum.adicAbv E v x) ^ _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NumberField.HeightOneSpectrum.adicAbv_def,
    ← HeightOneSpectrum.valuation_liesOver F v w x, map_pow]
  have key : ∀ m : WithZero (Multiplicative ℤ), toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) m =
      toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) m ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    intro m
    have hbf : (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 :=
      hAbsNormEqPow ▸ NumberField.HeightOneSpectrum.absNorm_ne_zero w
    rw [to_nnreal_congr_base hAbsNormEqPow _ hbf]
    exact to_nnreal_pow_base (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hf hbf m
  rw [key]
  push_cast
  rw [← pow_mul, mul_comm]

end GramInvariance


theorem to_nnreal_eq_zpow_log {b : NNReal} (hb : b ≠ 0) {x : WithZero (Multiplicative ℤ)}
    (hx : x ≠ 0) : toNNReal hb x = b ^ WithZero.log x := by
  rw [toNNReal_neg_apply hb hx]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rfl

open Classical in
def negLogValuationValue {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    WithTop ℤ :=
  if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)

theorem neg_log_value_of_ne_zero {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x ≠ 0) : negLogValuationValue v x = ((-WithZero.log (v x) : ℤ) : WithTop ℤ) := by
  simp [negLogValuationValue, hx]

theorem neg_log_value_of_eq_zero {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x = 0) : negLogValuationValue v x = ⊤ := by
  simp [negLogValuationValue, hx]

def negLogAddValuation {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) :
    AddValuation K (WithTop ℤ) :=
  AddValuation.of (negLogValuationValue v) (neg_log_value_of_eq_zero v rfl) (by simp [negLogValuationValue])
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [neg_log_value_of_eq_zero]
      by_cases hy : y = 0
      · subst hy; simp [neg_log_value_of_eq_zero]
      by_cases hxy : x + y = 0
      · rw [neg_log_value_of_eq_zero v hxy]; exact le_top
      have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
      have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
      have hValAddNeZero : v (x + y) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxy
      rw [neg_log_value_of_ne_zero v hx, neg_log_value_of_ne_zero v hy, neg_log_value_of_ne_zero v hxy]
      have hm := v.map_add x y
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v y) := (WithZero.log_le_log hValAddNeZero hvy).mpr hm
        exact min_le_of_right_le (WithTop.coe_le_coe.mpr (neg_le_neg h1))
      · rw [max_eq_left h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v x) := (WithZero.log_le_log hValAddNeZero hvx).mpr hm
        exact min_le_of_left_le (WithTop.coe_le_coe.mpr (neg_le_neg h1)))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [neg_log_value_of_eq_zero]
      by_cases hy : y = 0
      · subst hy; simp [neg_log_value_of_eq_zero]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      rw [neg_log_value_of_ne_zero v hx, neg_log_value_of_ne_zero v hy, neg_log_value_of_ne_zero v hxy, v.map_mul,
        WithZero.log_mul ((Valuation.ne_zero_iff v).mpr hx) ((Valuation.ne_zero_iff v).mpr hy),
        neg_add, WithTop.coe_add])

theorem neg_log_add_valuation_apply {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    negLogAddValuation v x = negLogValuationValue v x := rfl

section ValuationBounds

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem adic_abs_lt_one_iff_mem_ideal (v : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Core.adicAbs2 v (algebraMap (𝓞 E) E r) < 1 ↔ r ∈ v.asIdeal := by
  show (NumberField.HeightOneSpectrum.adicAbv E v) _ < 1 ↔ _
  unfold NumberField.HeightOneSpectrum.adicAbv
  exact HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) r

theorem lies_over_of_adic_abs_pow (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ)
    (hc : 0 < c) (h : ∀ x : E, Core.adicAbs2 w (algebraMap E F x) = Core.adicAbs2 v x ^ c) :
    w.asIdeal.LiesOver v.asIdeal := by
  constructor
  ext r
  show r ∈ v.asIdeal ↔ algebraMap (𝓞 E) (𝓞 F) r ∈ w.asIdeal
  rw [← adic_abs_lt_one_iff_mem_ideal v r, ← adic_abs_lt_one_iff_mem_ideal w, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 E) E F, h]
  exact (pow_lt_one_iff_of_nonneg (by positivity) hc.ne').symm

theorem adic_abs_eq_norm_zpow_neg (v : HeightOneSpectrum (𝓞 E)) (x : E) (k : ℤ)
    (hk : negLogAddValuation (v.valuation E) x = (k : WithTop ℤ)) :
    Core.adicAbs2 v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  by_cases hx : x = 0
  · rw [neg_log_add_valuation_apply, show negLogValuationValue (v.valuation E) x = ⊤ from if_pos hx] at hk
    exact absurd hk.symm WithTop.coe_ne_top
  rw [neg_log_add_valuation_apply, neg_log_value_of_ne_zero _ hx, WithTop.coe_inj] at hk
  have hvx : v.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv E v x) = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, to_nnreal_eq_zpow_log _ hvx, ← hk, neg_neg,
    NNReal.coe_zpow]
  rfl

end ValuationBounds

end

end CyclicIsogenyBounds.G.AdicRamification

namespace CyclicIsogenyBounds.G

open NumberField IsDedekindDomain

theorem adic_abs_restriction : ExistsPlaceBelow := by
  intro E F _ _ _ _ φ w
  letI : Algebra E F := φ.toAlgebra
  haveI := w.isPrime
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let primeBelow : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := w.asIdeal.under (𝓞 E)
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := Ideal.comap_ne_bot_of_integral_mem hy0 hy (Algebra.IsIntegral.isIntegral y) }
  haveI : w.asIdeal.LiesOver primeBelow.asIdeal := Ideal.over_under w.asIdeal
  obtain ⟨hc, -, hx⟩ := AdicRamification.adic_abs_and_norm_of_lies_over primeBelow w
  exact ⟨primeBelow, _, hc, hx⟩

theorem adic_abs_extension : ExistsPlaceAbove := by
  intro E F _ _ _ _ φ v
  letI : Algebra E F := φ.toAlgebra
  haveI := v.isMaximal
  obtain ⟨Q, hQ, hLiesOver6⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
  let w : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := hLiesOver6
  obtain ⟨hc, -, hx⟩ := AdicRamification.adic_abs_and_norm_of_lies_over v w
  exact ⟨w, _, hc, hx⟩

theorem compatible_additive_valuations : CompatibleAdditiveValuations := by
  intro E F _ _ _ _ φ v w c hc h
  letI : Algebra E F := φ.toAlgebra
  haveI : w.asIdeal.LiesOver v.asIdeal := AdicRamification.lies_over_of_adic_abs_pow v w c hc h
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨AdicRamification.negLogAddValuation (v.valuation E), AdicRamification.negLogAddValuation (w.valuation F),
    v.asIdeal.ramificationIdx' w.asIdeal, Nat.pos_of_ne_zero he, fun x => ?_,
    AdicRamification.adic_abs_eq_norm_zpow_neg v, AdicRamification.adic_abs_eq_norm_zpow_neg w⟩
  rw [AdicRamification.neg_log_add_valuation_apply, AdicRamification.neg_log_add_valuation_apply]
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, AdicRamification.neg_log_value_of_eq_zero _ rfl, AdicRamification.neg_log_value_of_eq_zero _ rfl]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [hn, succ_nsmul, WithTop.add_top]
  have hPhiXNeZero : φ x ≠ 0 := (map_ne_zero φ).mpr hx
  rw [AdicRamification.neg_log_value_of_ne_zero _ hx, AdicRamification.neg_log_value_of_ne_zero _ hPhiXNeZero]
  change _ = _ • (((-WithZero.log (v.valuation E x) : ℤ)) : WithTop ℤ)
  rw [show φ x = algebraMap E F x from rfl, ← HeightOneSpectrum.valuation_liesOver F v w x,
    WithZero.log_pow, ← WithTop.coe_nsmul, smul_neg]

end CyclicIsogenyBounds.G

namespace CyclicIsogenyBounds.G

open NumberField IsDedekindDomain

theorem weighted_radical_monotonicity : WeightedRadicalMonotonicity := by
  classical
  intro E F _ _ _ _ φ t hTNeZero hTCondition
  have hPhiNeZero4 : φ t ≠ 0 := (map_ne_zero φ).mpr hTNeZero
  have hPhiNeOne : φ t ≠ 1 := fun h => hTCondition (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨-, supportE, hSE, hE⟩ := normalized_log_radical_formula E t hTNeZero hTCondition
  obtain ⟨-, supportF, hSupportF, hF⟩ := normalized_log_radical_formula F (φ t) hPhiNeZero4 hPhiNeOne
  have hFinrankENeZero : (Module.finrank ℚ E : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ E); positivity
  have hFinrankFNeZero : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ F); positivity
  rw [hE, hF, mul_div_cancel₀ _ hFinrankENeZero, mul_div_cancel₀ _ hFinrankFNeZero]
  letI : Algebra E F := φ.toAlgebra
  have hExistsPrimeAbove : ∀ v : HeightOneSpectrum (𝓞 E), ∃ w : HeightOneSpectrum (𝓞 F),
      w.asIdeal.LiesOver v.asIdeal := by
    intro v
    haveI := v.isMaximal
    obtain ⟨Q, hQ, hLiesOver6⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
    exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, hLiesOver6⟩
  choose up hExistsPrimeAbove using hExistsPrimeAbove
  have inj : Function.Injective up := by
    intro v v' hUpEq
    have h1 := (hExistsPrimeAbove v).over
    have h2 := (hExistsPrimeAbove v').over
    rw [hUpEq] at h1
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hN1 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)),
      (1 : ℝ) ≤ (Ideal.absNorm u.asIdeal : ℝ) := fun u => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u).le
  have hValuationCriterion : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)) (x : K),
      u.valuation K x = 1 ↔ Core.adicAbs2 u x = 1 := fun u x => ((adic_absolute_value_properties _ u).1 x).symm
  calc ∑ v ∈ supportE, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ supportE, Real.log (Ideal.absNorm (up v).asIdeal : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        haveI := hExistsPrimeAbove v
        obtain ⟨hc, hNN, -⟩ := AdicRamification.adic_abs_and_norm_of_lies_over v (up v)
        have hf : v.asIdeal.inertiaDeg' (up v).asIdeal ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc; exact lt_irrefl _ hc
        rw [hNN]
        exact Real.log_le_log (by linarith [hN1 v]) (le_self_pow₀ (hN1 v) hf)
    _ = ∑ w ∈ supportE.image up, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => inj h)]
    _ ≤ ∑ w ∈ supportF, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨v, hVMemSupport, rfl⟩ := Finset.mem_image.mp hw
          haveI := hExistsPrimeAbove v
          obtain ⟨hc, -, hx⟩ := AdicRamification.adic_abs_and_norm_of_lies_over v (up v)
          have hSupportCondition := (hSE v).mp hVMemSupport
          refine (hSupportF (up v)).mpr ?_
          have key : ∀ x : E, (up v).valuation F (φ x) ≠ 1 ↔ v.valuation E x ≠ 1 := by
            intro x
            rw [Ne, Ne, hValuationCriterion, hValuationCriterion, show φ x = algebraMap E F x from rfl, hx,
              pow_eq_one_iff_of_nonneg (by positivity) hc.ne']
          rw [show (1 : F) - φ t = φ (1 - t) by rw [map_sub, map_one], key, key]
          exact hSupportCondition
        · intro w _ _
          exact Real.log_nonneg (hN1 w)

end CyclicIsogenyBounds.G
