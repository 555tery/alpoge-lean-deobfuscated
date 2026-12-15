/- Reading edition
Defines good chart data via stable nonvanishing structures, divisor identities and unit
valuations, proves unit valuation lemmas, and assembles existence of such data, including
closure under inverting the transcendental element.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

namespace ArithmeticCore.Pipeline.GoodChartData
open coordinateData.V IsLocalRing Module
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → Place2 K L}
  {d : Derivation K L L} {C : Divisor3 K L} {f η : L}

variable (W Q d C f η) in
structure GoodGeneratorData : Prop where
  components2 : ∃ ν : MarkedReductionData W f Q, ν.HasSimpleMarkedFibersAndDivisor ∧
    ∀ V ∈ residualTranscendenceLocus W f, 2 * V.g - 1 + ν.componentBranchCount V ≤ (principalDivisorOfFunction (ResidueField W) (V.reduce2 f))⁻.degree
  ne : η ≠ 0
  div : principalDivisorOfFunction K η + 16 • (C + ∑ j, point2 (Q j)) = 2 • (principalDivisorOfFunction K f)⁻
  unit : ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation (η / d f ^ 16) = 1

theorem valuation_eq_one_of_unit2 {U : ValuationSubring L} {x : L} (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  have := (U.valuation_le_one_iff _).2 h'
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 h0)] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 h) this

theorem valuation_eq_one_of_symmetric {U : ValuationSubring L} {x : L} (h : HasTranscendentalResidue K U x) : U.valuation x = 1 :=
  le_antisymm ((U.valuation_le_one_iff _).2 h.1) (by simpa using h.2 0)

theorem stage_values_congr {f' : L} {ν : MarkedReductionData W f Q} {ν' : MarkedReductionData W f' Q} (h : ν'.N = ν.N) (h' : ν'.points9 = ν.points9)
    (V : ResidualTranscendentalValuation L W) : ν'.componentBranchCount V = ν.componentBranchCount V ∧ ν'.formally_smooth_special_fiber V = ν.formally_smooth_special_fiber V := by
  simp only [MarkedReductionData.formally_smooth_special_fiber, MarkedReductionData.componentBranchCount, h, h', and_self]

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] (h : HypGeneration) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem valuation_derivation_ratio_eq_one (hd : d ≠ 0) (V : ResidualTranscendentalValuation L W) {x y : L} (hx : HasTranscendentalResidue K V.V x) (hy : HasTranscendentalResidue K V.V y) :
    V.V.valuation (d x / d y) = 1 := by
  obtain ⟨x0, -, _, -, a⟩ := h.derive K L W hW d hd V x hx
  obtain ⟨hyPos, -, _, -, b⟩ := h.derive K L W hW d hd V y hy
  exact valuation_eq_one_of_unit2 (div_ne_zero x0 hyPos) (b x hx.1).1 (by rw [inv_div]; exact (a y hy.1).1)

theorem exists_stable_model (hQ : Function.Injective Q) (hg : 2 < 2 * genus2 K L + m) :
    ∃ (f : L) (ν : MarkedReductionData W f Q), ν.IsStable2 := by
  obtain ⟨f, ⟨ν⟩⟩ := h.semistable K L W hW m Q hQ
  induction e : (residualTranscendenceLocus W f).ncard using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases c : ν.IsStable2
    · exact ⟨f, ν, c⟩
    · obtain ⟨f', ⟨ν'⟩, lt⟩ := h.contract K L W hW f m Q ν hg c
      exact ih _ (e ▸ lt) f' ν' rfl

theorem exists_stable_nonvanishing (ν : MarkedReductionData W f Q) (hν : ν.IsStable2) : ∃ (f : L) (ν : MarkedReductionData W f Q), ν.IsStable2 ∧ ν.HasSimpleMarkedFibersAndDivisor := by
  obtain ⟨-, ⟨c, -, -, hc⟩, slotDegree⟩ := h.sections K L W hW f ν.tr
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨n, hn⟩ := ((h.closure K L W hW f ν.tr).1.image fun V => 2 * V.g + 2 * ν.formally_smooth_special_fiber V + 2).bddAbove
  obtain ⟨c', -, -, hc'⟩ := slotDegree c c |n|
  obtain ⟨_, f', ν', -, e, e₁, e₂, t, -⟩ := h.matrixPair K L W hW f m Q ν c' fun V hf => by
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    have := finite_dimensional_over_parameter tr
    have p : (1 : ℤ) ≤ (c.E V).degree := by
      rw [hc V hf, degree_pole_divisor_eq_finrank tr]; exact_mod_cast finrank_pos
    have := hn ⟨V, hf, rfl⟩
    rw [hc', map_add, map_zsmul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left p (abs_nonneg n)
    have := le_abs_self n
    dsimp only at *
    omega
  exact ⟨f', ν', fun V hf => by rw [(stage_values_congr e₁ e₂ V).2]; exact hν V (e ▸ hf), t⟩

theorem exists_good_chart_data (hd : d ≠ 0) (hC : IsDerivationDivisor d C) (ν : MarkedReductionData W f Q) (hν : ν.IsStable2) (ht : ν.HasSimpleMarkedFibersAndDivisor) :
    ∃ f η, GoodGeneratorData W Q d C f η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.toImportedCharts K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ residualTranscendenceLocus W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.formally_smooth_special_fiber V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.matrixPair K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, hVAux3⟩ := (h.closure K L W hW f ν.tr).2.1
  have hEtaPos : η ≠ 0 := fun z => by simpa [z] using (hV V₀ hVAux3).1
  have d0 := derivation_ne_zero_of_transcendental3 hd ν.tr
  refine ⟨f', η * η * d f ^ 16, ⟨ν', t, fun V hf => ?_⟩, by simp [hEtaPos, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.componentBranchCount V ≤ ν.formally_smooth_special_fiber V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (stage_values_congr e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, principal_divisor_mul (mul_ne_zero hEtaPos hEtaPos) (pow_ne_zero _ d0), principal_divisor_mul hEtaPos hEtaPos, ← zpow_natCast, principal_divisor_zpow]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, valuation_derivation_ratio_eq_one h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem GoodGeneratorData.inv2 (hd : d ≠ 0) (hC : IsDerivationDivisor d C) (H : GoodGeneratorData W Q d C f η) : GoodGeneratorData W Q d C f⁻¹ (η * f ^ 2) := by
  obtain ⟨ν, t, deg⟩ := H.components2
  obtain ⟨⟨ν', e₁, e₂, t'⟩, -⟩ := h.toImportedCharts K L W hW f m Q ν t d C hd hC
  have e := (h.closure K L W hW f ν.tr).2.2.1
  have hAtZero3 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  refine ⟨⟨ν', t', fun V hf => ?_⟩, mul_ne_zero H.ne (pow_ne_zero _ hAtZero3), ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    rw [(stage_values_congr e₁ e₂ V).1, V.reduce_inv3 (valuation_eq_one_of_symmetric hf), ← zpow_neg_one, principal_divisor_zpow, neg_one_zsmul, negPart_neg,
      degree_zero_divisor_eq_finrank tr, ← degree_pole_divisor_eq_finrank tr]
    exact deg V hf
  · rw [principal_divisor_mul H.ne (pow_ne_zero _ hAtZero3), add_right_comm, H.div, ← zpow_neg_one, ← zpow_natCast, principal_divisor_zpow, principal_divisor_zpow,
      neg_one_zsmul, negPart_neg, eq_add_of_sub_eq (posPart_sub_negPart (principalDivisorOfFunction K f))]
    module
  · have hf' : V ∈ residualTranscendenceLocus W f := e ▸ hf
    have d0 := derivation_ne_zero_of_transcendental3 hd ν.tr
    have : η * f ^ 2 / d f⁻¹ ^ 16 = η / d f ^ 16 * f ^ 2 * (d f / d f⁻¹) ^ 16 := by
      rw [div_pow]; field_simp
    rw [this, map_mul, map_mul, map_pow, map_pow, H.unit V hf', valuation_eq_one_of_symmetric hf', valuation_derivation_ratio_eq_one h hW hd V hf' hf]
    simp

end ArithmeticCore.Pipeline.GoodChartData
