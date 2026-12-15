/- Reading edition
Uses a lower bound on the house of nonzero codifferent elements to place all sufficiently
accurate bounded multipliers in a common nonzero ideal.
-/

import P.NumberFields.T.TraceApproximationCountingAssemblyPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem house_neg3 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem house_sub_le (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← house_neg3 z]
  exact house_add_le x (-z)

private theorem trace_integral_zero : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem integral_add2 {x z : F} (hx : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x)
    (hz : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) z) : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem integral_sub3 {x z : F} (hx : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x)
    (hz : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) z) : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem trace_integral_mul_integer2 {x : F} (hx : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def traceMultiplierIdeal (y : F) : Ideal (𝓞 F) where
  carrier := {t | hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [add_mul]
    exact integral_add2 ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [zero_mul]
    exact trace_integral_zero
  smul_mem' := by
    intro c t ht
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
    push_cast
    rw [mul_assoc]
    exact trace_integral_mul_integer2 ht c

theorem trace_multiplier_ideal_of_house_bound : commonTraceDualApproximationReduction := by
  intro hHouseLower F _ _ g R ε hR hε hApproxCondition
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ num3, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) num3 ∧ house ((s₀ : F) * g - num3) ≤ ε
  · obtain ⟨s₀, hs₀, hHouseSZeroLeR, num3, hWitnessCondition, hApproxWitness⟩ := hex
    have hSZeroCastNeZero : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨num3 / s₀, traceMultiplierIdeal (num3 / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ traceMultiplierIdeal (num3 / (s₀ : F)) := by
        change hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (num3 / s₀))
        rwa [mul_div_cancel₀ _ hSZeroCastNeZero]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s hsMem10 ⟨η, hη, hEq32⟩
      have hCrossMulEq : (s : F) * num3 = (s₀ : F) * η := by
        by_contra hNonzero
        have hd : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s : F) * num3 - (s₀ : F) * η) :=
          integral_sub3 (trace_integral_mul_integer2 hWitnessCondition s) (trace_integral_mul_integer2 hη s₀)
        have hrw : (s : F) * num3 - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - num3) := by ring
        have hCrossDiffHouseLe : house ((s : F) * num3 - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - num3)) := house_sub_le _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - num3) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul hHouseSZeroLeR hEq32 (house_nonneg _) hR)
                  (mul_le_mul hsMem10 hApproxWitness (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have hCrossDiffHouseLower := hHouseLower F _ hd (sub_ne_zero.mpr hNonzero)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (num3 / s₀) = η := by
        rw [mul_div_assoc', hCrossMulEq, mul_div_cancel_left₀ _ hSZeroCastNeZero]
      refine ⟨?_, ?_⟩
      · change hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s : F) * (num3 / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact hEq32
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact trace_integral_zero
    · rintro s hsMem10 ⟨η, hη, hEq32⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, hsMem10, η, hη, hEq32⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end ArithmeticCore.NumberFields
