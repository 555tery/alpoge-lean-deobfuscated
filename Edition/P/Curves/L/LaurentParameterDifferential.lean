/- Reading edition
Computes coefficients of formal derivatives of Laurent series, showing integrality is
preserved and order one series have nonzero derivative of order zero, yielding the
parameter differential step.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



open scoped LaurentSeries

namespace parameter_differential_step

lemma laurent_derivative_coeff {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    Nat.cast_one]

lemma laurent_derivative_order_nonneg {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  by_cases h : LaurentSeries.derivative F f = 0
  · simp [h]
  rw [HahnSeries.le_order_iff_forall h]
  intro n hn
  rw [laurent_derivative_coeff]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h1 hf), smul_zero]
  · rw [h1, zero_smul]

lemma laurent_derivative_ne_zero_of_order_one {F : Type} [Field F] (f : F⸨X⸩) (hf : f.order = 1) :
    LaurentSeries.derivative F f ≠ 0 ∧ (LaurentSeries.derivative F f).order = 0 := by
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [laurent_derivative_coeff, zero_add, one_smul, ← hf]
    exact fun h => hfNe (HahnSeries.coeff_order_eq_zero.1 h)
  have h0 : LaurentSeries.derivative F f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  exact ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
    (laurent_derivative_order_nonneg f (by rw [hf]; norm_num))⟩

end parameter_differential_step

theorem parameter_differential_step : ParameterDifferentialStep := by
  intro g F _ _ C x τ hτ
  obtain ⟨j, hj⟩ := (g.hSectionAux3 F C).1 x
  have hValEq : (j τ).order = 1 := ((g.pointAbove F C x j hj).1 τ).1 hτ
  have hff := (g.words' F C).1
  have hmem : ∀ f, f ∈ localRing2 x.centre2 ↔ 0 ≤ (j f).order := fun f => (hj.2 f).symm
  have hStepError : Transcendental F τ := by
    intro halg
    obtain ⟨c, hc⟩ := hff.2 τ halg
    have h0 : (j τ).order = 0 := by
      rw [← hc, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      exact HahnSeries.order_C
    omega
  refine ⟨hStepError, (hmem τ).2 (by rw [hValEq]; norm_num), fun f hf => ?_⟩
  obtain ⟨s, hs⟩ :=
    ((g.parameter_and_mass_invariance F C 1).2 τ hStepError).1.2 (power2 F 1 (KaehlerDifferential.D F C.field f))
  have hD :
      KaehlerDifferential.D F C.field f = s • KaehlerDifferential.D F C.field τ := by
    have h := congrArg
      (PiTensorProduct.subsingletonEquiv (R := C.field) (s := fun _ : Fin 1 => Ω[C.field⁄F]) 0) hs
    simpa [power2] using h.symm
  refine ⟨s, ?_, hD⟩
  have hch := g.chain F C.field hff j τ 1 ⟨τ, hValEq⟩ hStepError one_pos
  have hds := (hch.2 f s).1 hD
  obtain ⟨hdNonneg, hDistO⟩ := parameter_differential_step.laurent_derivative_ne_zero_of_order_one (j τ) hValEq
  rw [hmem]
  by_cases hjs : j s = 0
  · rw [hjs]
    simp
  have hfd := parameter_differential_step.laurent_derivative_order_nonneg (j f) ((hmem f).1 hf)
  rw [hds, HahnSeries.order_mul hjs hdNonneg, hDistO, add_zero] at hfd
  exact hfd

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
