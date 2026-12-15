/- Reading edition
Shows every prime of a larger number field lies over a prime of the base field, and that
the order of an element scales by the ramification index under extension.
-/

module
public import P.Arithmetic.L.LocalWeightsAndRadicalReduction

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults IsDedekindDomain NumberField

namespace OrderRamificationCompatibility

theorem exists_prime_below2 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal :=
  ⟨⟨w.asIdeal.under (𝓞 F), inferInstance, Ideal.under_ne_bot (𝓞 F) w.ne_bot⟩, rfl⟩

theorem order_algebra_map_eq_ramification_idx_mul {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F)
    (h : w.asIdeal.under (𝓞 F) = v.asIdeal) :
    projectiveVanishingOrder w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * projectiveVanishingOrder v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have he : v.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot
  rw [projectiveVanishingOrder, projectiveVanishingOrder, ← HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K :=
      F) (B := 𝓞 L) L v w x, he,
    WithZero.log_pow, nsmul_eq_mul, mul_neg]

end OrderRamificationCompatibility

theorem prime_below_and_order_scaling : OrderRamificationCompatibility := fun _ _ _ _ _ _ _ =>
  ⟨OrderRamificationCompatibility.exists_prime_below2, OrderRamificationCompatibility.order_algebra_map_eq_ramification_idx_mul⟩

end ArithmeticCore.ExtendedVars.RationalPlaces
