/- Reading edition
For a nonintegral inverse over a finitely generated algebra, finds a valuation subring
containing the algebra and its derivatives but excluding the corresponding logarithmic
derivative.
-/

module
public import P.Consequences.V.ValuationWitnessViaFiniteNormalization
public import P.Consequences.B.BoundedDerivationAtPrimePolynomial
public import P.Consequences.V.ValuationBoundsForLogDerivatives
public import P.Consequences.D.DiscreteValuationDerivationRescaling

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2

theorem exists_log_deriv_outside_of_not_int {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {s : K}
    (h : ¬ IsIntegral A s⁻¹) :
    ∃ (O : ValuationSubring K) (δ : Derivation ℚ K K),
      (∀ a ∈ A, a ∈ O) ∧ (∀ a ∈ A, δ a ∈ O) ∧ δ s / s ∉ O := by
  obtain ⟨n, T, q, v, R, B, e, hT, hq, hvs, hvAux, hR, hB, hBe, hBMem, hunit, hAB⟩ :=
    exists_valuation_of_not_integral A hA hK h
  have hRLeB : R ≤ B := fun r hr =>
    (hB r).mpr (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  obtain ⟨d, hdR, hDLe3, hqAux⟩ :=
    exists_bounded_deriv_at_prime _ T hT q hq v R B e hR hRLeB hBe hBMem
  obtain ⟨h1, h2⟩ :=
    scaled_deriv_and_log_deriv_valuation v R B hRLeB hBMem (fun b hb => (hB b).mp hb) hunit d hdR hDLe3
      hvAux hqAux
  obtain ⟨δ, hDeltaAux14, hDeltaLe⟩ := exists_bounded_deriv_log_gt_one v (B : Set K) d _ h1 h2
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hvs
  have hvs' : v s < 1 := by
    rw [map_inv₀] at hvs
    exact (one_lt_inv₀ ((Valuation.pos_iff v).mpr hs0)).mp hvs
  refine ⟨v.valuationSubring, δ,
    fun a ha => (v.mem_valuationSubring_iff a).mpr (hBMem a (hAB a ha)),
    fun a ha => (v.mem_valuationSubring_iff _).mpr (hDeltaAux14 a (hAB a ha)), ?_⟩
  rw [v.mem_valuationSubring_iff]
  exact not_le.mpr (hDeltaLe s hs0 hvs')

end ArithmeticResults.GeneratedCotangent2
