/- Reading edition
Shows variables and constants are bounded integer polynomials and that evaluation factors
through a cleared numerator with an inverse denominator, then transfers coordinate degree
and size bounds across stages.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2

private lemma bounded_X_of_one_le2 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    Bounded2 n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma bounded_one9 {σ : Type} (n : ℕ) : Bounded2 n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma bounded_scale_polynomial {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    Bounded2 n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact bounded_one9 n
  · exact bounded_X_of_one_le2 hn _

private lemma eval_eq_mul_cleared_numerator_zero (hF : ComplementaryPowerCancellation) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : SectionInputIndex s r φ → R) (E : R) (hE : evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : evaluationHom2 c x a = E * evaluationHom2 c x (scaledPoly P 𝓛 g 0 a) := by
  have hEPrime : E * ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ weight13 g = 1 := by
    rw [mul_comm]
    simpa [exists_shift_large_norm_denominator, map_prod, map_pow] using hE
  have h := hF R (FactorIndex s r φ) (fun i => evaluationHom2 c x (stageFactorPoly P 𝓛 i)) (weight13 g) 0 E
    (evaluationHom2 c x a) (fun _ => Nat.zero_le _) hEPrime
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [scaledPoly, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem stage_coordinate_bound_transfer : StageEntryPolynomialRepresentation := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr hEntryBound R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, Bounded2 ((g + 2) ^ 4) a → q (evaluationHom2 c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, eval_eq_mul_cleared_numerator_zero hF P 𝓛 g c x E hE a⟩
  have partitionEntropy : ∀ j f i, q (E * evaluationHom2 c x (entryNumeratorPoly P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (hEntryBound j f i).1, rfl⟩
  have rescaleUnit : ∀ j f i a, entryNumeratorPoly P 𝓛 g j f i = scaledPoly P 𝓛 g 0 a → q (evaluationHom2 c x a) :=
    fun j f i a h => ⟨_, (hEntryBound j f i).1, by rw [h]; exact eval_eq_mul_cleared_numerator_zero hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (bounded_X_of_one_le2 hpos _), fun k => free _ (bounded_X_of_one_le2 hpos _)⟩,
    fun a => ⟨free _ (bounded_X_of_one_le2 hpos _), free _ (bounded_scale_polynomial hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact rescaleUnit 0 f (.inl (.inl (.inl none))) _ rfl
  · exact partitionEntropy 0 f _
  · exact partitionEntropy 0 f _
  · exact partitionEntropy _ f _
  · exact rescaleUnit 0 f (.inr none) _ rfl
  · exact rescaleUnit (j.getD 0) f (.inr (some q')) _ rfl

end ArithmeticCore.FixedDegree2
