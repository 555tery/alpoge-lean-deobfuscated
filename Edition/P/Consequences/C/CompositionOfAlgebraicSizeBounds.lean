/- Reading edition
Combines algebraic size bounds over two algebraically independent parameter families to
obtain a bound over the original family using four iterations of the growth function.
-/

module
public import P.Consequences.A.AlgebraicSizeOfPolynomialRootsPart2

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem alg_of_size_of_le2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hHNe5, hHBound9, hHx⟩ := hx
  exact ⟨H, hHNe5, BoundedSpecialisation.bounded_mono91 h hHBound9, hHx⟩

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using BoundedSpecialisation.bounded_C (σ := σ) (g := g) 1 (by simpa using Nat.one_le_two_pow)

private theorem aeval_int_injective_of_algebraic_independent {ν K : Type} [Field K] [CharZero K] {v : ν → K} (hWitness : AlgebraicIndependent ℚ v) :
    Function.Injective (aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) := by
  intro p q hpq
  refine map_injective (algebraMap ℤ ℚ) (fun a b h => by simpa using h)
    (algebraicIndependent_iff_injective_aeval.1 hWitness ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

theorem alg_of_size_trans_independent2 {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) {K τ ν : Type} [Field K] [CharZero K] [Finite τ]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (v : ν → K) (hWitness : AlgebraicIndependent ℚ v) {g m : ℕ}
    (hgm : g ≤ m) (hvs : ∀ t, AlgOfSize2 m y (v t)) (x : K)
    (hx : AlgOfSize2 g v x) : AlgOfSize2 (G^[4] m) y x := by
  classical
  have := Fintype.ofFinite τ
  have hResult2 : Size2.QuotientClosure G := hT.1.2.1
  let E : IndependentParameterField := { K := K, τ := τ, y := y, indep := hy }
  obtain ⟨H, hHNe5, hHBound9, hHx⟩ := hx
  let φ : MvPolynomial ν ℤ →+* K := ((aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) : MvPolynomial ν ℤ →+* K)
  let Q := optionEquivLeft ℤ ν H
  have hQb : UnivariateCoefficientBound g Q := BoundedSpecialisation.univariateCoefficientBound_optionEquivLeft hHBound9
  let R : Polynomial K := Q.map φ
  have hRBound : R ≠ 0 := by
    intro h
    refine hHNe5 ((optionEquivLeft ℤ ν).injective ?_)
    rw [map_zero]
    exact Polynomial.map_injective φ (aeval_int_injective_of_algebraic_independent hWitness) (h.trans (Polynomial.map_zero φ).symm)
  have hdeg : R.natDegree ≤ G m := Polynomial.natDegree_map_le.trans (hQb.1.trans (hgm.trans (hG.lowerTail m).le))
  have hRealization : R.eval x = 0 := by
    rw [Polynomial.eval_map, BoundedSpecialisation.eval2_optionEquivLeft_aeval]
    exact hHx
  have hCoeffBound : ∀ i, AlgOfSize2 (G m) E.y (R.coeff i) := by
    intro i
    rw [Polynomial.coeff_map]
    refine (hResult2 E m ν).1 v (φ (Q.coeff i)) hvs
      ⟨Q.coeff i, 1, BoundedSpecialisation.bounded_mono91 hgm (hQb.2 i), bounded_one m, ?_, ?_⟩
    · simp
    · simp [φ]
  have hRoot5 := alg_of_size_of_polynomial_root hT E (G m) R x hRBound hdeg hCoeffBound hRealization
  refine alg_of_size_of_le2 ?_ hRoot5
  have h1 : 2 * G m + 2 ≤ G^[2] m := by
    have h := hG.mul_le_next_iterate2 (i := 1) (b := m) (x := G^[1] m + 2) (y := 2) le_rfl (by omega)
    rw [Function.iterate_one] at h
    nlinarith
  exact (hG.growth_le_step h1).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)

end ArithmeticResults.LogCotangent2.FramePeriodReduction
