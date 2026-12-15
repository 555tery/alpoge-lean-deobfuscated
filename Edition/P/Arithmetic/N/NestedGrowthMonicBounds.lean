/- Reading edition
Combines monic root bounds for sums and products with elementary power inequalities to
control nested squared growth by a power of g plus two and assemble the main growth
statement.
-/

import P.Arithmetic.E.ExplicitGrowthAndCutoffReductions
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.P.PairHeightTransferPreliminaries

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open MvPolynomial ArithmeticCore.V.Vojta
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (polynomial_bound_mono alg_of_size_mono2)

private theorem bounded_mul64 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_const_of_nat_abs_le4 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 m hm

private theorem univariate_coefficient_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => polynomial_bound_mono h (hq.2 k)⟩

private theorem univariate_coefficient_bound_x_sub_c {σ : Type} {n : ℕ} (hn : 1 ≤ n) {c : MvPolynomial σ ℤ} (hc : Bounded2 n c) :
    UnivariateCoefficientBound n (Polynomial.X - Polynomial.C c) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hn, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa [Bounded2] using hc
  · simpa using bounded_const_of_nat_abs_le4 (σ := σ) (g := n) (m := 1) (by simp [Nat.one_le_two_pow])
  · have h0 : (Polynomial.X - Polynomial.C c : Polynomial (MvPolynomial σ ℤ)).coeff (k + 1 + 1) = 0 := by
      simp [Polynomial.coeff_X]
    rw [h0]
    simpa using bounded_const_of_nat_abs_le4 (σ := σ) (g := n) (m := 0) (by simp)

private theorem monic_bound_add_mul (hM : Size2.MonicRootAddMulBound) (hC : Size2.CharacteristicPolynomialBound) {τ K : Type} [Field K]
    (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic)
    (hVSpec : UnivariateCoefficientBound n V) (hFrame : UnivariateCoefficientBound n W) (hα : V.eval₂ (aeval y).toRingHom α = 0)
    (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ UnivariateCoefficientBound ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ UnivariateCoefficientBound ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW hVSpec hFrame hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, univariate_coefficient_bound_mono hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, univariate_coefficient_bound_mono hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem succ_le_pow_succ {B k x : ℕ} (hB : 2 ≤ B) (h : x ≤ B ^ k) : x + 1 ≤ B ^ (k + 1) := by
  have h1 : 1 ≤ B ^ k := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

private theorem nested_square_bound_le_pow {B k k' m : ℕ} (hB : 2 ≤ B) (hm : m + 1 ≤ B ^ k) (hk : 4 * k + 1 ≤ k') :
    (m ^ 2 + 2 * m + 1) ^ 2 + 1 ≤ B ^ k' := by
  have e : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [e]
  have h4 : (m + 1) ^ 4 ≤ B ^ (4 * k) := by rw [pow_mul']; exact Nat.pow_le_pow_left hm 4
  exact (succ_le_pow_succ hB h4).trans (Nat.pow_le_pow_right (by omega) hk)

private theorem iterated_size_bounds {g n0 n1 hFirstBound4 : ℕ} (h0 : n0 = g * g + 1) (h1 : n1 = (n0 ^ 2 + 2 * n0 + 1) ^ 2)
    (h2 : hFirstBound4 = (n1 ^ 2 + 2 * n1 + 1) ^ 2) :
    1 ≤ n0 ∧ 2 * g ≤ n0 ∧ g + 1 ≤ n0 ∧ n0 ≤ n1 ∧ n1 ≤ hFirstBound4 ∧ hFirstBound4 ≤ (hFirstBound4 + 2) ^ 2 ∧
        (hFirstBound4 + 2) ^ 2 ≤ (g + 2) ^ 200 := by
  have hB : 2 ≤ g + 2 := by omega
  have s0 : n0 + 1 ≤ (g + 2) ^ 2 := by rw [h0]; nlinarith
  have s1 : n1 + 1 ≤ (g + 2) ^ 9 := by rw [h1]; exact nested_square_bound_le_pow hB s0 (by norm_num)
  have s2 : hFirstBound4 + 1 ≤ (g + 2) ^ 37 := by rw [h2]; exact nested_square_bound_le_pow hB s1 (by norm_num)
  have hSumEstimate3 : hFirstBound4 + 2 ≤ (g + 2) ^ 38 := by have := succ_le_pow_succ hB s2; omega
  refine ⟨by omega, by rw [h0]; nlinarith, by rw [h0]; nlinarith, ?_, ?_,
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _), ?_⟩
  · rw [h1, show (n0 ^ 2 + 2 * n0 + 1) ^ 2 = (n0 + 1) ^ 4 by ring]
    exact (Nat.le_succ n0).trans (Nat.le_self_pow (by norm_num) _)
  · rw [h2, show (n1 ^ 2 + 2 * n1 + 1) ^ 2 = (n1 + 1) ^ 4 by ring]
    exact (Nat.le_succ n1).trans (Nat.le_self_pow (by norm_num) _)
  · calc (hFirstBound4 + 2) ^ 2 ≤ ((g + 2) ^ 38) ^ 2 := Nat.pow_le_pow_left hSumEstimate3 2
      _ = (g + 2) ^ 76 := by rw [← pow_mul]
      _ ≤ (g + 2) ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem nested_growth_assembly : EffectiveTranscendence.ArithmeticSizeBoundReduction := by
  intro hMain6 hStep42 hC hM carryDigits E g a b ha hb
  beta_reduce
  set n0 := g * g + 1 with hnNonneg
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set hFirstBound4 := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  obtain ⟨hOneLeN0, hg0, hg1, hPair2, h12, hT, hTLeG⟩ := iterated_size_bounds hnNonneg hn1 hn2
  generalize (g + 2) ^ 200 = top at hTLeG ⊢
  obtain ⟨hia, hy, hm⟩ := hMain6 E.y g a
  replace hia := hia ha
  refine ⟨?_, ?_, alg_of_size_mono2 (by omega) hia.1, alg_of_size_mono2 (by omega) hia.2,
    fun i => alg_of_size_mono2 (by omega) (hy i), fun m hm' => alg_of_size_mono2 (by omega) (hm m hm')⟩
  all_goals
    obtain ⟨hAgreement2, mappedCurve, hca, hcy, hW7, haCoeffBound, haSpec9⟩ := hStep42 E g a ha
    obtain ⟨finalCost, ambient, hcb, hcbY, hFrame, hbCoeffBound, hbSpec10⟩ := hStep42 E g b hb
    have haCoeffMono : UnivariateCoefficientBound n0 mappedCurve := univariate_coefficient_bound_mono (by omega) haCoeffBound
    have hbCoeffMono : UnivariateCoefficientBound n0 ambient := univariate_coefficient_bound_mono (by omega) hbCoeffBound
    have hc : Bounded2 hFirstBound4 (hAgreement2 * finalCost) := polynomial_bound_mono (by omega) (bounded_mul64 hca hcb)
    have hc0 : aeval E.y (hAgreement2 * finalCost) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hcy hcbY
  ·
    have hRoot5 : ∀ c : MvPolynomial E.τ ℤ, (Polynomial.X - Polynomial.C c).eval₂ (aeval E.y).toRingHom
        (aeval E.y c) = 0 := fun c => by simp
    obtain ⟨-, hNeg, hStepLe2, haStepAux, haStepSpec⟩ := monic_bound_add_mul hM hC E.y n0 mappedCurve _ _ _ hW7
        (Polynomial.monic_X_sub_C finalCost)
      haCoeffMono (univariate_coefficient_bound_x_sub_c hOneLeN0 (polynomial_bound_mono (by omega) hcb)) haSpec9 (hRoot5 finalCost)
    obtain ⟨-, hSq2, hScaledSum4, hDropAux, hbStepSpec⟩ := monic_bound_add_mul hM hC E.y n0 ambient _ _ _ hFrame
        (Polynomial.monic_X_sub_C hAgreement2)
      hbCoeffMono (univariate_coefficient_bound_x_sub_c hOneLeN0 (polynomial_bound_mono (by omega) hca)) hbSpec10 (hRoot5 hAgreement2)
    obtain ⟨⟨U, hU, hUNondeg, hEvalZ⟩, -⟩ := monic_bound_add_mul hM hC E.y n1 hNeg hSq2 _ _ hStepLe2 hScaledSum4
        haStepAux hDropAux haStepSpec hbStepSpec
    refine alg_of_size_mono2 hTLeG (carryDigits E.y hFirstBound4 (hAgreement2 * finalCost) U (a + b) hc hc0 hU hUNondeg ?_)
    rw [← hEvalZ, map_mul]; ring_nf
  ·
    obtain ⟨-, U, hU, hUNondeg, hEvalZ⟩ := monic_bound_add_mul hM hC E.y n0 mappedCurve ambient _ _ hW7 hFrame
        haCoeffMono hbCoeffMono haSpec9 hbSpec10
    refine alg_of_size_mono2 hTLeG (carryDigits E.y hFirstBound4 (hAgreement2 * finalCost) U (a * b) hc hc0 hU
        (univariate_coefficient_bound_mono h12 hUNondeg) ?_)
    rw [← hEvalZ, map_mul]; ring_nf

end ArithmeticCore.EffectiveTranscendence
