/- Reading edition
Proves elements of the normalizer of a traceless invertible matrix in SL2(𝔽ₚ) are
determined by their first column, via adjugate twisted commutation and triviality of
unipotent normalizers.
-/

module
public import P.Arithmetic.C.CartanAndIsotropicStatements

public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix
open scoped MatrixGroups

namespace CartanNormalizerFirstColumnInjective

variable {p : ℕ} [Fact p.Prime]

theorem exists_sign_commute_of_mem_normalizer {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ cartanNormalizer J) : ∃ s : ZMod p, s * s = 1 ∧ g.1 * J = s • (J * g.1) := by
  simp only [cartanNormalizer, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, one_mul 1, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, by rw [h, neg_smul, one_smul]⟩

theorem adjugate_twisted_commute {J A : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (hs : s * s = 1)
    (hA : A.det = 1) (h : A * J = s • (J * A)) : A.adjugate * J = s • (J * A.adjugate) := by
  have h1 : A.adjugate * A = 1 := by rw [adjugate_mul, hA, one_smul]
  have h2 : A * A.adjugate = 1 := by rw [mul_adjugate, hA, one_smul]
  have hExists5 : J * A = s • (A * J) := by rw [h, smul_smul, hs, one_smul]
  calc A.adjugate * J = A.adjugate * (J * A) * A.adjugate := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
    _ = s • (J * A.adjugate) := by
        rw [hExists5, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem adjugate_mul_twisted_commute {J A B : Matrix (Fin 2) (Fin 2) (ZMod p)} {s s' : ZMod p}
    (hs : s * s = 1) (hA : A.det = 1) (hDvd : A * J = s • (J * A)) (hJPrime3 : B * J = s' • (J * B)) :
    A.adjugate * B * J = (s * s') • (J * (A.adjugate * B)) := by
  rw [Matrix.mul_assoc, hJPrime3, Matrix.mul_smul, ← Matrix.mul_assoc, adjugate_twisted_commute hs hA hDvd,
    Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm s' s]

theorem unipotent_twisted_commute_trivial (hp : p ≠ 2) {J H : Matrix (Fin 2) (Fin 2) (ZMod p)} {σ : ZMod p}
    (hσ : σ * σ = 1) (hStepError : J.trace = 0) (hDetAux4 : J.det ≠ 0) (hTopLeft : H 0 0 = 1) (hEntry2 : H 1 0 = 0)
    (hPowEq : H 1 1 = 1) (hHAux5 : H * J = σ • (J * H)) : H 0 1 = 0 := by
  have two : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)
  rw [trace_fin_two] at hStepError
  rw [det_fin_two] at hDetAux4
  have hEntryZeroZero := congrFun (congrFun hHAux5 0) 0
  have hUpperRight := congrFun (congrFun hHAux5 0) 1
  have hLowerLeft := congrFun (congrFun hHAux5 1) 0
  simp only [mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, hTopLeft, hEntry2, hPowEq] at hEntryZeroZero hUpperRight hLowerLeft
  by_contra ht
  apply hDetAux4
  rcases mul_self_eq_one_iff.mp hσ with rfl | rfl
  · have hc : J 1 0 = 0 := by
      have : H 0 1 * J 1 0 = 0 := by linear_combination hEntryZeroZero
      exact (mul_eq_zero.mp this).resolve_left ht
    have ha : J 0 0 = 0 := by
      have : (2 * H 0 1) * J 0 0 = 0 := by linear_combination -hUpperRight + H 0 1 * hStepError
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two ht)
    rw [ha, hc]; ring
  · have hc : J 1 0 = 0 := by
      have : 2 * J 1 0 = 0 := by linear_combination hLowerLeft
      exact (mul_eq_zero.mp this).resolve_left two
    have ha : J 0 0 = 0 := by
      have : 2 * J 0 0 = 0 := by linear_combination hEntryZeroZero - H 0 1 * hc
      exact (mul_eq_zero.mp this).resolve_left two
    rw [ha, hc]; ring

end CartanNormalizerFirstColumnInjective

open CartanNormalizerFirstColumnInjective in
theorem cartan_normalizer_first_column_injective : CartanNormalizerFirstColumnInjective := by
  intro p _ hp J hStepError hDetAux4 g hg g' hg' hZeroAux hAux2
  obtain ⟨s, hs, hgStep⟩ := exists_sign_commute_of_mem_normalizer hg
  obtain ⟨s', hs', hHeightG⟩ := exists_sign_commute_of_mem_normalizer hg'
  have hA : g.1.det = 1 := g.2
  have hB : g'.1.det = 1 := g'.2
  have hHAux5 := adjugate_mul_twisted_commute hs hA hgStep hHeightG
  have hσ : (s * s') * (s * s') = 1 := by linear_combination (s' * s') * hs + hs'
  have hA' := hA
  have hB' := hB
  rw [det_fin_two] at hA' hB'
  have hTopLeft : (g.1.adjugate * g'.1) 0 0 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hA' + g.1 0 1 * hAux2 - g.1 1 1 * hZeroAux
  have hEntry2 : (g.1.adjugate * g'.1) 1 0 = 0 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination g.1 1 0 * hZeroAux - g.1 0 0 * hAux2
  have hPowEq : (g.1.adjugate * g'.1) 1 1 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hB' + g'.1 1 1 * hZeroAux - g'.1 0 1 * hAux2
  have hEntry01 := unipotent_twisted_commute_trivial hp hσ hStepError hDetAux4 hTopLeft hEntry2 hPowEq hHAux5
  have hH : g.1.adjugate * g'.1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hTopLeft, hEntry01, hEntry2, hPowEq]
  apply Subtype.ext
  calc g.1 = g.1 * (g.1.adjugate * g'.1) := by rw [hH, Matrix.mul_one]
    _ = g'.1 := by rw [← Matrix.mul_assoc, mul_adjugate, hA, one_smul, Matrix.one_mul]

end ArithmeticCore.ExtendedVars.RationalPlaces
