/- Reading edition
Shows that a matrix of order dividing p that commutes or anticommutes with an anisotropic
traceless J over ZMod p, p odd, must be the identity, ruling out nonzero singular
commuting matrices.
-/

module
public import P.Arithmetic.T.TorsionFieldAndDivisibilityStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix

private lemma eq_zero_of_commutes_of_det_zero {p : ℕ} [Fact p.Prime]
    {J N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) (hc : N * J = J * N)
    (hd : N.det = 0) : N = 0 := by
  obtain ⟨hStepError, hns⟩ := hIndexJ
  rw [Matrix.trace_fin_two] at hStepError
  rw [Matrix.det_fin_two] at hd
  have hDisjoint : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have hEleven : J 1 1 = -J 0 0 := by linear_combination hStepError
  have hTen : J 1 0 ≠ 0 := by
    intro h0
    apply hns (J 0 0)
    rw [hDisjoint, hEleven, h0]
    ring
  have hEntry2 := congrFun (congrFun hc 1) 0
  have hTopLeft := congrFun (congrFun hc 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hEntry2 hTopLeft
  rw [hEleven] at hEntry2
  have hsq : (J 1 0 * N 0 0 - J 0 0 * N 1 0) ^ 2 + J.det * N 1 0 ^ 2 = 0 := by
    rw [hDisjoint, hEleven]
    linear_combination (J 1 0) ^ 2 * hd - (J 1 0 * N 0 0) * hEntry2 + (J 1 0 * N 1 0) * hTopLeft
  have hN10 : N 1 0 = 0 := by
    by_contra hn
    apply hns ((J 1 0 * N 0 0 - J 0 0 * N 1 0) / N 1 0)
    rw [div_pow]
    field_simp
    linear_combination hsq
  rw [hN10] at hsq hEntry2 hTopLeft
  have hN00 : N 0 0 = 0 := by
    have : (J 1 0 * N 0 0) ^ 2 = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)).resolve_left hTen
  have hPair01_4 : N 0 1 = 0 := by
    have : J 1 0 * N 0 1 = 0 := by linear_combination hTopLeft
    exact (mul_eq_zero.mp this).resolve_left hTen
  have hN11 : N 1 1 = 0 := by
    have : J 1 0 * N 1 1 = 0 := by linear_combination hEntry2 + J 1 0 * hN00
    exact (mul_eq_zero.mp this).resolve_left hTen
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hN00, hPair01_4, hN10, hN11]

private lemma eq_one_of_commutes_of_pow_p {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hIndexJ : IsAnisotropicTraceless J) (hc : g * J = J * g) (hg : g ^ p = 1) : g = 1 := by
  have hLeading : (g - 1) * J = J * (g - 1) := by rw [sub_mul, mul_sub, hc, one_mul, mul_one]
  have hPowBound8 : (g - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right g), hg, one_pow, sub_self]
  have hDetAux4 : (g - 1).det = 0 := by
    have := congrArg Matrix.det hPowBound8
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp this
  exact sub_eq_zero.mp (eq_zero_of_commutes_of_det_zero hIndexJ hLeading hDetAux4)

private lemma commutes_of_anticommutes_of_pow_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : g * J = -(J * g)) (hg : g ^ p = 1) :
    g * J = J * g := by
  have hsq : Commute (g ^ 2) J := by
    show g ^ 2 * J = J * g ^ 2
    rw [pow_two, mul_assoc, ha, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]
  have hodd : 2 * ((p + 1) / 2) = p + 1 :=
    Nat.two_mul_div_two_of_even ((Fact.out : p.Prime).odd_of_ne_two hp2).add_one
  have hgg : (g ^ 2) ^ ((p + 1) / 2) = g := by rw [← pow_mul, hodd, pow_succ, hg, one_mul]
  have := (hsq.pow_left ((p + 1) / 2)).eq
  rwa [hgg] at this

theorem eq_one_of_normalizes_of_pow_p : NormalizerUnipotentTrivial := by
  intro p _ hp2 J g hIndexJ hgStep hg
  rcases hgStep with hc | ha
  · exact eq_one_of_commutes_of_pow_p hIndexJ hc hg
  · have hc := commutes_of_anticommutes_of_pow_p hp2 ha hg
    have h2 : (2 : ZMod p) • (J * g) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hc]
      rw [ha, neg_add_cancel]
    have htwo : (2 : ZMod p) ≠ 0 := by
      have := ZMod.prime_ne_zero p 2 hp2
      simpa using this
    have hLeAux4 : J * g = 0 := (smul_eq_zero.mp h2).resolve_left htwo
    have hDetNe18 : J.det ≠ 0 := by simpa using hIndexJ.2 0
    have hgDet2 : g.det = 0 := by
      have := congrArg Matrix.det hLeAux4
      rw [Matrix.det_mul, Matrix.det_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hDetNe18
    have := congrArg Matrix.det hg
    rw [Matrix.det_pow, hgDet2, zero_pow (Fact.out : p.Prime).ne_zero, Matrix.det_one] at this
    exact absurd this zero_ne_one

end ArithmeticCore.ExtendedVars.RationalPlaces
