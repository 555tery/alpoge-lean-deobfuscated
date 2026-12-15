/- Reading edition
Constructs, for odd p, a pairwise non-proportional family of nonzero isotropic vectors in
𝔽ₚ³ parametrized by t, using a sum-of-two-squares representation of −1.
-/

module
public import P.Arithmetic.C.CartanAndIsotropicStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open Matrix

namespace IsotropicVectorFamily

variable {p : ℕ} [Fact p.Prime]

def isotropicFamily (a b t : ZMod p) : Fin 3 → ZMod p :=
  ![(1 + t ^ 2) * a - 2 * (a + b * t), (1 + t ^ 2) * b - 2 * t * (a + b * t), 1 + t ^ 2]

theorem two_ne_zero_zmod2 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)

theorem isotropicFamily_dot_self {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    isotropicFamily a b t ⬝ᵥ isotropicFamily a b t = 0 := by
  simp only [isotropicFamily, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons]
  linear_combination (1 + t ^ 2) ^ 2 * hab

theorem not_both_vanish {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) {t : ZMod p}
    (hm : a + b * t = 0) (hs : 1 + t ^ 2 = 0) : False := by
  have h : (-1 : ZMod p) = 0 := by linear_combination -hab + (a - b * t) * hm + b ^ 2 * hs
  exact neg_ne_zero.mpr one_ne_zero h

theorem isotropicFamily_ne_zero (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    isotropicFamily a b t ≠ 0 := by
  intro h
  have h0 : (1 + t ^ 2) * a - 2 * (a + b * t) = 0 := by simpa [isotropicFamily] using congrFun h 0
  have h2 : 1 + t ^ 2 = 0 := by simpa [isotropicFamily] using congrFun h 2
  have hTwoM : 2 * (a + b * t) = 0 := by linear_combination -h0 + a * h2
  exact not_both_vanish hab ((mul_eq_zero.mp hTwoM).resolve_left (two_ne_zero_zmod2 hp)) h2

theorem isotropicFamily_not_proportional (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    {t t' : ZMod p} (hTMul : t ≠ t') (c : ZMod p) : isotropicFamily a b t' ≠ c • isotropicFamily a b t := by
  intro h
  have h0 : (1 + t' ^ 2) * a - 2 * (a + b * t') = c * ((1 + t ^ 2) * a - 2 * (a + b * t)) := by
    simpa [isotropicFamily] using congrFun h 0
  have h1 : (1 + t' ^ 2) * b - 2 * t' * (a + b * t') =
      c * ((1 + t ^ 2) * b - 2 * t * (a + b * t)) := by
    simpa [isotropicFamily] using congrFun h 1
  have h2 : 1 + t' ^ 2 = c * (1 + t ^ 2) := by simpa [isotropicFamily] using congrFun h 2
  have htwo := two_ne_zero_zmod2 hp
  have hm : a + b * t' = c * (a + b * t) := by
    have hTwoM : 2 * (a + b * t' - c * (a + b * t)) = 0 := by linear_combination -h0 + a * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hTwoM).resolve_left htwo)
  have hExpFactor : c * (a + b * t) = 0 := by
    have hTwoPow3 : 2 * (c * (a + b * t)) * (t' - t) = 0 := by
      linear_combination -h1 + b * h2 - 2 * t' * hm
    have hTwoMulZero : 2 * (c * (a + b * t)) = 0 :=
      (mul_eq_zero.mp hTwoPow3).resolve_right (sub_ne_zero.mpr hTMul.symm)
    exact (mul_eq_zero.mp hTwoMulZero).resolve_left htwo
  rcases mul_eq_zero.mp hExpFactor with hc | hm0
  · exact isotropicFamily_ne_zero hp hab t' (by rw [h, hc, zero_smul])
  · have hm' : a + b * t' = 0 := by rw [hm, hExpFactor]
    have hb : b * (t' - t) = 0 := by linear_combination hm' - hm0
    have hNonneg6 : b = 0 := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hTMul.symm)
    have ha0 : a = 0 := by linear_combination hm0 - t * hNonneg6
    have h : (-1 : ZMod p) = 0 := by linear_combination -hab + a * ha0 + b * hNonneg6
    exact neg_ne_zero.mpr one_ne_zero h

end IsotropicVectorFamily

theorem exists_isotropic_family : IsotropicVectorFamily := by
  intro p _ hp
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  exact ⟨IsotropicVectorFamily.isotropicFamily a b,
    fun t => ⟨IsotropicVectorFamily.isotropicFamily_ne_zero hp hab t, IsotropicVectorFamily.isotropicFamily_dot_self hab t⟩,
    fun t t' c hTMul => IsotropicVectorFamily.isotropicFamily_not_proportional hp hab hTMul c⟩

end ArithmeticCore.ExtendedVars.RationalPlaces
