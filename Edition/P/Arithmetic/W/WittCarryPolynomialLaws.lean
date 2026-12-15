/- Reading edition
Derives symmetry and the cocycle identity from the scaled carry formula and proves
compatibility with ring maps, homogeneity, and a polynomial degree bound.
-/

module
public import P.Arithmetic.F.FilteredChartTreeStatements

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

private theorem map_witt_add_correction2 (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) : f (signedWittAddCorrection p a b) = signedWittAddCorrection p (f a) (f b) := by
  simp only [signedWittAddCorrection, map_neg, map_sum, map_mul, map_pow, map_natCast]

private theorem witt_carry_mul_left (p : ℕ) {R : Type} [CommRing R] (c a b : R) :
    signedWittAddCorrection p (c * a) (c * b) = c ^ p * signedWittAddCorrection p a b := by
  simp only [signedWittAddCorrection, mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
  rw [← Nat.add_sub_cancel' (Finset.mem_Ioo.1 hm).2.le, pow_add, Nat.add_sub_cancel_left]
  ring

private theorem nat_degree_witt_carry_sub_const_le (p : ℕ) {R : Type} [CommRing R] (b d : R) :
    (signedWittAddCorrection p (X - C b) (C d)).natDegree ≤ p := by
  rw [signedWittAddCorrection, natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [← C_pow]
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_natCast, zero_add]
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_sub_C_le b)).trans
    (by have := (Finset.mem_Ioo.1 hm).2; omega))

private theorem universal_carry_symm_and_cocycle (hmul : wittCarryScaleIdentity) {p : ℕ} (hp : p.Prime) :
    let r : MvPolynomial (Fin 3) ℤ := .X 0
    let b : MvPolynomial (Fin 3) ℤ := .X 1
    let s : MvPolynomial (Fin 3) ℤ := .X 2
    signedWittAddCorrection p r b = signedWittAddCorrection p b r ∧
      signedWittAddCorrection p r b + signedWittAddCorrection p s (r + b) = signedWittAddCorrection p s r + signedWittAddCorrection p (s + r) b := by
  intro r b s
  have hp0 : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h := hmul p hp (MvPolynomial (Fin 3) ℤ)
  refine ⟨mul_left_cancel₀ hp0 ?_, mul_left_cancel₀ hp0 ?_⟩
  · rw [h, h]; ring
  · rw [mul_add, mul_add, h, h, h, h]; ring

theorem carry_properties_of_scale_identity : carryScaleImpliesProperties := by
  intro hmul p hp R _
  obtain ⟨hsymm, hOverlap⟩ := universal_carry_symm_and_cocycle hmul hp
  refine ⟨fun S _ f a b => map_witt_add_correction2 p f a b, fun a b => ?_, witt_carry_mul_left p,
    fun r b s => ?_, nat_degree_witt_carry_sub_const_le p⟩
  · simpa [map_witt_add_correction2] using congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, 0]) hsymm
  · have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![r, b, s]) hOverlap
    simp only [map_add, map_witt_add_correction2] at h
    simpa using h

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
