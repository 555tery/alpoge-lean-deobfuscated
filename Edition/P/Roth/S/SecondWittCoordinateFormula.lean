/- Reading edition
Uses a first-order Taylor congruence and the first two ghost components to express the
second Witt coordinate through partial derivatives and the Frobenius difference quotient.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

local instance (priority := 2000) intAlgebra (R : Type*) [CommRing R] : Algebra ℤ R :=
  (Int.castRingHom R).toAlgebra

theorem map_aeval_int11 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (s : Fin 2 → A)
    (g : MvPolynomial (Fin 2) ℤ) : φ (aeval s g) = aeval (fun i => φ (s i)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]

theorem sq_dvd_aeval_taylor_remainder {A : Type*} [CommRing A] (a u : Fin 2 → A) (q : A)
    (g : MvPolynomial (Fin 2) ℤ) :
    q ^ 2 ∣ aeval (a + q • u) g - aeval a g -
      q * (u 0 * aeval a (pderiv 0 g) + u 1 * aeval a (pderiv 1 g)) := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    convert dvd_add hf hg using 1
    simp only [map_add]
    ring
  · rename_i f i hf
    obtain ⟨r, hr⟩ := hf
    have he : u 0 * aeval a (pderiv 0 (X i : MvPolynomial (Fin 2) ℤ)) +
        u 1 * aeval a (pderiv 1 (X i : MvPolynomial (Fin 2) ℤ)) = u i := by
      fin_cases i <;> simp [pderiv_X, Pi.single_apply]
    refine ⟨r * (a i + q * u i) + (u 0 * aeval a (pderiv 0 f) + u 1 * aeval a (pderiv 1 f)) * u i, ?_⟩
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, Pi.add_apply, Pi.smul_apply]
    linear_combination (a i + q * u i) * hr - q * aeval a f * he

theorem aeval_expand_eq_aeval_pow {S : Type*} [CommRing S] (p : ℕ) (s : Fin 2 → S) (g : MvPolynomial (Fin 2) ℤ) :
    aeval s (expand p g) = aeval (fun i => s i ^ p) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [expand_C, aeval_C, aeval_C]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, expand_X, map_pow, aeval_X, aeval_X]

theorem aeval_pow_p_eq_aeval_frobenius {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime] [CharP S p] (s : Fin 2 → S)
    (g : MvPolynomial (Fin 2) ℤ) : aeval s g ^ p = aeval (fun i => s i ^ p) g := by
  haveI : ExpChar S p := ExpChar.prime hp.out
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [aeval_C, aeval_C]
    change (Int.castRingHom S c) ^ p = Int.castRingHom S c
    rw [eq_intCast, ← frobenius_def, map_intCast]
  · rename_i f g hf hg
    rw [map_add, map_add, add_pow_char, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

theorem prime_dvd_expand_sub_pow_coeff (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ)
    (m : Fin 2 →₀ ℕ) : (p : ℤ) ∣ (expand p Φ - Φ ^ p).coeff m := by
  have h : map (Int.castRingHom (ZMod p)) (expand p Φ - Φ ^ p) = 0 := by
    rw [map_sub, map_pow, map_expand, MvPolynomial.expand_zmod, sub_self]
  have hm : (Int.castRingHom (ZMod p)) ((expand p Φ - Φ ^ p).coeff m) = 0 := by
    rw [← MvPolynomial.coeff_map, h]
    rfl
  exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 hm

theorem C_mul_frobenius_difference_quotient (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    C (p : ℤ) * frobeniusDifferenceQuotient p Φ = expand p Φ - Φ ^ p := by
  conv_rhs => rw [as_sum (expand p Φ - Φ ^ p)]
  rw [frobeniusDifferenceQuotient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_mul_monomial, Int.mul_ediv_cancel' (prime_dvd_expand_sub_pow_coeff p Φ m)]

theorem lo_map_int_eq_aeval (p : ℕ) [Fact p.Prime] (g : MvPolynomial (Fin 2) ℤ) :
    lo p (map (Int.castRingHom (ResidueFieldClosure p)) g) = aeval (fun i => (X (depthTwoCoordIdx i 0) :
        CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp [lo]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, map_X, aeval_X]
    simp [lo]

theorem ghost_component_zero_eq_coeff (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 0 w = w.coeff 0 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial]

theorem ghost_component_one_eq (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : A) * w.coeff 1 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ] <;> ring

theorem witt_variables_first_two_coeffs (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (i : Fin 2) :
    (wittVariables p binaryDepthTwo K i).coeff 0 = X (depthTwoCoordIdx i 0) ∧
        (wittVariables p binaryDepthTwo K i).coeff 1 = X (depthTwoCoordIdx i 1) := by
  constructor <;> simp [wittVariables, depthTwoCoordIdx, binaryDepthTwo]

theorem map_ev_wittVariables (p : ℕ) [Fact p.Prime] {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (i : Fin 2) :
    WittVector.map (map φ : CoordPolynomial K binaryDepthTwo →+* CoordPolynomial L binaryDepthTwo)
        (wittVariables p binaryDepthTwo K i) = wittVariables p binaryDepthTwo L i := by
  ext j : 1
  rw [WittVector.map_coeff]
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs
  · exact map_X φ _
  · exact map_zero (map φ)

theorem witt_lift_coeff_one_eq (p : ℕ) [hp : Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    (wittLiftOfForm p Φ).coeff 1 = lo p (pderiv 0 (reducePolynomial p Φ)) ^ p * X (depthTwoCoordIdx 0 1) +
      lo p (pderiv 1 (reducePolynomial p Φ)) ^ p * X (depthTwoCoordIdx 1 1) + lo p (reducedFrobeniusQuotient p Φ) := by
  have huni : (fun i => WittVector.map (map (Int.castRingHom (ResidueFieldClosure p)) :
      CoordPolynomial ℤ binaryDepthTwo →+* CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo)
      (wittVariables p binaryDepthTwo ℤ i)) = wittVariables p binaryDepthTwo (ResidueFieldClosure p) := by
    funext i
    exact map_ev_wittVariables p _ i
  rw [show wittLiftOfForm p Φ = aeval (wittVariables p binaryDepthTwo (ResidueFieldClosure p)) Φ from rfl,
      ← huni, ← map_aeval_int11 (WittVector.map (map (Int.castRingHom (ResidueFieldClosure p)) :
      CoordPolynomial ℤ binaryDepthTwo →+* CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo))
    (wittVariables p binaryDepthTwo ℤ) Φ, WittVector.map_coeff]
  have hg0 : (aeval (wittVariables p binaryDepthTwo ℤ) Φ).coeff 0 = aeval (fun i => (X (depthTwoCoordIdx i 0) :
      CoordPolynomial ℤ binaryDepthTwo)) Φ := by
    rw [← ghost_component_zero_eq_coeff p, map_aeval_int11]
    simp only [ghost_component_zero_eq_coeff, (witt_variables_first_two_coeffs p _).1]
  have hg1 : (aeval (wittVariables p binaryDepthTwo ℤ) Φ).coeff 0 ^ p + (p : CoordPolynomial ℤ binaryDepthTwo) *
      (aeval (wittVariables p binaryDepthTwo ℤ) Φ).coeff 1 =
      aeval ((fun i => (X (depthTwoCoordIdx i 0) : CoordPolynomial ℤ binaryDepthTwo) ^ p) + (p :
          CoordPolynomial ℤ binaryDepthTwo) • fun i => X (depthTwoCoordIdx i 1)) Φ := by
    rw [← ghost_component_one_eq p, map_aeval_int11]
    refine congrArg (fun F => aeval F Φ) ?_
    funext i
    simp only [ghost_component_one_eq, (witt_variables_first_two_coeffs p _).1, (witt_variables_first_two_coeffs p _).2, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hg0] at hg1
  obtain ⟨r, hr⟩ := sq_dvd_aeval_taylor_remainder (fun i => (X (depthTwoCoordIdx i 0) :
      CoordPolynomial ℤ binaryDepthTwo) ^ p) (fun i => X (depthTwoCoordIdx i 1))
    (p : CoordPolynomial ℤ binaryDepthTwo) Φ
  have hExp := aeval_expand_eq_aeval_pow p (fun i => (X (depthTwoCoordIdx i 0) : CoordPolynomial ℤ binaryDepthTwo)) Φ
  have hc := congrArg (aeval (fun i => (X (depthTwoCoordIdx i 0) : CoordPolynomial ℤ binaryDepthTwo)))
      (C_mul_frobenius_difference_quotient p Φ)
  rw [map_mul, aeval_C, map_sub, map_pow] at hc
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hc
  have hq : (p : CoordPolynomial ℤ binaryDepthTwo) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have key : (aeval (wittVariables p binaryDepthTwo ℤ) Φ).coeff 1 = aeval (fun i => (X (depthTwoCoordIdx i 0) :
      CoordPolynomial ℤ binaryDepthTwo)) (frobeniusDifferenceQuotient p Φ) +
      (X (depthTwoCoordIdx 0 1) * aeval (fun i => (X (depthTwoCoordIdx i 0) : CoordPolynomial ℤ binaryDepthTwo) ^ p) (pderiv 0 Φ) +
        X (depthTwoCoordIdx 1 1) * aeval (fun i => (X (depthTwoCoordIdx i 0) : CoordPolynomial ℤ binaryDepthTwo) ^ p)
            (pderiv 1 Φ)) + (p : CoordPolynomial ℤ binaryDepthTwo) * r := by
    refine mul_left_cancel₀ hq ?_
    linear_combination hg1 + hr - hExp - hc
  rw [key]
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, map_aeval_int11,
    map_X, map_pow]
  rw [reducedFrobeniusQuotient, lo_map_int_eq_aeval, reducePolynomial, pderiv_map, pderiv_map, lo_map_int_eq_aeval,
      lo_map_int_eq_aeval, aeval_pow_p_eq_aeval_frobenius p,
    aeval_pow_p_eq_aeval_frobenius p]
  ring

theorem second_witt_coordinate_formula (hInitial16 : FirstWittCoordinateFormula) : SecondWittCoordinateFormula := by
  intro p _ Φ
  exact witt_lift_coeff_one_eq p Φ

end ArithmeticCore.Roth2.MonicPolynomialData
