/- Reading edition
Shows that polynomial relations at a generic cubic point hold at every characteristic-zero
point satisfying the same cubic equation, using independence below degree three.
-/

module

public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace GenericCubicCoverExists

theorem mvPolynomial_fin_three_hom_ext {S : Type*} [Semiring S] {g h : MvPolynomial (Fin 3) ℚ →+* S}
    (h₀ : g (.X 0) = h (.X 0)) (h₁ : g (.X 1) = h (.X 1)) (h₂ : g (.X 2) = h (.X 2)) : g = h :=
  MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
    (g.comp MvPolynomial.C) (h.comp MvPolynomial.C)) q) (fun i => by fin_cases i <;> assumption)

theorem eval2_eq_sum_range_three {K : Type} [Field K] (φ : E →+* K) (s : K) (r : E[X])
    (hr : r.degree < 3) :
    r.eval₂ φ s = ∑ i ∈ Finset.range 3, φ (r.coeff i) * s ^ i := by
  by_cases h0 : r = 0
  · simp [h0]
  exact eval₂_eq_sum_range' φ ((natDegree_lt_iff_degree_lt h0).2 hr) s

theorem cubic_cover_relation_specializes {K : Type} [Field K] [CharZero K] (f : BivariateRatPolynomial) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0) (F : Type) [Field F] [CharZero F]
    (p : Fin 3 → F) (hp : p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a)
    (R : MvPolynomial (Fin 3) ℚ) (hR : MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s] R = 0) :
    MvPolynomial.aeval p R = 0 := by
  have hEvalFormula3 : ∀ c : ℚ, aevalAeval (p 0) (p 1) (f - C (C c)) = aevalAeval (p 0) (p 1) f - c := by
    intro c
    simp
  set interpolated : BivariateRatPolynomial := f - C (C a) with hAux7
  set frobeniusPower : BivariateRatPolynomial := f - C (C b) with hCoeffBound2
  have hDenEvalNeZero2 : aevalAeval (p 0) (p 1) frobeniusPower ≠ 0 := by
    intro h
    rw [hCoeffBound2, hEvalFormula3] at h
    rw [h, mul_zero, eq_comm, sub_eq_zero] at hp
    rw [sub_eq_zero] at h
    exact hab (Rat.cast_injective (hp.symm.trans h))
  have hDen4 : frobeniusPower ≠ 0 := by
    rintro h
    exact hDenEvalNeZero2 (by rw [h, map_zero])
  let B := Localization.Away frobeniusPower
  let evalAt : BivariateRatPolynomial →+* F := (aevalAeval (p 0) (p 1) : BivariateRatPolynomial →ₐ[ℚ] F).toRingHom
  have hDenUnit2 : IsUnit (algebraMap BivariateRatPolynomial E frobeniusPower) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).2 hDen4)
  let localizationLift2 : B →+* E := IsLocalization.Away.lift frobeniusPower hDenUnit2
  let jScaled : B →+* F := IsLocalization.Away.lift (g := evalAt) frobeniusPower (isUnit_iff_ne_zero.2 hDenEvalNeZero2)
  have hjBound : ∀ m, localizationLift2 (algebraMap BivariateRatPolynomial B m) = algebraMap BivariateRatPolynomial E m := IsLocalization.Away.lift_eq frobeniusPower hDenUnit2
  have hFieldMem : ∀ m, jScaled (algebraMap BivariateRatPolynomial B m) = aevalAeval (p 0) (p 1) m :=
    IsLocalization.Away.lift_eq (g := evalAt) frobeniusPower _
  have hInj26 : Function.Injective (algebraMap BivariateRatPolynomial B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hDen4)
  have hLiftInjective : Function.Injective localizationLift2 := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers frobeniusPower)]
    intro m n
    rw [hjBound, hjBound, hInj26.eq_iff, (IsFractionRing.injective BivariateRatPolynomial E).eq_iff]
  have : Nontrivial B := localizationLift2.domain_nontrivial
  let evalHom10 : MvPolynomial (Fin 3) ℚ →+* B[X] := MvPolynomial.eval₂Hom
    (C.comp ((algebraMap BivariateRatPolynomial B).comp (algebraMap ℚ BivariateRatPolynomial)))
    ![C (algebraMap BivariateRatPolynomial B (C X)), C (algebraMap BivariateRatPolynomial B X), X]
  have hK : (eval₂RingHom (φ.comp localizationLift2) s).comp evalHom10 =
      (MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s]).toRingHom :=
    mvPolynomial_fin_three_hom_ext (by simp [evalHom10, hjBound, ι]) (by simp [evalHom10, hjBound, ι]) (by simp [evalHom10])
  have hF : (eval₂RingHom jScaled (p 2)).comp evalHom10 = (MvPolynomial.aeval p).toRingHom :=
    mvPolynomial_fin_three_hom_ext (by simp [evalHom10, hFieldMem]) (by simp [evalHom10, hFieldMem]) (by simp [evalHom10])
  let hRename2 : B[X] := X ^ 3 - C (algebraMap BivariateRatPolynomial B interpolated * IsLocalization.Away.invSelf frobeniusPower)
  have hMon : hRename2.Monic := monic_X_pow_sub_C _ (by norm_num)
  have hdeg : hRename2.degree = 3 := by
    exact_mod_cast degree_X_pow_sub_C (by norm_num : 0 < 3)
      (algebraMap BivariateRatPolynomial B interpolated * IsLocalization.Away.invSelf frobeniusPower)
  have hMapInv4 : localizationLift2 (IsLocalization.Away.invSelf frobeniusPower) * algebraMap BivariateRatPolynomial E frobeniusPower = 1 := by
    rw [← hjBound, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hInvSpec4 : jScaled (IsLocalization.Away.invSelf frobeniusPower) * aevalAeval (p 0) (p 1) frobeniusPower = 1 := by
    rw [← hFieldMem, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hEvalSubA : aevalAeval (p 0) (p 1) interpolated = aevalAeval (p 0) (p 1) f - a := hEvalFormula3 a
  have hEvalSubB : aevalAeval (p 0) (p 1) frobeniusPower = aevalAeval (p 0) (p 1) f - b := hEvalFormula3 b
  have hs' : s ^ 3 * φ (algebraMap BivariateRatPolynomial E frobeniusPower) = φ (algebraMap BivariateRatPolynomial E interpolated) := hs
  have hKAux6 : hRename2.eval₂ (φ.comp localizationLift2) s = 0 := by
    have h1 : φ (localizationLift2 (IsLocalization.Away.invSelf frobeniusPower)) * φ (algebraMap BivariateRatPolynomial E frobeniusPower) = 1 := by
      rw [← map_mul, hMapInv4, map_one]
    simp only [hRename2]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, map_mul, hjBound, map_mul, ← hs']
    linear_combination (-(s ^ 3)) * h1
  have importedConstantH : hRename2.eval₂ jScaled (p 2) = 0 := by
    simp only [hRename2]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_mul, hFieldMem, hEvalSubA]
    rw [hEvalSubB] at hInvSpec4
    rw [← hp]
    linear_combination (-(p 2 ^ 3)) * hInvSpec4
  have hDivEq2 := modByMonic_add_div (evalHom10 R) hRename2
  have hRK : (evalHom10 R).eval₂ (φ.comp localizationLift2) s = 0 := by
    have := RingHom.congr_fun hK R
    simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    rw [this, hR]
  have hrBound : (evalHom10 R %ₘ hRename2).eval₂ (φ.comp localizationLift2) s = 0 := by
    rw [← hDivEq2, eval₂_add, eval₂_mul, hKAux6, zero_mul, add_zero] at hRK
    exact hRK
  have hr0 : evalHom10 R %ₘ hRename2 = 0 := by
    have hlt : ((evalHom10 R %ₘ hRename2).map localizationLift2).degree < 3 :=
      (degree_map_le).trans_lt (hdeg ▸ degree_modByMonic_lt _ hMon)
    have := hind _ hlt (by rw [eval₂_map]; exact hrBound)
    exact (Polynomial.map_eq_zero_iff hLiftInjective).1 this
  have := RingHom.congr_fun hF R
  simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at this
  rw [← this, ← hDivEq2, hr0, zero_add, eval₂_mul, importedConstantH, zero_mul]

end GenericCubicCoverExists

end ArithmeticCore.Deduction2.RationalValues2
