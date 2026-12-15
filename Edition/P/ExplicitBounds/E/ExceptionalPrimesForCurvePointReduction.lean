/- Reading edition
Uses norm divisibility and homogeneous evaluation bounds to control exceptional primes and
preserve the curve equations and required nonvanishing conditions under Witt vector
reduction.
-/

import P.ExplicitBounds.E.ExplicitAdjoinRootNormHouseBound
import P.ExplicitBounds.A.ArithmeticEncodingAndHeightEstimates

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial Module AuxiliaryTheory ArithmeticCore ArithmeticCore.D AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def resultantDegreeConstant (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section

variable {F : Type} [Field F] [NumberField F]

private theorem support_card_le_succ {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} {D : ℕ} (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have hIndexWeightEq : ∀ m ∈ P.support, m 0 + m 1 = D := fun m hm => by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.1 hm)
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) (fun m hm => ?_) fun m hm m' hm' h => ?_
        · simp only [Finset.coe_range, Set.mem_Iio]
          have := hIndexWeightEq m hm
          omega
        · have h1 := hIndexWeightEq m hm
          have h2 := hIndexWeightEq m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem reduce_ne_zero_of_not_dvd_norm {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (u : 𝓞 F) (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) :
    wittReduction (σ u) ≠ 0 := by
  intro h0
  obtain ⟨v, hVEq⟩ := dvd_algebraNorm u
  have h1 := congrArg (wittReduction.comp σ) hVEq
  simp only [RingHom.comp_apply, map_intCast, map_mul, h0, zero_mul] at h1
  exact hp ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p _).1 h1)

private theorem map_preserves_curve_conditions {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicFormOverRing a N G) (φ : R →+* S) :
    WeightedMonicFormOverRing a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  natDegree_eq := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  coeffHomogeneous i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.coeffHomogeneous i hi).map φ

private theorem map_partialCoeff {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (q : Fin 2) :
    curveRelations (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (curveRelations G m0
        q) := by
  fin_cases q
  · simp only [curveRelations, fiveVariableEmbedding, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [curveRelations]

private theorem log_house_eval_le {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D) (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B)
    (g : Fin 2 → 𝓞 F) (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤
      Real.log (D + 1) + B + D * L := by
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have hLNonneg : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have hTermHouseLe : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have hIndexWeightEq : m 0 + m 1 = D := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.1 hm)
    have hGHouseLe : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => le_exp_of_log_max_le (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← hIndexWeightEq, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (le_exp_of_log_max_le (hB m))
      ((house_mul_le _ _).trans ?_) (house_nonneg _) (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hGHouseLe 0) _)
      (pow_le_pow_left₀ (house_nonneg _) (hGHouseLe 1) _) (pow_nonneg (house_nonneg _) _) (by positivity)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤
      (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    rw [MvPolynomial.eval_eq']
    refine (house_sum_le_card_mul _ _ hTermHouseLe).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_card_le_succ hP)
      (by positivity)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp hLNonneg)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) :=
        Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end

theorem exists_point_reduction_exception :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ
      → 0 ≤ L → E₃ ≠ 0 →
      WeightedMonicFormOverRing a N poly4 → (∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
        L →
      m0 ≠ 0 → z 0 ≠ 0 →
      MvPolynomial.eval ![0, 1] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 →
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (normInAdjoinRoot (mapToField poly4) (derivative
        (mapToField poly4))) ≠ 0 →
      (∀ q, MvPolynomial.eval z (curveRelations poly4 m0 q) = 0) →
      ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ ArithmeticCore.integerLogHeight E ≤ ArithmeticCore.integerLogHeight E₃ +
          (resultantDegreeConstant heightConstant3) a N d * (1
          + Λ) + 2 *
        d * (a * N ^ 2 + 1) * L ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
          WeightedMonicFormOverRing a N (poly4.map (MvPolynomial.map σ)) ∧
          MvPolynomial.eval ![0, 1] (normInAdjoinRoot (reduceModP σ poly4) (derivative (reduceModP σ poly4))) ≠ 0 ∧
          MvPolynomial.eval ![wittReduction (σ (z 0)), wittReduction (σ (z 2))] (normInAdjoinRoot (reduceModP σ poly4)
              (derivative
            (reduceModP σ poly4))) ≠ 0 ∧
          wittReduction (σ (z 0)) ≠ 0 ∧ wittReduction (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (curveRelations (poly4.map (MvPolynomial.map σ)) (σ m0) q) = 0
            := by
  intro a N d F _ _ hd poly4 m0 z E₃ Λ L hΛ hL hEThree hFBound hCoeffBound hDegreeBound hZero hz2 hm0 hx0 hEvalZeroOneNeZero hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := adjoinRootNorm poly4 (derivative poly4)
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have hDerivativePairEq : normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (map_adjoin_root_norm _ _ _ poly4 _ hFBound.monic).symm
  have hRh : R.IsHomogeneous D := .of_map hinj
    (hDerivativePairEq ▸ discriminant_isHomogeneous (of_integral3 hFBound))
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative poly4).coeff i).coeff m : 𝓞 F) : F))) ≤
      Λ + N := by
    intro i m
    rw [coeff_derivative2, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have hISuccLeN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [show ((((i : 𝓞 F) + 1) * (poly4.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i : 𝓞 F) + 1 : 𝓞 F) : F) * (((poly4.coeff (i + 1)).coeff m : 𝓞 F) : F) by norm_cast]
      linarith [logHouse_mul_le3 (((i : 𝓞            F) + 1 : 𝓞 F) : F)
        (((poly4.coeff (i + 1)).coeff m : 𝓞 F) : F),
        logHouse_natCast_add_one_le                             (F := F) i, hCoeffBound (i + 1) m]
    · have h0 : poly4.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [hFBound.natDegree_eq]; omega)
      rw [h0, (by simp : (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff m = 0), mul_zero,
        logHouse_zero2]
      positivity
  have hDerivativeCoeffDegreeLe : ∀ i, ((derivative poly4).coeff i).totalDegree ≤ a * N := by
    intro i
    by_cases h0 : (derivative poly4).coeff i = 0
    · simp [h0]
    · rw [(derivative_coeff_isHomogeneous hFBound i).totalDegree h0]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤
      heightConstant3 a N d * (1 + (Λ + N)) :=
    adjoin_root_norm_coeff_log_house_le a N d F hd poly4 (derivative poly4) (Λ + N) (by positivity) hFBound
      ((natDegree_derivative_le _).trans (by rw [hFBound.natDegree_eq]; omega)) hDerivativeCoeffDegreeLe
      (fun i m => (hCoeffBound i m).trans (by linarith)) hH
  set r1 := MvPolynomial.eval ![0, 1] R
  set r2 := MvPolynomial.eval ![z 0, z 2] R
  have hEvalCast : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (algebraMap (𝓞 F) F ∘ g)
      (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) =
      algebraMap (𝓞 F) F (MvPolynomial.eval g R) := fun g => by rw [hDerivativePairEq, MvPolynomial.map_eval]
  have hRoneNeZero : r1 ≠ 0 := fun h => hEvalZeroOneNeZero <| by
    rw [show ![(0 : F), 1] = algebraMap (𝓞 F) F ∘ ![0, 1] by ext i; fin_cases i <;> simp, hEvalCast]
    exact (map_eq_zero_iff _ hinj).2 h
  have hRtwoNeZero : r2 ≠ 0 := fun h => hxz <| by
    rw [show ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] = algebraMap (𝓞 F) F ∘ ![z 0, z 2] by
      ext i; fin_cases i <;> rfl, hEvalCast]
    exact (map_eq_zero_iff _ hinj).2 h
  set E := E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
    (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) with hE
  refine ⟨E, ?_, dvd_mul_right _ _, ?_, ?_⟩
  · simp only [hE, mul_ne_zero_iff, Algebra.norm_ne_zero_iff]
    exact ⟨hEThree, hx0, hm0, hRoneNeZero, hRtwoNeZero⟩
  ·
    have hnorm : ∀ u : 𝓞 F, ArithmeticCore.integerLogHeight (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) :=
      fun u => hd ▸ integerLogHeight_norm_le u
    have hEvalZeroOneBound := log_house_eval_le hRh hB ![0, 1] (L := 0) fun i => by
      fin_cases i <;> simp [house_zero2, house_one2]
    have hEvalZBound := log_house_eval_le hRh hB ![z 0, z 2] fun i => by fin_cases i <;> assumption
    have hLogDSuccLe : Real.log ((D : ℝ) + 1) ≤ D := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)]
    have hDLe : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        calc D ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hdCastNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ heightConstant3 a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have hNCastNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsplit : ArithmeticCore.integerLogHeight E ≤ ArithmeticCore.integerLogHeight E₃ +
        (ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z 0)) + (ArithmeticCore.integerLogHeight (Algebra.norm
        ℤ m0) +
        (ArithmeticCore.integerLogHeight (Algebra.norm ℤ r1) + ArithmeticCore.integerLogHeight (Algebra.norm ℤ r2)))) := by
      linarith [integerLogHeight_mul_le E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
        (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), integerLogHeight_mul_le (Algebra.norm ℤ (z 0))
        (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)),
        integerLogHeight_mul_le (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2),
        integerLogHeight_mul_le (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)]
    have hBoundCastEq : ((resultantDegreeConstant heightConstant3 a N d : ℕ) : ℝ) =
        d * (1 + 4 * D + 2 * (heightConstant3 a N d * (N + 1))) := by
      simp only [resultantDegreeConstant, hD]
      push_cast
      ring
    rw [hBoundCastEq]
    have g1 := mul_le_mul_of_nonneg_left hZero hdCastNonneg
    have g2 := mul_le_mul_of_nonneg_left hDegreeBound hdCastNonneg
    have hFirstScaledBound := mul_le_mul_of_nonneg_left hEvalZeroOneBound hdCastNonneg
    have hSecondScaledBound := mul_le_mul_of_nonneg_left hEvalZBound hdCastNonneg
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDLe hL) hdCastNonneg
    have s2 : (d : ℝ) * (heightConstant3 a N d * (1 + (Λ + N))) ≤
        d * (heightConstant3 a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) hdCastNonneg
      nlinarith
    have t1 : 0 ≤ (d : ℝ) * D * Λ := by positivity
    have t2 : (d : ℝ) * Real.log (D + 1) ≤ d * D := mul_le_mul_of_nonneg_left hLogDSuccLe hdCastNonneg
    have hdMulLNonneg : 0 ≤ (d : ℝ) * L := by positivity
    have hdMulANsqLNonneg : 0 ≤ (d : ℝ) * (a * N ^ 2 * L) := by positivity
    have hdMulDNonneg : 0 ≤ (d : ℝ) * D := by positivity
    linarith [hnorm (z 0), hnorm m0, hnorm r1, hnorm r2]
  · intro p _ σ hSigma
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣ E → wittReduction (σ u) ≠ 0 :=
      fun u hu => reduce_ne_zero_of_not_dvd_norm σ u fun h => hSigma (h.trans hu)
    have hEvalCompSigma : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (wittReduction.comp σ ∘ g)
        (normInAdjoinRoot (reduceModP σ poly4) (derivative (reduceModP σ poly4))) =
        wittReduction.comp σ (MvPolynomial.eval g R) := by
      intro g
      rw [reduce_eq_map_comp, Polynomial.derivative_map]
      change MvPolynomial.eval _ (adjoinRootNorm _ _) = _
      rw [← map_adjoin_root_norm _ _ _ poly4 _ hFBound.monic, MvPolynomial.map_eval]
    have hNormRoneDvdE : Algebra.norm ℤ r1 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
    have hNormRtwoDvdE : Algebra.norm ℤ r2 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
    refine ⟨map_preserves_curve_conditions hFBound σ, ?_, ?_, hnd _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
      hnd _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _), fun q => ?_⟩
    · rw [show ![(0 : PrimeFieldClosure p), 1] = wittReduction.comp σ ∘ ![0, 1]
        by ext i; fin_cases i <;> simp, hEvalCompSigma]
      exact hnd r1 hNormRoneDvdE
    · rw [show ![wittReduction (σ (z 0)), wittReduction (σ (z 2))] = wittReduction.comp σ ∘ ![z 0, z
        2] by
        ext i; fin_cases i <;> rfl, hEvalCompSigma]
      exact hnd r2 hNormRtwoDvdE
    · have h := MvPolynomial.map_eval σ z (curveRelations poly4 m0 q)
      rw [hrel q, map_zero] at h
      rw [map_partialCoeff]
      exact h.symm

end ArithBounds.Curves2
