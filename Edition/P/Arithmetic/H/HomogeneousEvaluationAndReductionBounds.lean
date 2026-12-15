/- Reading edition
Bounds the logarithmic house of binary form evaluations and combines homogeneity and
coefficient estimates with a norm criterion for nonvanishing after reduction.
-/

import P.Arithmetic.H.HeightBoundReductionFramework
import P.Arithmetic.W.WeightedHomogeneityOfAdjoinRootNorm
import P.Arithmetic.R.RelationDegreeAndHouseBounds

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial AuxiliaryTheory
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def eliminationHeightConstant (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section Lemmas

variable {F : Type} [Field F] [NumberField F]

private theorem support_card_le_of_bivariate_homogeneous {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {D : ℕ}
    (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have hIndexWeightEq : ∀ m ∈ P.support, m 0 + m 1 = D := by
    intro m hm
    have h := hP (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa [Fin.sum_univ_two] using h
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) ?_ ?_
        · intro m hm
          have := hIndexWeightEq m hm
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro m hm m' hm' h
          have h1 := hIndexWeightEq m hm
          have h2 := hIndexWeightEq m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem witt_const_coeff_ne_zero_of_not_dvd_norm {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : wittConstCoeff (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, hvNorm⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : PrimeFieldClosure p) = 0 := by
    have := congrArg (wittConstCoeff.comp σ) hvNorm
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (PrimeFieldClosure p) p] at h1
  exact Int.natCast_dvd.2 h1

private theorem map_eval_eq_eval_map {R S σ : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : σ → R)
    (P : MvPolynomial σ R) : φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem map_eval_binary_form {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial (Fin 2) R)
    (x z : R) : φ (MvPolynomial.eval ![x, z] P) = MvPolynomial.eval ![φ x, φ z] (MvPolynomial.map φ P) := by
  have h : (φ ∘ ![x, z]) = ![φ x, φ z] := by
    funext i
    fin_cases i <;> rfl
  rw [map_eval_eq_eval_map, h]

private theorem coeff_derivative_eq_const_mul {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  rw [map_add (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R), map_natCast, map_one]

private theorem map_ne_zero_aux {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : HomogeneousMonicForm a N G) (φ : R →+* S) :
    HomogeneousMonicForm a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

private theorem rho_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X])
    (m0 : R) (q : Fin 2) : rho2 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (rho2 G m0 q) := by
  fin_cases q
  · simp only [rho2, embedCurvePolynomial, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [rho2]

private theorem is_homogeneous_coeff_derivative {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]}
    (hG : WeightedMonicForm a N G)
    (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative_eq_const_mul]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem coeff_derivative_eq_zero_of_weight_lt {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]}
    (hG : WeightedMonicForm a N G)
    (i : ℕ) (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have h := Nat.lt_of_mul_lt_mul_left hi
  rw [coeff_derivative_eq_const_mul, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

private theorem derivative_norm_is_homogeneous (hr : NormMapCommutesStatement) {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : HomogeneousMonicForm a N G) : (resultantNorm G (derivative G)).IsHomogeneous (N * (a * (N - 1))) := by
  have hF : WeightedMonicForm a N (chartTransform G) := by
    have h := map_ne_zero_aux hG (algebraMap (𝓞 F) F)
    exact ⟨h.monic, h.deg, h.hom⟩
  have hres := adjoin_root_norm_is_homogeneous hF (is_homogeneous_coeff_derivative hF) (coeff_derivative_eq_zero_of_weight_lt hF)
  have hResultantMap : normInAdjoinRoot (chartTransform G) (derivative (chartTransform G)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) (resultantNorm G (derivative G)) := by
    rw [hr _ _ _ G _ hG.monic, Polynomial.derivative_map]
    rfl
  rw [hResultantMap] at hres
  intro m hm
  apply hres
  rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]

private theorem log_house_eval_homogeneous_le {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ} (hP : P.IsHomogeneous D)
    (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B) (g : Fin 2 → 𝓞 F)
    (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤ Real.log (D + 1) + B + D * L := by
  have hHouseLe : ∀ {y : 𝓞 F} {c : ℝ}, Real.log (max 1 (house (y : F))) ≤ c → house (y : F) ≤ Real.exp c := fun h =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)
  have hTermHouseLe : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have hIndexWeightEq : m 0 + m 1 = D := by
      have h := hP (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
      simpa [Fin.sum_univ_two] using h
    have hLPos3 : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => hHouseLe (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← hIndexWeightEq, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (hHouseLe (hB m)) ((house_mul_le _ _).trans ?_) (house_nonneg _)
      (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hLPos3 0) _) (pow_le_pow_left₀ (house_nonneg _) (hLPos3 1) _)
      (pow_nonneg (house_nonneg _) _) (pow_nonneg (Real.exp_pos _).le _)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have hc : ((MvPolynomial.eval g P : 𝓞 F) : F) =
        ∑ m ∈ P.support, (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) := by
      rw [MvPolynomial.eval_eq']
      push_cast
      rfl
    rw [hc]
    unfold house
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hTermHouseLe).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_card_le_of_bivariate_homogeneous hP) (by positivity)
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have hLPos3 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have h1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    exact one_le_mul_of_one_le_of_one_le h1
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp hLPos3)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) := Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end Lemmas

theorem reduction_bound_of_coefficient_bounds {cr : ℕ → ℕ → ℕ → ℕ} (hr : NormMapCommutesStatement) (hs :
    NormCoeffBoundStatement cr) : AuxiliaryNonvanishingModPStatement (eliminationHeightConstant cr) := by
  intro a N d F _ _ hd hN m0 z E₃ Λ L hΛ hL hEThree hFBound hCoeffBound hDegreeBound hZero hz2 hm0 hx0 hEvalZeroOneNeZero hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := resultantNorm hN (derivative hN) with hR
  have hRh : R.IsHomogeneous D := derivative_norm_is_homogeneous hr hFBound
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative hN).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
    intro i m
    rw [coeff_derivative_eq_const_mul, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have hc : ((((i : 𝓞 F) + 1) * (hN.coeff (i + 1)).coeff m : 𝓞 F) : F) =
          (((i + 1 : ℕ) : ℤ) : F) * (((hN.coeff (i + 1)).coeff m : 𝓞 F) : F) := by
        push_cast
        rfl
      have hk : house ((((i + 1 : ℕ) : ℤ) : F)) = (i : ℝ) + 1 := by
        rw [house_intCast]
        push_cast
        exact abs_of_nonneg (by positivity)
      have h1 := house_mul_le ((((i + 1 : ℕ) : ℤ) : F)) (((hN.coeff (i + 1)).coeff m : 𝓞 F) : F)
      rw [hk] at h1
      have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have hmax : max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((hN.coeff (i + 1)).coeff m : 𝓞 F) : F))) ≤
          ((i : ℝ) + 1) * max 1 (house (((hN.coeff (i + 1)).coeff m : 𝓞 F) : F)) :=
        max_le (one_le_mul_of_one_le_of_one_le hi1 (le_max_left _ _))
          (h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
      have hLogLe : Real.log ((i : ℝ) + 1) ≤ N := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
        have hiLe : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith
      rw [hc]
      calc Real.log (max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((hN.coeff (i + 1)).coeff m : 𝓞 F) : F))))
          ≤ Real.log (((i : ℝ) + 1) * max 1 (house (((hN.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_le_log (by positivity) hmax
        _ = Real.log ((i : ℝ) + 1) + Real.log (max 1 (house (((hN.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_mul (by positivity) (by positivity)
        _ ≤ Λ + N := by linarith [hCoeffBound (i + 1) m]
    · have hz : (hN.coeff (i + 1)).coeff m = 0 := by
        rw [coeff_eq_zero_of_natDegree_lt (by rw [hFBound.deg]; omega)]
        simp
      rw [hz, mul_zero]
      have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0 := by
        have := HeightElimination.log_house_int_cast_le_two (F := F) (c := 0) (by norm_num)
        have h2 : house ((0 : 𝓞 F) : F) = 0 := by
          have := house_intCast (K := F) 0
          simpa using this
        rw [h2, max_eq_left zero_le_one, Real.log_one]
      linarith
  have hDerivDeg : (derivative hN).natDegree ≤ N :=
    (natDegree_derivative_le _).trans (by rw [hFBound.deg]; omega)
  have hDerivativeCoeffDegreeLe : ∀ i, ((derivative hN).coeff i).totalDegree ≤ a * N := by
    intro i
    rw [coeff_derivative_eq_const_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    by_cases hi : i + 1 ≤ N
    · by_cases h0 : hN.coeff (i + 1) = 0
      · simp [h0]
      · rw [(hFBound.hom (i + 1) hi).totalDegree h0]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hFBound.deg]; omega)]
      simp
  have hHeightBound := hs a N d F hd hN (derivative hN) (Λ + N) (by positivity) hFBound hDerivDeg hDerivativeCoeffDegreeLe
    (fun i m => (hCoeffBound i m).trans (by linarith)) hH
  have hResultantEq : normInAdjoinRoot (chartTransform hN) (derivative (chartTransform hN)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (hr _ _ _ hN _ hFBound.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with hRadiusBound8
  have hr1Ne : r1 ≠ 0 := by
    intro h
    apply hEvalZeroOneNeZero
    rw [hResultantEq]
    have := map_eval_binary_form (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h, map_zero, map_one] at this
    exact this.symm
  have hr2Ne : r2 ≠ 0 := by
    intro h
    apply hxz
    rw [hResultantEq]
    have := map_eval_binary_form (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← hRadiusBound8, h, map_zero] at this
    exact this.symm
  have hNormNe : ∀ u : 𝓞 F, u ≠ 0 → Algebra.norm ℤ u ≠ 0 := fun u hu => Algebra.norm_ne_zero_iff.2 hu
  refine ⟨E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), ?_,
    dvd_mul_right _ _, ?_, ?_⟩
  · exact mul_ne_zero hEThree (mul_ne_zero (hNormNe _ hx0) (mul_ne_zero (hNormNe _ hm0)
      (mul_ne_zero (hNormNe _ hr1Ne) (hNormNe _ hr2Ne))))
  ·
    have hnorm : ∀ u : 𝓞 F, integerLogHeight (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) := by
      intro u
      have := HeightElimination.integer_log_height_norm_le u
      rw [hd] at this
      exact this
    have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + (Λ + N)) := hHeightBound
    have hHouseUnit : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 2 := by
      intro i
      fin_cases i
      · have := HeightElimination.log_house_int_cast_le_two (F := F) (c := 0) (by norm_num)
        simp only [Int.cast_zero] at this
        exact this
      · have := HeightElimination.log_house_int_cast_le_two (F := F) (c := 1) (by norm_num)
        simp only [Int.cast_one] at this
        exact this
    have hHouseBound5 : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ L := by
      intro i
      fin_cases i
      · exact hZero
      · exact hz2
    have e1 := hnorm (z 0)
    have e2 := hnorm m0
    have hNormR1 := hnorm r1
    have hNormR2 := hnorm r2
    have hHouseBinary := log_house_eval_homogeneous_le hRh hB ![0, 1] hHouseUnit
    have hHouseBinaryZ := log_house_eval_homogeneous_le hRh hB ![z 0, z 2] hHouseBound5
    have hLogDLe : Real.log ((D : ℝ) + 1) ≤ D := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)
      linarith
    have hDLe : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have g1 : (d : ℝ) * Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ d * L := mul_le_mul_of_nonneg_left hZero hdNonneg
    have g2 : (d : ℝ) * Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ d * Λ := mul_le_mul_of_nonneg_left hDegreeBound hdNonneg
    have hR1Bound : (d : ℝ) * Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤
        d * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) := by
      refine mul_le_mul_of_nonneg_left (hHouseBinary.trans ?_) hdNonneg
      linarith
    have hR2Bound : (d : ℝ) * Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤
        d * (D + cr a N d * (1 + (Λ + N)) + D * L) := by
      refine mul_le_mul_of_nonneg_left (hHouseBinaryZ.trans ?_) hdNonneg
      linarith
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDLe hL) hdNonneg
    have s2 : (d : ℝ) * (cr a N d * (1 + (Λ + N))) ≤ d * (cr a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) hdNonneg
      nlinarith
    have hsplit : integerLogHeight (E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))) ≤
        integerLogHeight E₃ + (integerLogHeight (Algebra.norm ℤ (z 0)) + (integerLogHeight (Algebra.norm ℤ m0) +
            (integerLogHeight (Algebra.norm ℤ r1) +
          integerLogHeight (Algebra.norm ℤ r2)))) := by
      have hLogHeightMul := HeightElimination.logHeight_mul_le2 E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
          (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))
      have hLogHeightZ := HeightElimination.logHeight_mul_le2 (Algebra.norm ℤ (z 0)) (Algebra.norm ℤ m0 *
          (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))
      have hLogHeightM := HeightElimination.logHeight_mul_le2 (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)
      have hLogHeightR := HeightElimination.logHeight_mul_le2 (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)
      linarith
    have hCastEq : ((eliminationHeightConstant cr a N d : ℕ) : ℝ) = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := by
      have h : eliminationHeightConstant cr a N d = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := rfl
      rw [h]
      push_cast
      ring
    rw [hCastEq]
    have t1 : 0 ≤ (d : ℝ) * D * Λ := mul_nonneg (mul_nonneg hdNonneg hD0) hΛ
    have t2 : 0 ≤ (d : ℝ) * L := mul_nonneg hdNonneg hL
    have hsum := add_le_add (e1.trans g1) (add_le_add (e2.trans g2) (add_le_add (hNormR1.trans hR1Bound) (hNormR2.trans hR2Bound)))
    have hfin : (d : ℝ) * L + ((d : ℝ) * Λ + ((d : ℝ) * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) +
        (d : ℝ) * (D + cr a N d * (1 + (Λ + N)) + D * L))) ≤
        d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L := by
      nlinarith [t1, t2, s1, s2, hdNonneg]
    linarith [hsplit, hsum, hfin]
  · intro p _ σ hSigma
    haveI : Nontrivial (WittVector p (PrimeFieldClosure p)) := (wittConstCoeff :
        WittVector p (PrimeFieldClosure p) →+* PrimeFieldClosure p).domain_nontrivial
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣
        E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) →
        wittConstCoeff (σ u) ≠ 0 :=
      fun u hu => witt_const_coeff_ne_zero_of_not_dvd_norm σ u fun h => hSigma (h.trans hu)
    have hResultantMapSigma : normInAdjoinRoot (reduceForm σ hN) (derivative (reduceForm σ hN)) =
        MvPolynomial.map (wittConstCoeff.comp σ) R := by
      have he : reduceForm σ hN = hN.map (MvPolynomial.map (wittConstCoeff.comp σ)) := by
        rw [reduceForm, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (hr _ _ _ hN _ hFBound.monic).symm
    refine ⟨map_ne_zero_aux hFBound σ, ?_, ?_, hnd _ ?_, hnd _ ?_, fun q => ?_⟩
    · rw [hResultantMapSigma]
      have := map_eval_binary_form (wittConstCoeff.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact hnd r1 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_right _ _) _) _) _)
    · rw [hResultantMapSigma]
      intro h
      exact hnd r2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_left _ _) _) _) _) ((map_eval_binary_form (wittConstCoeff.comp σ) R (z 0) (z 2)).trans h)
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
    · rw [rho_map]
      have := map_eval_eq_eval_map σ z (rho2 hN m0 q)
      rw [hrel q, map_zero] at this
      exact this.symm

end ArithmeticCore.D
