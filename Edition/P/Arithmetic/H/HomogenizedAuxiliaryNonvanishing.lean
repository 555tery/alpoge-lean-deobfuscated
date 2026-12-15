/- Reading edition
Combines weighted degree bounds for monic quotients with homogeneity of leading
expressions to establish nonvanishing of the homogenized auxiliary polynomial.
-/

import P.Arithmetic.W.WeightedHomogenizationAndWittIdentities

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial
open D (hInitialBound3 renameToZerothCoordinates LaurentPoly evalBivariate8 coeffwiseDerivative2)

namespace homogenizedAuxiliaryNonvanishing

section
variable {K : Type} [Field K]

theorem laurent_poly_C (a : ℕ) (h : K[X]) : LaurentPoly a (h.natDegree : ℤ) (C h : K[X][X]) := by
  intro i hi
  rcases i with _ | i
  · simp
  · simp at hi

theorem laurent_poly_pow2 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u) (k : ℕ) : LaurentPoly a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using laurent_poly_C a (1 : K[X])
  | succ k ih =>
    rw [pow_succ]
    have := (D.weighted_degree_arithmetic_bounds K a).1 _ _ _ _ ih hu
    push_cast
    convert this using 1
    ring

theorem lead_isWeightedHomogeneous (a N p n : ℕ) (v : Fin 3) :
    (lead (K := K) p n v).IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (p * (homogenizationWeights a N v + 1)) := by
  unfold lead
  have hX : ∀ (u : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X u : hInitialBound3 K) ^ k).IsWeightedHomogeneous
      (level2 (homogenizationWeights a N) p) (k * level2 (homogenizationWeights a N) p u) := fun u k => (MvPolynomial.isWeightedHomogeneous_X K _ u).pow k
  have wt : ∀ {φ : hInitialBound3 K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) m →
      φ.IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) m' := fun h hφ => h ▸ hφ
  rw [← map_natCast (MvPolynomial.C : K →+* hInitialBound3 K) n, ← pow_one (MvPolynomial.X (v, 1) : hInitialBound3 K),
    ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : hInitialBound3 K)]
  exact (wt (by simp [level2, homogenizationWeights]; ring) ((hX (2, 0) p).mul (hX (v, 1) 1))).sub
    (wt (by simp [level2, homogenizationWeights]; ring) (((MvPolynomial.isWeightedHomogeneous_C _ _).mul (hX (v, 0) p)).mul (hX (2, 1) 1)))

theorem wt_quotient_of_monic {a N : ℕ} {n : ℤ} {G u h : K[X][X]} (hG : G.Monic) (hd : G.natDegree = N) (hw : LaurentPoly a (a * N) G)
    (hu : LaurentPoly a n u) (hh : u = G * h) : LaurentPoly a (n - a * N) h := by
  have := ((D.weighted_degree_arithmetic_bounds K a).2.2.2.2.2.1 N n G u hG hd hw hu).2
  rwa [hh, Polynomial.mul_divByMonic_cancel_left _ hG] at this

end

end homogenizedAuxiliaryNonvanishing

open homogenizedAuxiliaryNonvanishing in
set_option maxHeartbeats 1000000 in
theorem homogenized_auxiliary_nonvanishing : homogenizedAuxiliaryNonvanishing := by
  intro p _ K _ _ a N G b Δ C0 hA hC hp q qs exists_subgroup_transfer_data ρ R R' hS3 hq hqs hqt hρ h1 h2 h3
  obtain ⟨hR, hR'⟩ := hS3
  have hA7 := hA.a1
  have hmonic := hA.monic
  have hdeg := hA.deg
  have hwG := hA.ternaryWittCoeff
  have hwc := hA.laurentBound
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by have := hA.N2; omega⟩
  set δ := Δ.natDegree with hδ
  set k := k1_2 p (n + 2) with hk
  set o := pPlusCeilDivTwice p (n + 2) with ho
  have hDerivAux2 : D.wittDen p a (n + 2) = p * (a * (n + 2) + 2) := rfl
  have hDiffAux : wittDen p a (n + 2) = p * (a * (n + 2) * (n + 1) + a + 2) := by simp [wittDen]
  have hom' : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by
    have h5 := Nat.div_add_mod (p + 2 * (n + 2) - 1) (2 * (n + 2))
    have h6 := Nat.mod_lt (p + 2 * (n + 2) - 1) (show 2 * (n + 2) > 0 by omega)
    have h7 : o = p + (p + 2 * (n + 2) - 1) / (2 * (n + 2)) := rfl
    have hAuxBound : p + 2 * (n + 2) - 1 = p + 2 * n + 3 := by omega
    rw [h7]
    rw [hAuxBound] at h5 h6 ⊢
    generalize (p + 2 * n + 3) / (2 * (n + 2)) = q0 at h5 ⊢
    generalize (p + 2 * n + 3) % (2 * (n + 2)) = hLowerPos at h5 h6
    nlinarith
  have hap : a * (n + 2) ≤ p := by nlinarith
  set orderBound2 := wittDen p a (n + 2) with hEqAux
  set E := 2 * (n + 2) * (a * (n + 2)) with hE
  set M := 2 * (n + 2) * (p * δ) + 2 * (n + 2) * orderBound2 with hM
  have hScaledOrderBound : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * orderBound2 := by rw [hDiffAux]; ring_nf; omega
  have hOrderBound8 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * orderBound2 := by rw [hDiffAux]; ring_nf; omega
  have hh := Nat.mul_le_mul_right (a * (n + 2) * (n + 2)) hp1
  have hEAddScaledLeM : E + p * (2 * (n + 2) * a + 1) ≤ M := by rw [hM, hE, hDiffAux]; ring_nf at hh ⊢; omega
  have hEAddLeM : E + p * (2 * (n + 2) + 1) ≤ M := by rw [hM, hE, hDiffAux]; ring_nf at hh ⊢; omega
  have hPAddMulLeM : p + p * E ≤ M := by rw [hM, hE, hDiffAux]; ring_nf; omega
  have bound_of_family : 2 * (n + 2) * a ≤ E := by rw [hE]; nlinarith
  have fg_field_extension_trans : 2 * (n + 2) ≤ E := by rw [hE]; nlinarith
  have hpz : (1 : ℤ) ≤ p := by exact_mod_cast hp1
  have hValMem : (1 : ℤ) ≤ a := by exact_mod_cast hA7
  have hnz : (0 : ℤ) ≤ n := by positivity
  have hDeltaZ : (0 : ℤ) ≤ δ := by positivity
  have hkz : (0 : ℤ) ≤ k := by positivity
  have hOrderAux7 : (p : ℤ) * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by exact_mod_cast hom'
  have hAMulLePInt : (a : ℤ) * (n + 2) ≤ p := by exact_mod_cast hap
  have hDerivOrderCast : ((D.wittDen p a (n + 2) : ℕ) : ℤ) = p * (a * (n + 2) + 2) := by rw [hDerivAux2]; push_cast; ring
  have hOrderBoundCast : ((orderBound2 : ℕ) : ℤ) = p * (a * (n + 2) * (n + 1) + a + 2) := by rw [hDiffAux]; push_cast; ring
  have hpa : (0 : ℤ) ≤ p * a * n := by positivity
  have hpDelta : (0 : ℤ) ≤ p * δ := by positivity
  have m1 : (0 : ℤ) ≤ p * a * (n + 2) * n := by positivity
  have rho_inv_mul_rho : (0 : ℤ) ≤ p * a := by positivity
  have hMul2 : (0 : ℤ) ≤ p * a * (n + 2) * (n + 1) := by positivity
  have hOrderNonneg6 : (0 : ℤ) ≤ o := by positivity
  obtain ⟨hmul, hAdd2, hmono, hdt, hDerivative, -, -, -⟩ := D.weighted_degree_arithmetic_bounds K a
  have hPowAux3 : LaurentPoly a ((p * δ : ℕ) : ℤ) (C (Δ ^ p)) := by
    have := laurent_poly_C a (Δ ^ p)
    rwa [natDegree_pow] at this
  have hg : LaurentPoly a (a * (n + 2 : ℕ) - a) (derivative G) := hDerivative _ _ hwG
  have hgt : LaurentPoly a (a * (n + 2 : ℕ) - 1) (coeffwiseDerivative2 G) := hdt _ _ hwG
  obtain ⟨k1', hkBound5⟩ := h1
  obtain ⟨hSizeLower2, hkBound6⟩ := h2
  obtain ⟨remainderTerm2, hKCube⟩ := h3
  have hWidthBound : LaurentPoly a (((p * δ : ℕ) : ℤ) + orderBound2 - a * (n + 2 : ℕ)) k1' := by
    refine wt_quotient_of_monic hmonic hdeg hwG (hAdd2 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ hPowAux3 hq))
      (hAdd2 _ _ _ (hmono _ _ _ ?_ hR) (hmono _ _ _ ?_ (hmul _ _ _ _ hwc hρ))).1).2 hkBound5
    · rw [hDerivOrderCast, hOrderBoundCast]; push_cast; linarith
    · rw [hOrderBoundCast]; push_cast; linarith
    · rw [hOrderBoundCast]; push_cast; linarith
  have two_mul_dist_le_of_geodesics : LaurentPoly a (((p * δ : ℕ) : ℤ) + orderBound2 - (a + 1) * p - a * (n + 2 : ℕ)) hSizeLower2 := by
    refine wt_quotient_of_monic hmonic hdeg hwG (hAdd2 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ hPowAux3 hqs))
      (hmono _ _ _ ?_ (hmul _ _ _ _ (laurent_poly_pow2 hg p) hρ))).2 hkBound6
    · rw [hDerivOrderCast, hOrderBoundCast]; push_cast; linarith
    · rw [hOrderBoundCast]; push_cast; linarith
  have hMul7 : LaurentPoly a (((p * δ : ℕ) : ℤ) + orderBound2 - 2 * p - a * (n + 2 : ℕ)) remainderTerm2 := by
    refine wt_quotient_of_monic hmonic hdeg hwG (hAdd2 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ hPowAux3 hqt))
      (hAdd2 _ _ _ (hmono _ _ _ ?_ hR') (hmono _ _ _ ?_ (hmul _ _ _ _ (laurent_poly_pow2 hgt p) hρ))).1).2 hKCube
    · rw [hDerivOrderCast, hOrderBoundCast]; push_cast; linarith
    · rw [hOrderBoundCast]; push_cast; linarith
    · rw [hOrderBoundCast]; push_cast; linarith
  have hDerivOrderLe : D.wittDen p a (n + 2) ≤ orderBound2 := by rw [hDerivAux2, hDiffAux]; ring_nf; omega
  have hMulDerivOrderLe : (2 : ℤ) * (n + 2) * (D.wittDen p a (n + 2) : ℕ) ≤ 2 * (n + 2) * (orderBound2 : ℕ) := by
    have := Nat.mul_le_mul_left (2 * (n + 2)) hDerivOrderLe
    exact_mod_cast this
  have hnp : (0 : ℤ) ≤ n * p := by positivity
  set ι := algebraMap (hInitialBound3 K) (WittPairFunctionField K) with hι
  set W := ι (MvPolynomial.X (2, 0)) with hCast2
  have hW : W ≠ 0 := fraction_ring_var_ne_zero (2, 0)
  set τ := ι (MvPolynomial.X (0, 0)) / W ^ (2 * (n + 2)) with hτ
  set σ := ι (MvPolynomial.X (1, 0)) / W ^ (2 * (n + 2) * a) with hσ
  obtain ⟨χ, hChiDef⟩ : ∃ χ : K[X][X] →+* WittPairFunctionField K, χ = (Polynomial.evalRingHom τ).comp
      ((Polynomial.evalRingHom (Polynomial.C σ)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (ι.comp MvPolynomial.C)))) := ⟨_, rfl⟩
  have hχ : ∀ {e : ℕ} {m : ℤ} {u : K[X][X]}, LaurentPoly a m u → 2 * ((n + 2 : ℕ) : ℤ) * m ≤ e →
      ι (hom a (n + 2) e u) = W ^ e * χ u := fun hu he => by
    rw [hChiDef]
    exact map_hom_eq_scaled_eval ι hu he hW
  have r1 : χ (C Δ) ^ p * χ q - (χ R + χ (dehomogenizeAtOne C0) * χ ρ) = χ G * χ k1' := by
    have := congrArg χ hkBound5
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have r2 : χ (C Δ) ^ p * χ qs - χ (derivative G) ^ p * χ ρ = χ G * χ hSizeLower2 := by
    have := congrArg χ hkBound6
    simp only [map_sub, map_mul, map_pow] at this
    exact this
  have hImageEq2 : χ (C Δ) ^ p * χ exists_subgroup_transfer_data - (χ R' + χ (coeffwiseDerivative2 G) ^ p * χ ρ) = χ G * χ remainderTerm2 := by
    have := congrArg χ hKCube
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have hWNeZero : ι (renameToZerothCoordinates K (weightedHomogenize a (n + 2) G)) = W ^ E * χ G := by
    rw [rename_weighted_homogenize_eq_hom]
    exact hχ hwG (le_of_eq (by push_cast [hE]; ring))
  set L1 := lead (K := K) p (2 * (n + 2) * a) 1 with hLeadOneDef
  set hNonneg2 := lead (K := K) p (2 * (n + 2)) 0 with hSetEq7
  set S1 := ι L1 / W ^ (p * (2 * (n + 2) * a + 1)) with hS1
  set T1 := ι hNonneg2 / W ^ (p * (2 * (n + 2) + 1)) with hT1
  set halfSupportIntegral := ι (wittFirstCoordinatePolynomial p a (n + 2) G C0) / W ^ (p * E) with hV1
  set v1 := ι (MvPolynomial.X (2, 1)) / W ^ p with hv1
  have hIotaL1 : ι L1 = W ^ (p * (2 * (n + 2) * a + 1)) * S1 := by rw [hS1]; field_simp
  have hIotaLead : ι hNonneg2 = W ^ (p * (2 * (n + 2) + 1)) * T1 := by rw [hT1]; field_simp
  have hImageEq15 : ι (wittFirstCoordinatePolynomial p a (n + 2) G C0) = W ^ (p * E) * halfSupportIntegral := by rw [hV1]; field_simp
  have ev_one_of_mem_open : ι (MvPolynomial.X (2, 1)) = W ^ p * v1 := by rw [hv1]; field_simp
  have hENondeg : MvPolynomial.X (2, 0) ^ p * wittFirstCoordinatePolynomial p a (n + 2) G C0 - (E : hInitialBound3 K) * MvPolynomial.X (2, 1) *
      renameToZerothCoordinates K (weightedHomogenize a (n + 2) G) ^ p = MvPolynomial.X (2, 0) ^ p * renameToZerothCoordinates K C0 +
        renameToZerothCoordinates K (MvPolynomial.pderiv 1 (weightedHomogenize a (n + 2) G)) ^ p * L1 +
        renameToZerothCoordinates K (MvPolynomial.pderiv 0 (weightedHomogenize a (n + 2) G)) ^ p * hNonneg2 :=
    weighted_derivative_sum_eq_lead_terms C0 (weighted_homogenize_is_homogeneous (by exact_mod_cast hwG))
  have hCNonneg : renameToZerothCoordinates K C0 = hom a (n + 2) (p * E) (dehomogenizeAtOne C0) :=
    rename_eq_hom_dehomogenize hC.hom hwc (le_of_eq (by push_cast [hE]; ring))
  rw [hCNonneg, rename_pderiv_one_eq_hom_derivative, rename_pderiv_zero_eq_hom_coeff_deriv] at hENondeg
  have hIotaCongr := congrArg ι hENondeg
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at hIotaCongr
  have hExpLeA : 2 * (n + 2) * a ≤ 2 * (n + 2) * (a * (n + 2)) := bound_of_family
  have hExpLeOne : 2 * (n + 2) ≤ 2 * (n + 2) * (a * (n + 2)) := fg_field_extension_trans
  rw [hWNeZero, hχ (e := p * E) hwc (le_of_eq (by push_cast [hE]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a) hg (le_of_eq (by push_cast [Nat.cast_sub hExpLeA]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2)) hgt (le_of_eq (by push_cast [Nat.cast_sub hExpLeOne]; ring)),
    hIotaL1, hIotaLead, hImageEq15, ev_one_of_mem_open] at hIotaCongr
  have hPowCombineA : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a)) ^ p * W ^ (p * (2 * (n + 2) * a + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) * a + r := ⟨_, (Nat.add_sub_cancel' hExpLeA).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have hPowCombineOne : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2))) ^ p * W ^ (p * (2 * (n + 2) + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) + r := ⟨_, (Nat.add_sub_cancel' hExpLeOne).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have hDiffEq5 : halfSupportIntegral - (E : WittPairFunctionField K) * v1 * χ G ^ p =
      χ (dehomogenizeAtOne C0) + χ (derivative G) ^ p * S1 + χ (coeffwiseDerivative2 G) ^ p * T1 := by
    apply mul_left_cancel₀ (pow_ne_zero (p + p * E) hW)
    linear_combination hIotaCongr + χ (derivative G) ^ p * S1 * hPowCombineA + χ (coeffwiseDerivative2 G) ^ p * T1 * hPowCombineOne
  have hELeM : E ≤ M := by omega
  have hExpLeMSubE : p * (2 * (n + 2) * a + 1) ≤ M - E := by omega
  have hExpOneLeMSubE : p * (2 * (n + 2) + 1) ≤ M - E := by omega
  have hExpOneLeM : p * (2 * (n + 2) + 1) ≤ M := by omega
  have hPELeM : p * E ≤ M := by omega
  have hExpLeDegA : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * wittDen p a (n + 2) := hScaledOrderBound
  have hExpLeDegOne : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * wittDen p a (n + 2) := hOrderBound8
  have hCastLe4 : (2 : ℤ) * (n + 2) * (D.wittDen p a (n + 2) : ℕ) ≤ 2 * (n + 2) * ((wittDen p a (n + 2) : ℕ) : ℤ) := hMulDerivOrderLe
  have hnk : (0 : ℤ) ≤ n * k := by positivity
  have hCastNonneg8 : (0 : ℤ) ≤ (orderBound2 : ℕ) := by positivity
  have hMulNonneg5 : (0 : ℤ) ≤ n * (orderBound2 : ℕ) := by positivity
  have hb1 : (0 : ℤ) ≤ 2 * (n + 2) * (p * a * (n + 2) * n + p * a + p - a * (n + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have countable_algebraicClosure_rat : 2 * ((n + 2 : ℕ) : ℤ) * (D.wittDen p a (n + 2) : ℕ) ≤ ((2 * (n + 2) * wittDen p a (n + 2) : ℕ) : ℤ) := by
    push_cast; linarith
  have hDegGapA : 2 * ((n + 2 : ℕ) : ℤ) * (((D.wittDen p a (n + 2) : ℕ) : ℤ) - (a + 1) * p) ≤
      ((2 * (n + 2) * wittDen p a (n + 2) - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hExpLeDegA]; linarith
  have hDegGapTwo : 2 * ((n + 2 : ℕ) : ℤ) * (((D.wittDen p a (n + 2) : ℕ) : ℤ) - 2 * p) ≤
      ((2 * (n + 2) * wittDen p a (n + 2) - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hExpLeDegOne]; linarith
  have hSqTermNonneg : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) ≤ (M : ℕ) := by
    rw [hM]; push_cast; linarith
  have hSlackBound : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) ≤ ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hExpOneLeM]; rw [hM]; push_cast; linarith
  have c1 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + orderBound2 - a * (n + 2 : ℕ)) ≤ ((M - E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hELeM]; rw [hM, hE]; push_cast; linarith
  have c2 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + orderBound2 - (a + 1) * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hELeM, Nat.cast_sub hExpLeMSubE]; rw [hM, hE]; push_cast; linarith
  have finiteness_branch_of_auxiliary_results : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + orderBound2 - 2 * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hELeM, Nat.cast_sub hExpOneLeMSubE]; rw [hM, hE]; push_cast; linarith
  have hSlackBoundA : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤ ((M - p * E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hPELeM]; rw [hM, hE, hDiffAux]; push_cast; linarith
  have hSlackBoundB : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤
      ((M - p - p * E : ℕ) : ℤ) := by
    rw [Nat.sub_sub]; push_cast [Nat.cast_sub hPAddMulLeM]; rw [hM, hE, hDiffAux]; push_cast; linarith
  set hExponentPos := renameToZerothCoordinates K (weightedHomogenize a (n + 2) G) with hInterpDef2
  set heightTerm := wittFirstCoordinatePolynomial p a (n + 2) G C0 with hWeightSumDef
  have hAtomTight : ι (hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * homogenizedWittRelation p a (n + 2) q qs exists_subgroup_transfer_data) =
      W ^ M * (χ (C Δ) ^ p * (χ q + χ qs * S1 + χ exists_subgroup_transfer_data * T1)) := by
    simp only [homogenizedWittRelation, map_mul, map_add, map_pow]
    rw [hχ (e := 2 * (n + 2) * δ) (laurent_poly_C a Δ) (le_of_eq (by push_cast; ring)),
      hχ (e := 2 * (n + 2) * wittDen p a (n + 2)) hq countable_algebraicClosure_rat,
      hχ (e := 2 * (n + 2) * wittDen p a (n + 2) - p * (2 * (n + 2) * a + 1)) hqs hDegGapA,
      hχ (e := 2 * (n + 2) * wittDen p a (n + 2) - p * (2 * (n + 2) + 1)) hqt hDegGapTwo, hIotaL1, hIotaLead]
    have hSmulFixed : (W ^ (2 * (n + 2) * δ)) ^ p * W ^ (2 * (n + 2) * wittDen p a (n + 2)) = W ^ M := by
      rw [hM, hEqAux, ← pow_mul, ← pow_add]; ring_nf
    have hqFixed := pow_sub_mul_pow W hExpLeDegA
    have exists_finite_type_of_affine := pow_sub_mul_pow W hExpLeDegOne
    linear_combination χ (C Δ) ^ p * (χ q + χ qs * S1 + χ exists_subgroup_transfer_data * T1) * hSmulFixed +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ qs * S1 * hqFixed +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ exists_subgroup_transfer_data * T1 * exists_finite_type_of_affine
  have transfer_monomial_sum_mul_eq : ι (hom a (n + 2) M R) = W ^ M * χ R := hχ hR hSqTermNonneg
  have hIotaHomLead : ι (hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * hNonneg2) = W ^ M * (χ R' * T1) := by
    rw [map_mul, hχ hR' hSlackBound, hIotaLead]
    linear_combination χ R' * T1 * pow_sub_mul_pow W hExpOneLeM
  have t1 : ι (hExponentPos * hom a (n + 2) (M - E) k1') = W ^ M * (χ G * χ k1') := by
    rw [map_mul, hWNeZero, hχ hWidthBound c1]
    linear_combination χ G * χ k1' * pow_sub_mul_pow W hELeM
  have t2 : ι (hExponentPos * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) hSizeLower2 * L1) =
      W ^ M * (χ G * χ hSizeLower2 * S1) := by
    rw [map_mul, map_mul, hWNeZero, hχ two_mul_dist_le_of_geodesics c2, hIotaL1]
    linear_combination χ G * χ hSizeLower2 * S1 * (W ^ E * pow_sub_mul_pow W hExpLeMSubE + pow_sub_mul_pow W hELeM)
  have hEstimate13 : ι (hExponentPos * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) remainderTerm2 * hNonneg2) =
      W ^ M * (χ G * χ remainderTerm2 * T1) := by
    rw [map_mul, map_mul, hWNeZero, hχ hMul7 finiteness_branch_of_auxiliary_results, hIotaLead]
    linear_combination χ G * χ remainderTerm2 * T1 * (W ^ E * pow_sub_mul_pow W hExpOneLeMSubE + pow_sub_mul_pow W hELeM)
  have hIotaTermHom : ι (heightTerm * hom a (n + 2) (M - p * E) ρ) = W ^ M * (halfSupportIntegral * χ ρ) := by
    rw [map_mul, hImageEq15, hχ hρ hSlackBoundA]
    linear_combination halfSupportIntegral * χ ρ * pow_sub_mul_pow W hPELeM
  have hIotaPowTerm : ι (hExponentPos ^ p * ((E : hInitialBound3 K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ)) =
      W ^ M * (χ G ^ p * (E : WittPairFunctionField K) * v1 * χ ρ) := by
    rw [map_mul, map_pow, hWNeZero, map_mul, map_mul, map_natCast, ev_one_of_mem_open, hχ hρ hSlackBoundB]
    have f : W ^ (M - p - p * E) * W ^ (p + p * E) = W ^ M := by rw [Nat.sub_sub]; exact pow_sub_mul_pow W hPAddMulLeM
    linear_combination χ G ^ p * (E : WittPairFunctionField K) * v1 * χ ρ * f
  have key : hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * homogenizedWittRelation p a (n + 2) q qs exists_subgroup_transfer_data =
      hom a (n + 2) M R + hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * hNonneg2 +
        hExponentPos * hom a (n + 2) (M - E) k1' + hExponentPos * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) hSizeLower2 * L1 +
        hExponentPos * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) remainderTerm2 * hNonneg2 + heightTerm * hom a (n + 2) (M - p * E) ρ -
        hExponentPos ^ p * ((E : hInitialBound3 K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ) := by
    apply fraction_ring_map_injective
    rw [hAtomTight]
    simp only [map_add, map_sub]
    rw [transfer_monomial_sum_mul_eq, hIotaHomLead, t1, t2, hEstimate13, hIotaTermHom, hIotaPowTerm]
    linear_combination W ^ M * (r1 + S1 * r2 + T1 * hImageEq2 - χ ρ * hDiffEq5)
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : hInitialBound3 K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (level2 (homogenizationWeights a (n + 2)) p) m →
        φ.IsWeightedHomogeneous (level2 (homogenizationWeights a (n + 2)) p) m' := fun h hφ => h ▸ hφ
    have e1 := hom_is_weighted_homogeneous (K := K) p hq countable_algebraicClosure_rat
    have e2 := (hom_is_weighted_homogeneous (K := K) p hqs hDegGapA).mul
      (lead_isWeightedHomogeneous (K := K) a (n + 2) p (2 * (n + 2) * a) 1)
    have e3 := (hom_is_weighted_homogeneous (K := K) p hqt hDegGapTwo).mul
      (lead_isWeightedHomogeneous (K := K) a (n + 2) p (2 * (n + 2)) 0)
    unfold homogenizedWittRelation
    exact (e1.add (wt (by simp [homogenizationWeights]; omega) e2)).add (wt (by simp [homogenizationWeights]; omega) e3)
  ·
    have minScale : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) +
        ((2 * (n + 2) * wittDen p a (n + 2) + 2 * (n + 2) * k1_2 p (n + 2) : ℕ) : ℤ) ≤ (M : ℕ) := by
      rw [hM, hEqAux, hk]; push_cast; linarith
    have hDegDeriv : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) +
        ((2 * (n + 2) * wittDen p a (n + 2) + 2 * (n + 2) * k1_2 p (n + 2) : ℕ) : ℤ) ≤
          ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hExpOneLeM]; rw [hM, hEqAux, hk]; push_cast; linarith
    obtain ⟨A, hA'⟩ := homogenizing_var_pow_dvd_hom (K := K) hR minScale
    obtain ⟨B, hB⟩ := homogenizing_var_pow_dvd_hom (K := K) hR' hDegDeriv
    have m0 : (MvPolynomial.X (2, 0) : hInitialBound3 K) ^ (2 * (n + 2) * wittDen p a (n + 2) + 2 * (n + 2) * k1_2 p (n + 2)) ∈
        Ideal.span {MvPolynomial.X (2, 0) ^ (2 * (n + 2) * wittDen p a (n + 2) + 2 * (n + 2) * k1_2 p (n + 2)), hExponentPos, heightTerm} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hFirstGenMem : hExponentPos ∈ Ideal.span {(MvPolynomial.X (2, 0) : hInitialBound3 K) ^ (2 * (n + 2) * wittDen p a (n + 2) +
        2 * (n + 2) * k1_2 p (n + 2)), hExponentPos, heightTerm} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hSecondGenMem : heightTerm ∈ Ideal.span {(MvPolynomial.X (2, 0) : hInitialBound3 K) ^ (2 * (n + 2) * wittDen p a (n + 2) +
        2 * (n + 2) * k1_2 p (n + 2)), hExponentPos, heightTerm} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rw [key, hA', hB]
    exact sub_mem (add_mem (add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ hFirstGenMem))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hFirstGenMem))) (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hFirstGenMem)))
      (Ideal.mul_mem_right _ _ hSecondGenMem)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hFirstGenMem p (by omega)))
  ·
    intro ξ h0 hFirst hw hNonzero hQ
    apply hNonzero
    have hk' := congrArg (MvPolynomial.eval ξ) key
    rw [hSetEq7] at hk'
    simp only [map_add, map_sub, map_mul, map_pow, hQ, h0, hFirst, mul_zero, zero_mul, add_zero, sub_zero,
      zero_pow (show p ≠ 0 by omega)] at hk'
    rw [eval_hom_eq_scaled_eval hR hSqTermNonneg ξ hw, eval_hom_eq_scaled_eval hR' hSlackBound ξ hw] at hk'
    have f := pow_sub_mul_pow (ξ (2, 0)) hExpOneLeM
    have h6 : ξ (2, 0) ^ (p * (2 * (n + 2) + 1)) * evalBivariate8 R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) + evalBivariate8 R' (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * MvPolynomial.eval ξ (lead p (2 * (n + 2)) 0) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero (M - p * (2 * (n + 2) + 1)) hw)
      linear_combination evalBivariate8 R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2))) (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * f - hk'
    field_simp
    linear_combination h6

end ArithmeticCore.EffectiveDiophantineBounds
