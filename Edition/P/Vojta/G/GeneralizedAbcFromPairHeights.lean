/- Reading edition
Applies the pair height conjecture to normalized coordinates on the zero-sum hyperplane to
obtain the generalized abc inequality outside a homogeneous exceptional locus.
-/

module
public import P.Vojta.U.UnitEquationLogForms
public import P.Vojta.T.TruncatedCountOverRationals
public import P.Vojta.H.HomogeneousPointExtension

@[expose] public section

namespace ArithmeticCore.V.PairHeightApplications

open MvPolynomial StatementData NumberField Height

variable {k : ℕ}

theorem aeval_smul_of_is_homogeneous5 {n e : ℕ} {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous e) (r : ℚ)
    (y : Fin n → ℚ) : aeval (r • y) G = r ^ e * aeval y G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp hd) (hG.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem aeval_int_cast_eq_cast_eval {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ) :
    aeval (fun i => (a i : ℚ)) G = ((eval a G : ℤ) : ℚ) := by
  rw [aeval_def, show algebraMap ℤ ℚ = (Int.castRingHom ℚ).comp (RingHom.id ℤ) from RingHom.ext_int _ _]
  exact (eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) a G).symm

theorem hyperplane_relation_specializes (p : MvPolynomial (Fin (k + 2)) ℚ) (hp : aeval (hyperplaneCoords k) p = 0)
    (c : Fin k → ℚ) : aeval (fun i => aeval c (hyperplanePolys k i)) p = 0 := by
  have h2 : algebraMap (MvPolynomial (Fin k) ℚ) (RationalFunctionField k) (aeval (hyperplanePolys k) p) = 0 := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    exact hp
  have hp' : aeval (hyperplanePolys k) p = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RationalFunctionField k))).1 h2
  rw [← comp_aeval_apply, hp', map_zero]

theorem normalized_tuple_on_unit_pair (a : Fin (k + 2) → ℤ) (ha0 : a 0 ≠ 0) (hsum : ∑ i, a i = 0) :
    ArithmeticCore.V.importedCharts.PreservesHomogeneousRelations (unitEquationPair k) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) := by
  intro e p _ hp
  have ha0Rat : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : ∀ i, aeval (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0) (hyperplanePolys k i) =
      (a i : ℚ) / a 0 := by
    intro i
    induction i using Fin.cases with
    | zero => rw [hyperplane_polys_zero, map_one, div_self ha0Rat]
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, hyperplane_polys_last]
        simp only [map_neg, map_add, map_one, map_sum, aeval_X]
        have hs : ((a 0 : ℤ) : ℚ) + ∑ j : Fin k, (a j.castSucc.succ : ℚ) + a (Fin.last (k + 1)) = 0 := by
          have h := hsum
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last] at h
          have h' := congrArg (fun z : ℤ => (z : ℚ)) h
          push_cast at h'
          linarith
        rw [← Finset.sum_div]
        field_simp
        linear_combination -hs
      | cast j => rw [hyperplane_polys_succ, aeval_X]
  have h := hyperplane_relation_specializes p hp (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0)
  rw [funext hy] at h
  exact h

theorem scaled_coord_mul_prod (i : Fin (k + 2)) :
    scaledCoord3 i * ∏ j, hyperplaneCoords k j = hyperplaneCoords k i :=
  div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => hyperplane_coords_ne_zero k j)

theorem map_scaled_coord_mul_prod {A : Subalgebra ℚ (unitEquationPair k).K}
    (hx : ∀ b, (unitEquationPair k).x b ∈ A) (hf : ∀ i, scaledCoord3 i ∈ A) (φ : A →ₐ[ℚ] ℚ) (i : Fin (k + 2)) :
    φ ⟨scaledCoord3 i, hf i⟩ * ∏ j : Fin (k + 2), φ ⟨(unitEquationPair k).x j, hx j⟩ =
      φ ⟨(unitEquationPair k).x i, hx i⟩ := by
  rw [← map_prod, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_finset_prod]
  exact scaled_coord_mul_prod i

theorem homogeneous_ne_zero_of_normalize {e : ℕ} {G : MvPolynomial (Fin (k + 2)) ℤ} (hG : G.IsHomogeneous e) (a : Fin (k + 2) → ℤ)
    (ha0 : a 0 ≠ 0) (hEvalNe41 : eval a G ≠ 0) : aeval (fun i => (a i : ℚ) / a 0) G ≠ 0 := by
  have ha0Rat : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : (fun i => (a i : ℚ) / a 0) = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [hy, aeval_smul_of_is_homogeneous5 hG, aeval_int_cast_eq_cast_eval]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha0Rat)) (Int.cast_ne_zero.2 hEvalNe41)

theorem aeval_sum_X_hyperplane_eq_zero :
    aeval (hyperplaneCoords k) (∑ i, X i : MvPolynomial (Fin (k + 2)) ℤ) = 0 := by
  simp only [map_sum, aeval_X]
  exact sum_hyperplane_coords k

theorem one_le_natural_radical6 (m : ℕ) : 1 ≤ abcRadical m :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem generalized_abc_of_charts_and_heights (hInput55 : ArithmeticCore.V.importedCharts.ExtensionOfHomogeneousPoints)
    (hV : PairHeightConjecture) : GeneralizedAbcConjecture := by
  intro n hn ε hε
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hOneAddEpsPos : 0 < 1 + ε := by linarith
  have hε' : 0 < ε / (1 + ε) := div_pos hε hOneAddEpsPos
  obtain ⟨U, C, hU⟩ := hV (unitEquationPair k) 1 0 (k + 2) (fun i => scaledCoord3 i)
    (fun i => scaled_coord_is_log_form i) 1 (ε / (1 + ε)) hε'
  obtain ⟨e, G, hGPrime2, hGAtX, hGeneratorSpec2⟩ := hInput55 (unitEquationPair k) U.A U.mapped_mem_singleton_field U.fg
  refine ⟨G, e, Real.exp ((1 + ε) * C), hGPrime2, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    apply hGAtX
    have h0 : aeval (hyperplaneCoords k) G = 0 := by
      rw [hH, map_mul, aeval_sum_X_hyperplane_eq_zero, zero_mul]
    exact h0
  intro a hsum hgcd ha hEvalNe41 i
  have ha0 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha 0)
  set y : Fin (k + 2) → ℚ := fun i => (a i : ℚ) / a 0 with hy
  have hy' : y = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) := funext fun i => by simp [hy, div_eq_inv_mul]
  have hy0 : y 0 = 1 := div_self ha0
  have hyNeZero : ∀ i, y i ≠ 0 := fun i => div_ne_zero (Int.cast_ne_zero.2 (ha i)) ha0
  have hyEq3 := homogeneous_ne_zero_of_normalize hGPrime2 a (ha 0) hEvalNe41
  obtain ⟨φ, hφ⟩ := hGeneratorSpec2 ℚ y hy0 (normalized_tuple_on_unit_pair a (ha 0) hsum) hyEq3
  have h := hU ℚ (Module.finrank_self ℚ) φ
  have hxφ : (fun i => φ ⟨(unitEquationPair k).x i, U.mapped_mem_singleton_field i⟩) = y := funext fun i => hφ i
  have hfφ : (fun i => φ ⟨scaledCoord3 i, U.adjoinMem i⟩) = (∏ j, y j)⁻¹ • y := by
    funext i
    have hm := map_scaled_coord_mul_prod U.mapped_mem_singleton_field U.adjoinMem φ i
    have hProdImage : ∏ j : Fin (k + 2), φ ⟨(unitEquationPair k).x j, U.mapped_mem_singleton_field j⟩ = ∏ j, y j :=
      Finset.prod_congr rfl fun j _ => hφ j
    have hm' : φ ⟨scaledCoord3 i, U.adjoinMem i⟩ * ∏ j, y j = y i := by
      rw [← hProdImage, ← hφ i]
      exact hm
    have hProductSqBound : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hyNeZero j
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, eq_div_iff hProductSqBound]
    exact hm'
  rw [hxφ] at h
  change logHeight (fun i => φ ⟨scaledCoord3 i, U.adjoinMem i⟩) / ((1 : ℕ) : ℝ) ≤ _ at h
  rw [hfφ] at h
  have hProductSqBound : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hyNeZero j
  have hhf : logHeight ((∏ j, y j)⁻¹ • y) = logHeight y := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero hProductSqBound)]
  have hhy : logHeight y = Real.log ((⨆ j, |a j| : ℤ) : ℝ) := by
    rw [hy', logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero ha0)]
    exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd
  have hdisc : Real.log |((discr ℚ : ℤ) : ℝ)| = 0 := by rw [discr_rat]; simp
  rw [hhf, hdisc] at h
  simp only [Nat.cast_one, div_one, one_mul, Nat.cast_zero, zero_add, add_zero, mul_one] at h
  set M : ℝ := ((⨆ j, |a j| : ℤ) : ℝ) with hM
  set R : ℝ := (abcRadical (∏ j, a j).natAbs : ℝ) with hR
  have hT : (unitEquationPair k).truncCount2 (F := ℚ) y ≤ Real.log R := trunc_count_le_log_radical a ha
  have hRBound : 0 < R := by rw [hR]; exact_mod_cast one_le_natural_radical6 _
  have hai : |(a i : ℝ)| ≤ M := by
    rw [hM, ← Int.cast_abs]
    exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove i
  have hM1 : 1 ≤ M := by
    have h0 : |(a 0 : ℝ)| ≤ M := by
      rw [hM, ← Int.cast_abs]
      exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove 0
    have : (1 : ℝ) ≤ |(a 0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (ha 0)
    linarith
  have hL : Real.log M ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by
    rw [hhy, show logHeight (ι := Fin ((unitEquationPair k).M + 1)) y = Real.log M from hhy] at h
    calc Real.log M ≤ (unitEquationPair k).truncCount2 (F := ℚ) y + ε / (1 + ε) * Real.log M + C := h
      _ ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by linarith
  have hL' : Real.log M ≤ (1 + ε) * Real.log R + (1 + ε) * C := by
    have hmul := mul_le_mul_of_nonneg_left hL hOneAddEpsPos.le
    have hee : (1 + ε) * (ε / (1 + ε)) = ε := by field_simp
    have hExp : (1 + ε) * (Real.log R + ε / (1 + ε) * Real.log M + C) =
        (1 + ε) * Real.log R + ε * Real.log M + (1 + ε) * C := by
      rw [mul_add, mul_add, ← mul_assoc, hee]
    linarith
  calc |(a i : ℝ)| ≤ M := hai
    _ = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp ((1 + ε) * C + Real.log R * (1 + ε)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp ((1 + ε) * C) * R ^ (1 + ε) := by rw [Real.exp_add, Real.rpow_def_of_pos hRBound]

end ArithmeticCore.V.PairHeightApplications

namespace StatementData

theorem generalized_abc_of_pair_height : PairHeightConjecture → GeneralizedAbcConjecture :=
  ArithmeticCore.V.PairHeightApplications.generalized_abc_of_charts_and_heights ArithmeticCore.V.importedCharts.extension_of_homogeneous_points

end StatementData
