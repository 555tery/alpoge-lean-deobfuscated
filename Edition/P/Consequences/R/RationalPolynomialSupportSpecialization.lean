/- Reading edition
Combines rational height formulas, compatibility of root counts and bounds on coefficient
heights and prime support to specialize a conditional polynomial estimate to integer data.
-/

module
public import P.Consequences.U.UniformAbcDiophantineConsequences
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport
public import P.Consequences.L.LogarithmicRadicalValuationBounds
public import P.Consequences.H.HeightInvarianceAndRootBound
public import P.Consequences.P.PrimeSupportUnderFieldExtension
public import P.Consequences.B.BoundedDegreeRootExtension

@[expose] public section

namespace ArithmeticResults

open NumberField IsDedekindDomain Module Polynomial StatementData

private lemma valuation_int_cast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ) :
    v.valuation ℚ (a : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  exact v.valuation_le_one _

private lemma valuation_int_cast_eq_one_iff_not_mem (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ) :
    v.valuation ℚ (a : ℚ) = 1 ↔ (a : 𝓞 ℚ) ∉ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  exact HeightOneSpectrum.valuation_eq_one_iff_notMem (R := 𝓞 ℚ) (K := ℚ) (v := v)

private lemma not_mem_of_prime_factors_subset (v : HeightOneSpectrum (𝓞 ℚ)) (S : Finset ℕ)
    {u : ℤ} (hu : u ≠ 0) (hScaleBound7 : ∀ p ∈ u.natAbs.primeFactors, p ∈ S)
    (hP : (((∏ p ∈ S, p : ℕ) : ℤ) : 𝓞 ℚ) ∉ v.asIdeal) : (u : 𝓞 ℚ) ∉ v.asIdeal := by
  intro hmem
  have habs : ((u.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    rcases Int.natAbs_eq u with h | h
    · rw [h, Int.cast_natCast] at hmem; exact hmem
    · rw [h, Int.cast_neg, neg_mem_iff, Int.cast_natCast] at hmem; exact hmem
  rw [Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.2 hu), Nat.cast_prod] at habs
  obtain ⟨p, hp, hvAux6⟩ := Ideal.IsPrime.prod_mem_iff.1 habs
  rw [Nat.cast_pow] at hvAux6
  have hp' : ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := v.isPrime.mem_of_pow_mem _ hvAux6
  apply hP
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun q : ℕ => q) (hScaleBound7 p hp)
  rw [Int.cast_natCast, hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hp'

private lemma ht_rat_div_of_is_coprime_pos {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) :
    ht ((x : ℚ) / (y : ℚ)) = Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  have hc : Nat.Coprime x.natAbs y.natAbs := Int.isCoprime_iff_gcd_eq_one.1 hxy
  have hn := Rat.num_div_eq_of_coprime hy hc
  have hd := Rat.den_div_eq_of_coprime hy hc
  unfold ht
  rw [finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, hn]
  congr 1
  have hd' : (((x / y : ℚ).den : ℤ) : ℝ) = (y : ℝ) := by rw [hd]
  push_cast at hd'
  rw [Nat.cast_max, hd', abs_of_pos (by exact_mod_cast hy : (0 : ℝ) < y)]
  simp [Nat.cast_natAbs]

private lemma ht_rat_div_of_is_coprime {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y) :
    ht ((x : ℚ) / (y : ℚ)) = Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  rcases hy.lt_or_gt with hy | hy
  · have h := ht_rat_div_of_is_coprime_pos (neg_pos.2 hy) hxy.neg_neg
    have he : (((-x : ℤ) : ℚ) / ((-y : ℤ) : ℚ)) = (x : ℚ) / (y : ℚ) := by
      push_cast; exact neg_div_neg_eq _ _
    rw [he] at h
    rw [h]
    push_cast
    rw [abs_neg, abs_neg]
  · exact ht_rat_div_of_is_coprime_pos hy hxy

private lemma projective_root_count_alg_closure_eq_complex2 (n : ℕ) (f : ℤ[X]) :
    projectiveRootCount (AlgebraicClosure ℚ) n (f.map (algebraMap ℤ ℚ)) = projectiveRootCount ℂ n f := by
  unfold projectiveRootCount
  have hdeg : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
  have hCompat := (IsAlgClosed.splits ((f.map (algebraMap ℤ ℚ)).map
    (algebraMap ℚ (AlgebraicClosure ℚ)))).image_rootSet
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure ℚ))
  rw [hdeg, ← rootSet_map (T := ℚ) (R := ℂ) f, ← hCompat]
  congr 1
  exact (Set.ncard_image_of_injective _
    (RingHom.injective
      (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure ℚ)).toRingHom)).symm

private lemma coefficient_height_sum_map_int_le {n : ℕ} {f : ℤ[X]} (hf : f.natDegree ≤ n) {H : ℝ} (m : ℤ)
    (hH : ∀ i, |(f.coeff i : ℝ)| ≤ H) :
    coefficientHeightSum (f.map (algebraMap ℤ ℚ)) ≤
      (n + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
  have hdeg : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
  have hL : 0 ≤ Real.log (max (max H |(m : ℝ)|) 2) :=
    Real.log_nonneg (by linarith [le_max_right (max H |(m : ℝ)|) 2])
  unfold coefficientHeightSum
  rw [hdeg]
  calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f.map (algebraMap ℤ ℚ)).coeff i)
      ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), Real.log (max (max H |(m : ℝ)|) 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [coeff_map, algebraMap_int_eq, eq_intCast, ht_intCast2]
        refine Real.log_le_log (by positivity) (max_le ?_ ?_)
        · exact (hH i).trans ((le_max_left _ _).trans (le_max_left _ _))
        · exact le_max_of_le_right one_le_two
    _ = (f.natDegree + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (n + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
        gcongr

private lemma normalized_log_norm_sum_prime_prod_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    normalizedLogNormSum (valuationSupport (((∏ p ∈ S, p : ℕ) : ℤ) : ℚ)) ≤ 2 * ∑ p ∈ S, Real.log p := by
  refine (support_log_norm_le_twice_ht _).trans ?_
  have hP : (1 : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero))
  rw [ht_intCast2]
  push_cast at hP ⊢
  rw [abs_of_nonneg (by positivity), max_eq_left hP,
    Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]

theorem integer_support_bound_of_polynomial_estimate : ThueMahlerOfRationalBinaryFormBound := by
  intro hTLower n hn
  obtain ⟨c, hc⟩ := hTLower n hn
  refine ⟨4 + |c| * (n + 3), ?_⟩
  intro f hfd hRoot5 H S hS m u x y hH hm hu hScaleBound7 hxy heq
  set L := Real.log (max (max H |(m : ℝ)|) 2) with hLDef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (le_max_right _ _)
  have hLogTwo : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hsum : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hc' : 0 ≤ 4 + |c| * (n + 3) := by positivity
  by_cases hy : y = 0
  · subst hy
    have hx : |x| = 1 := Int.isUnit_iff_abs_eq.1 (isCoprime_zero_right.1 hxy)
    have hx' : |(x : ℝ)| = 1 := by rw [← Int.cast_abs, hx, Int.cast_one]
    rw [hx', Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one]
    exact mul_nonneg hc' (by linarith)
  · set P : ℕ := ∏ p ∈ S, p with hPEq
    have hP0 : ((P : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
    have hdeg : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
    have hw : IsSUnit (valuationSupport ((P : ℤ) : ℚ)) (u : ℚ) := by
      refine ⟨Int.cast_ne_zero.2 hu, fun v hWitness => ?_⟩
      rw [mem_valuationSupport_iff hP0, not_not, valuation_int_cast_eq_one_iff_not_mem] at hWitness
      rw [valuation_int_cast_eq_one_iff_not_mem]
      exact not_mem_of_prime_factors_subset v S hu hScaleBound7 hWitness
    have hEvalEq6 : homogeneousEval2 n (f.map (algebraMap ℤ ℚ)) (x : ℚ) (y : ℚ) = (m : ℚ) * (u : ℚ) := by
      have h := congrArg (Int.cast : ℤ → ℚ) heq
      unfold homogeneousEval2 at h ⊢
      push_cast at h
      simpa [coeff_map] using h
    have key := hc ℚ (finrank_self ℚ) (f.map (algebraMap ℤ ℚ)) (hdeg.le.trans hfd)
      (by rw [projective_root_count_alg_closure_eq_complex2]; exact hRoot5)
      (fun i => by rw [coeff_map, algebraMap_int_eq, eq_intCast]; exact isIntegral_algebraMap)
      (valuationSupport ((P : ℤ) : ℚ)) (m : ℚ) (u : ℚ) (x : ℚ) (y : ℚ) (Int.cast_ne_zero.2 hm) hw
      (Int.cast_ne_zero.2 hy) (fun v _ => valuation_int_cast_le_one v x)
      (fun v _ => valuation_int_cast_le_one v y) hEvalEq6
    rw [ht_rat_div_of_is_coprime hy hxy, Rat.numberField_discr, Int.cast_one, abs_one,
      Real.log_one, add_zero] at key
    have hA := normalized_log_norm_sum_prime_prod_le S hS
    have hB : ht (m : ℚ) ≤ L := by
      rw [ht_intCast2]
      refine Real.log_le_log (by positivity) (max_le ?_ ?_)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_of_le_right one_le_two
    have hC := coefficient_height_sum_map_int_le hfd m hH
    have hCNonneg : 0 ≤ coefficientHeightSum (f.map (algebraMap ℤ ℚ)) :=
      Finset.sum_nonneg fun i _ => ht_nonneg _
    have hConstLe : c * (1 + coefficientHeightSum (f.map (algebraMap ℤ ℚ))) ≤ |c| * ((n + 3) * L) := by
      calc c * (1 + coefficientHeightSum (f.map (algebraMap ℤ ℚ)))
          ≤ |c| * (1 + coefficientHeightSum (f.map (algebraMap ℤ ℚ))) :=
            mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
        _ ≤ |c| * ((n + 3) * L) := by
            gcongr; nlinarith
    have hSumNonneg24 : 0 ≤ |c| * (n + 3) * ∑ p ∈ S, Real.log (p : ℝ) := by positivity
    nlinarith

end ArithmeticResults
