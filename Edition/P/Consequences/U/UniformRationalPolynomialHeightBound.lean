/- Reading edition
Clears denominators in a finite family of rational multivariate polynomials to bound its
logarithmic height estimate uniformly by a constant times the number field degree.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

private lemma absoluteValue_intCast_le_abs {K : Type} [Field K] (v : AbsoluteValue K ℝ) (m : ℤ) :
    v (m : K) ≤ |(m : ℝ)| := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · push_cast
    rw [Nat.abs_cast]
    exact v.apply_nat_le_self n
  · push_cast
    rw [map_neg_eq_map, abs_neg, Nat.abs_cast]
    exact v.apply_nat_le_self n

open Height AdmissibleAbsValues Finset in
private lemma mul_height_bound_of_cleared_coeffs {K : Type} [Field K] [CharZero K]
    [AdmissibleAbsValues K] {ι ι' : Type} [Finite ι'] [Nonempty ι'] (q : ι' → MvPolynomial ι K)
    {D : ℕ} (hD : D ≠ 0) {B : ℝ} (hB : 0 ≤ B) {M : ℕ} (hM : ∀ j, #(q j).support ≤ M)
    (hq : ∀ j, ∀ s ∈ (q j).support, ∃ m : ℤ, (D : K) * (q j).coeff s = m ∧ |(m : ℝ)| ≤ B) :
    mulHeightBound q ≤ (M * B) ^ totalWeight K := by
  have hD' : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hValEq3 (v : AbsoluteValue K ℝ) : 0 < v D := v.pos hD'
  have hc (v : AbsoluteValue K ℝ) (c : K) : v c = (v D)⁻¹ * v ((D : K) * c) := by
    rw [map_mul, inv_mul_cancel_left₀ (hValEq3 v).ne']
  have hSup4 (v : AbsoluteValue K ℝ) :
      ⨆ j, (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c) ≤ M * B * (v D)⁻¹ := by
    have h₀ : 0 ≤ B * (v D)⁻¹ := mul_nonneg hB (inv_nonneg.mpr (hValEq3 v).le)
    refine Real.iSup_le (fun j ↦ ?_) (by rw [mul_assoc]; positivity)
    calc (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c)
        = ∑ s ∈ (q j).support, v ((q j).coeff s) := rfl
      _ ≤ ∑ s ∈ (q j).support, B * (v D)⁻¹ := by
          refine sum_le_sum fun s hs ↦ ?_
          obtain ⟨m, hm, hBLe3⟩ := hq j s hs
          rw [hc v, hm, mul_comm]
          gcongr
          exact (absoluteValue_intCast_le_abs v m).trans hBLe3
      _ = #(q j).support * (B * (v D)⁻¹) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M * (B * (v D)⁻¹) := by gcongr; exact_mod_cast hM j
      _ = M * B * (v D)⁻¹ := by ring
  have hSupCoeffLe (v : nonarchAbsVal (K := K)) :
      ⨆ j, max (⨆ s : (q j).support, v.val ((q j).coeff s)) 1 ≤ (v.val D)⁻¹ := by
    have hWitness := isNonarchimedean _ v.prop
    have hD1 : v.val (D : K) ≤ 1 := hWitness.apply_natCast_le_one (by simp) (by simp)
    have h1 : 1 ≤ (v.val D)⁻¹ := (one_le_inv₀ (hValEq3 v.val)).mpr hD1
    refine Real.iSup_le (fun j ↦ max_le (Real.iSup_le (fun s ↦ ?_) (by positivity)) h1)
      (by positivity)
    obtain ⟨m, hm, -⟩ := hq j s s.prop
    rw [hc v.val, hm]
    calc (v.val D)⁻¹ * v.val (m : K) ≤ (v.val D)⁻¹ * 1 := by
          gcongr
          exact hWitness.apply_intCast_le_one (by simp) (by simp) (fun x ↦ by simp)
      _ = (v.val D)⁻¹ := mul_one _
  have hg : (fun v : nonarchAbsVal (K := K) ↦ (v.val D)⁻¹).HasFiniteMulSupport :=
    (hasFiniteMulSupport hD').inv
  have hf : (fun v : nonarchAbsVal (K := K) ↦
      ⨆ j, max (⨆ s : (q j).support, v.val ((q j).coeff s)) 1).HasFiniteMulSupport := by
    refine Set.Finite.subset hg fun v hWitness ↦ ?_
    obtain ⟨j⟩ := ‹Nonempty ι'›
    have h1 : 1 ≤ ⨆ j, max (⨆ s : (q j).support, v.val ((q j).coeff s)) 1 :=
      Finite.le_ciSup_of_le j (le_max_right _ _)
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm hWitness)) (hSupCoeffLe v))
  calc mulHeightBound q
      = (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c)).prod *
          ∏ᶠ v : nonarchAbsVal, ⨆ j, max (⨆ s : (q j).support, v.val ((q j).coeff s)) 1 :=
        mulHeightBound_eq q
    _ ≤ (archAbsVal.map fun v : AbsoluteValue K ℝ ↦ M * B * (v (D : K))⁻¹).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), (v.val (D : K))⁻¹ := by
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg fun j ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
            fun v _ ↦ hSup4 v
        · exact finprod_le_finprod₀ hf
            (fun v ↦ Real.iSup_nonneg fun j ↦ le_max_of_le_right zero_le_one) hg hSupCoeffLe
        · exact finprod_nonneg fun v ↦ Real.iSup_nonneg fun j ↦ le_max_of_le_right zero_le_one
        · exact Multiset.prod_map_nonneg fun v _ ↦ by have := hValEq3 v; positivity
    _ = (M * B) ^ totalWeight K *
          ((archAbsVal.map fun v : AbsoluteValue K ℝ ↦ v (D : K)).prod *
            ∏ᶠ v : nonarchAbsVal (K := K), v.val (D : K))⁻¹ := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
          Multiset.prod_map_inv, finprod_inv_distrib, mul_inv, mul_assoc]
        rfl
    _ = (M * B) ^ totalWeight K := by rw [product_formula hD', inv_one, mul_one]

open Finset in
theorem exists_log_height_bound_le_degree_mul {ι ι' : Type} [Finite ι] [Finite ι'] (p : ι' → MvPolynomial ι ℚ) :
    ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
      log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F) (p j))) 1) ≤
        K * finrank ℚ F := by
  classical
  have := Fintype.ofFinite ι'
  rcases isEmpty_or_nonempty ι' with hι' | hι'
  · refine ⟨0, fun F _ _ ↦ ?_⟩
    rw [show (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j)) = 0 from Subsingleton.elim _ _,
      Height.max_mulHeightBound_zero_one_eq_one]
    simp
  set D : ℕ := ∏ j, ∏ s ∈ (p j).support, ((p j).coeff s).den
  have hD0 : D ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ prod_ne_zero_iff.mpr fun s _ ↦ ((p j).coeff s).den_nz
  set M : ℕ := ∑ j, #(p j).support
  set B : ℝ := ∑ j, ∑ s ∈ (p j).support, |(((D : ℚ) * (p j).coeff s : ℚ) : ℝ)|
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨log (max (M * B) 1), fun F _ _ ↦ ?_⟩
  have hsupp (j : ι') : (MvPolynomial.map (algebraMap ℚ F) (p j)).support = (p j).support :=
    MvPolynomial.support_map_of_injective _ (algebraMap ℚ F).injective
  have key : Height.mulHeightBound (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j)) ≤
      (M * B) ^ Height.totalWeight F :=
    mul_height_bound_of_cleared_coeffs (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j))
    hD0 hB0 (M := M) (fun j ↦ by
      rw [hsupp]
      exact single_le_sum (f := fun j ↦ #(p j).support) (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
    (fun j s hs ↦ by
      rw [hsupp] at hs
      obtain ⟨k, hk⟩ : ((p j).coeff s).den ∣ D :=
        (dvd_prod_of_mem _ hs).trans (dvd_prod_of_mem (fun j ↦ ∏ s ∈ (p j).support,
          ((p j).coeff s).den) (mem_univ j))
      have hq : (D : ℚ) * (p j).coeff s = ((k * ((p j).coeff s).num : ℤ) : ℚ) := by
        rw [hk]
        push_cast
        rw [← Rat.mul_den_eq_num]
        ring
      refine ⟨k * ((p j).coeff s).num, ?_, ?_⟩
      · rw [MvPolynomial.coeff_map, ← map_natCast (algebraMap ℚ F), ← map_mul, hq, map_intCast]
      · have h1 : |((k * ((p j).coeff s).num : ℤ) : ℝ)| =
            |(((D : ℚ) * (p j).coeff s : ℚ) : ℝ)| := by
          rw [hq, Rat.cast_intCast]
        rw [h1]
        exact (single_le_sum (f := fun s ↦ |(((D : ℚ) * (p j).coeff s : ℚ) : ℝ)|)
          (fun _ _ ↦ abs_nonneg _) hs).trans
          (single_le_sum (f := fun j ↦ ∑ s ∈ (p j).support, |(((D : ℚ) * (p j).coeff s : ℚ) : ℝ)|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ j)))
  have hPowBound8 : max (Height.mulHeightBound (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j))) 1 ≤
      max (M * B) 1 ^ Height.totalWeight F :=
    max_le (key.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hB0) (le_max_left _ _) _))
      (one_le_pow₀ (le_max_right _ _))
  calc log (max (Height.mulHeightBound (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j))) 1)
      ≤ log (max (M * B) 1 ^ Height.totalWeight F) :=
        log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hPowBound8
    _ = log (max (M * B) 1) * finrank ℚ F := by
        rw [log_pow, totalWeight_eq_finrank, mul_comm]

end ArithmeticResults
