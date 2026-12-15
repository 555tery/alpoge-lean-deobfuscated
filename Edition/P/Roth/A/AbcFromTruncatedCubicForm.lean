/- Reading edition
Bounds the coefficient norm of the cubic form xy(x+y), identifies first truncated counts
with logarithms of radicals, and derives an abc exponent bound from truncated count
bounds.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

private theorem coeffNorm_eq_sum_of_support_subset {Φ : MvPolynomial (Fin 2) ℤ} {s : Finset (Fin 2 →₀ ℕ)}
    (h : Φ.support ⊆ s) : binaryCoeffNorm Φ = ∑ m ∈ s, |(Φ.coeff m : ℝ)| := by
  unfold binaryCoeffNorm
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem coeffNorm_add_le2 (p q : MvPolynomial (Fin 2) ℤ) : binaryCoeffNorm (p + q) ≤ binaryCoeffNorm p + binaryCoeffNorm q := by
  classical
  rw [coeffNorm_eq_sum_of_support_subset (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeffNorm_eq_sum_of_support_subset (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeffNorm_eq_sum_of_support_subset (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem coeffNorm_monomial_le_one (s : Fin 2 →₀ ℕ) : binaryCoeffNorm (monomial s (1 : ℤ)) ≤ 1 := by
  rw [coeffNorm_eq_sum_of_support_subset MvPolynomial.support_monomial_subset]
  simp

theorem coeffNorm_cubic_xy_le_two : binaryCoeffNorm (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) ≤ 2 := by
  have hm : ∀ i j k : Fin 2, (X i * X j * X k : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 := by
    intro i j k
    simp only [X, monomial_mul, mul_one]
  rw [mul_add, hm, hm]
  refine (coeffNorm_add_le2 _ _).trans ?_
  linarith [coeffNorm_monomial_le_one (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 0 1),
    coeffNorm_monomial_le_one (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1)]

theorem truncCount_one_eq_log_radical (n : ℕ) :
    truncatedLogCounting (2 - 1) (n : ℤ) = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
  unfold truncatedLogCounting
  rw [Int.natAbs_cast, Nat.cast_prod, Real.log_prod (fun l hl => by
    exact_mod_cast (Nat.mem_primeFactors.mp hl).1.ne_zero)]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hl
  have hpos : 0 < n.factorization l := hp.factorization_pos_of_dvd hn hd
  rw [show min (2 - 1) (n.factorization l) = 1 by omega]
  simp

theorem abc_exponent_from_truncated_bound (hX : SquarefreeHomogeneousForm 3 (X 0 * X 1 * (X 0 + X 1) :
    MvPolynomial (Fin 2) ℤ)) : truncatedCountDepthTwoReduction := by
  intro C hC t a b c ha hb hab hc hPhiAux2
  have hCardAux8 : (c : ℤ) = a + b := by exact_mod_cast hc.symm
  have hcR : (c : ℝ) = a + b := by exact_mod_cast hc.symm
  have haReal : (0 : ℝ) < a := by exact_mod_cast ha
  have hbAux2 : (0 : ℝ) < b := by exact_mod_cast hb
  have hcpos : (0 : ℝ) < c := by rw [hcR]; linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hcop : IsCoprime (a : ℤ) (-(c : ℤ)) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
    exact ⟨u - v, -v, by rw [hCardAux8]; linear_combination huv⟩
  have hRealization : evalBinary (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) = ((a * b * c : ℕ) : ℤ) := by
    simp [evalBinary, hCardAux8]
    try ring
  have hNonzero : evalBinary (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) ≠ 0 := by
    rw [hRealization]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
  have hmax : pairHeight (a : ℤ) (-(c : ℤ)) = c := by
    unfold pairHeight
    push_cast
    rw [abs_neg, abs_of_nonneg haReal.le, abs_of_nonneg hcpos.le]
    exact max_eq_right (by rw [hcR]; linarith)
  have hLc : Real.log (binaryCoeffNorm (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) ≤ 1 := by
    have h0 : 0 ≤ binaryCoeffNorm (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]; norm_num
    · linarith [Real.log_le_sub_one_of_pos h, coeffNorm_cubic_xy_le_two]
  have hCNonneg : (0 : ℝ) ≤ (C 2 3 (40 * t + 39) : ℝ) := Nat.cast_nonneg _
  have hThetaLeM : (C 2 3 (40 * t + 39) : ℝ) * (1 + Real.log (binaryCoeffNorm (X 0 * X 1 * (X 0 + X 1)))) ≤
      Real.log (pairHeight (a : ℤ) (-(c : ℤ))) := by
    rw [hmax]
    have h2 : ((depthTwoHeightBound C t : ℕ) : ℝ) = 2 * (C 2 3 (40 * t + 39) : ℝ) + 8 * t + 10 := by
      simp [depthTwoHeightBound]
    have hPos12 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + Real.log (binaryCoeffNorm (X 0 * X 1 * (X 0 + X 1) :
      MvPolynomial (Fin 2) ℤ)) ≤ 2 by linarith) hCNonneg]
  have hk : SimpleOrSqrtKappa 2 3 (Real.sqrt 6) := Or.inr ⟨rfl, by norm_num⟩
  have main := hC 2 3 (40 * t + 39) le_rfl le_rfl (Real.sqrt 6) hk _ hX (a : ℤ) (-(c : ℤ)) hcop hNonzero hThetaLeM
  rw [hmax, hRealization, truncCount_one_eq_log_radical] at main
  have hβ : (1 : ℝ) / (((40 * t + 39 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 1) / 40 := by
    push_cast
    rw [div_div]
    congr 1
    ring
  rw [hβ] at main
  have hMemRadical : (0 : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.mem_primeFactors.mp hp).1.ne_zero)
  rw [← Real.log_lt_log_iff hcpos (Real.rpow_pos_of_pos hMemRadical _), Real.log_rpow hMemRadical]
  have hLBound : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
  set L := Real.log (c : ℝ)
  set R := Real.log ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ)
  set e := 1 / ((t : ℝ) + 1) with he
  set s := Real.sqrt 6 with hs
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have hSPow6 : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hSLower4 : 2.44 < s := by nlinarith
  have hSUpper : s < 2.45 := by nlinarith
  have main' : (3 - s - 2 * (e / 40)) * L < R := by
    have := main
    push_cast at this
    linarith
  have hθ : 0 < 3 - s := by linarith
  have hBounds2 : 0 ≤ (3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20 := by
    nlinarith [mul_le_of_le_one_left hθ.le he1]
  have hGapLe : 0 ≤ e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) := by
    have : e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) =
        e * ((3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20) := by ring
    rw [this]
    exact mul_nonneg he0.le hBounds2
  have hOneAux3 : 0 < 1 + e * (3 - s) := by positivity
  have key : (3 - s) * L < (1 + e * (3 - s)) * R := by
    nlinarith [mul_lt_mul_of_pos_left main' hOneAux3, mul_nonneg hGapLe hLBound]
  rw [div_add' _ _ _ hθ.ne', div_mul_eq_mul_div, lt_div_iff₀ hθ]
  linarith

end ArithmeticCore.Roth2
