/- Reading edition
Combines radical inequalities with size and separability estimates for shifted products to
bound how often large prime squares divide nonzero shifted polynomial values.
-/

module
public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset StatementData

private theorem naturalRadical_pos (n : ℕ) : 0 < abcRadical n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem prime_mul_radical_dvd_of_sq_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ^ 2 ∣ n) :
    p * abcRadical n ∣ n := by
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p two_ne_zero).trans h, hn⟩
  unfold abcRadical
  rw [← mul_prod_erase _ _ hmem, ← mul_assoc, ← pow_two]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro q hq
    have hq' := mem_erase.1 hq
    exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq'.2)).2 (Ne.symm hq'.1)
  · exact h
  · exact (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

private theorem natural_radical_mul_le7 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    abcRadical (a * b) ≤ abcRadical a * abcRadical b := by
  have hpos := Nat.mul_pos (naturalRadical_pos a) (naturalRadical_pos b)
  unfold abcRadical at hpos ⊢
  rw [Nat.primeFactors_mul ha hb]
  apply Nat.le_of_dvd hpos
  rw [← prod_union_inter]
  exact dvd_mul_right _ _

private theorem naturalRadical_prod_le (N : ℕ → ℕ) (J : ℕ) (h : ∀ i < J, N i ≠ 0) :
    abcRadical (∏ i ∈ range J, N i) ≤ ∏ i ∈ range J, abcRadical (N i) := by
  induction J with
  | zero => simp [abcRadical]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    have h1 : ∏ i ∈ range J, N i ≠ 0 :=
      prod_ne_zero_iff.2 fun i hi => h i (by rw [mem_range] at hi; omega)
    calc _ ≤ abcRadical (∏ i ∈ range J, N i) * abcRadical (N J) := natural_radical_mul_le7 h1 (h J (by omega))
      _ ≤ _ := Nat.mul_le_mul_right _ (ih fun i hi => h i (by omega))

open scoped Classical in
private theorem pow_large_square_count_mul_radical_le (N : ℕ → ℕ) (J : ℕ) (hN : ∀ i < J, N i ≠ 0) (P : ℝ)
    (hP : 1 ≤ P) :
    P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} *
        (abcRadical (∏ i ∈ range J, N i) : ℝ) ≤ ∏ i ∈ range J, (N i : ℝ) := by
  set B := {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  have hqLower : ∀ i ∈ range J, 1 ≤ (N i : ℝ) / abcRadical (N i) := by
    intro i hi
    have hpos := naturalRadical_pos (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos), one_mul]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hN i (mem_range.1 hi)))
      (Nat.prod_primeFactors_dvd _)
  have hQLe : ∀ i ∈ B, P ≤ (N i : ℝ) / abcRadical (N i) := by
    intro i hi
    obtain ⟨hi, p, hp, hPp, hdvd⟩ := mem_filter.1 hi
    have hRewrite12 := hN i (mem_range.1 hi)
    have hpos := naturalRadical_pos (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    have hle : p * abcRadical (N i) ≤ N i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hRewrite12) (prime_mul_radical_dvd_of_sq_dvd hRewrite12 hp hdvd)
    calc P * abcRadical (N i) ≤ p * abcRadical (N i) :=
          mul_le_mul_of_nonneg_right hPp.le (Nat.cast_nonneg _)
      _ ≤ N i := by exact_mod_cast hle
  have hsplit := prod_filter_mul_prod_filter_not (range J)
    (fun i => ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i) (fun i => (N i : ℝ) / abcRadical (N i))
  have hRest : 1 ≤ ∏ i ∈ range J with ¬ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i,
      (N i : ℝ) / abcRadical (N i) :=
    one_le_prod₀ fun i hi => hqLower i (mem_filter.1 hi).1
  have h1 : P ^ #B ≤ ∏ i ∈ range J, (N i : ℝ) / abcRadical (N i) := by
    rw [← hsplit]
    calc P ^ #B = ∏ i ∈ B, P := (prod_const P).symm
      _ ≤ ∏ i ∈ B, (N i : ℝ) / abcRadical (N i) := prod_le_prod₀ (fun _ _ => by linarith) hQLe
      _ ≤ _ := le_mul_of_one_le_right
          (prod_nonneg fun i hi => le_trans zero_le_one (hqLower i (mem_filter.1 hi).1)) hRest
  have hR : (0 : ℝ) < ∏ i ∈ range J, (abcRadical (N i) : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast naturalRadical_pos _
  have h2 : (∏ i ∈ range J, (N i : ℝ) / abcRadical (N i)) * (abcRadical (∏ i ∈ range J, N i) : ℝ) ≤
      ∏ i ∈ range J, (N i : ℝ) := by
    rw [prod_div_distrib, div_mul_eq_mul_div, div_le_iff₀ hR]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => Nat.cast_nonneg _)
    exact_mod_cast naturalRadical_prod_le N J hN
  exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2

private theorem abs_eval_le_sum_abs_coeff_mul_pow6 (g : ℤ[X]) (x : ℤ) :
    |((g.eval x : ℤ) : ℝ)| ≤
      (∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)|) * (|(x : ℝ)| + 1) ^ g.natDegree := by
  rw [eval_eq_sum_range, sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h0 := abs_nonneg (x : ℝ)
  calc |(x : ℝ)| ^ i ≤ (|(x : ℝ)| + 1) ^ i := pow_le_pow_left₀ h0 (by linarith) i
    _ ≤ (|(x : ℝ)| + 1) ^ g.natDegree :=
      pow_le_pow_right₀ (by linarith) (by rw [mem_range] at hi; omega)

private theorem abs_coeff_le_of_coeff_sum_le (g : ℤ[X]) (S : ℕ)
    (hS : ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ S) (i : ℕ) :
    |g.coeff i| ≤ (S : ℤ) := by
  by_cases hi : i ≤ g.natDegree
  · have h1 : |(g.coeff i : ℝ)| ≤ ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| :=
      single_le_sum (f := fun i => |(g.coeff i : ℝ)|) (fun _ _ => abs_nonneg _)
        (mem_range.2 (Nat.lt_succ_of_le hi))
    have h2 : ((|g.coeff i| : ℤ) : ℝ) ≤ ((S : ℤ) : ℝ) := by
      push_cast; exact h1.trans hS
    exact_mod_cast h2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    exact Int.natCast_nonneg S

theorem shift_square_bound_of_product_bounds : ShiftedSquareBoundFromProductBounds := by
  intro hbounds separable_map_rat K hMemRadical f hf H hH J m P hP hnz
  classical
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  set l := translationStep H with hlEq2
  set g : ℤ[X] := translatedPolynomialProduct f J l with hgDef2
  have hg : (g.map (Int.castRingHom ℚ)).Separable := separable_map_rat f H J hf hH
  obtain ⟨hdeg, hsum⟩ := hbounds f H J l hfNe hH
  set CellAssignment : ℕ := translatedProductHeight f.natDegree H J l with hParamEq8
  set D := g.natDegree with hDDef2
  set S := ∑ i ∈ range (D + 1), |(g.coeff i : ℝ)| with hSDef
  have hSumBound2 : S ≤ CellAssignment := by
    have e : g.natDegree = J * f.natDegree := hdeg
    change ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ CellAssignment
    rw [e]
    exact hsum
  have hcoeff : ∀ i, |g.coeff i| ≤ (CellAssignment : ℤ) := abs_coeff_le_of_coeff_sum_le g CellAssignment hSumBound2
  set c : ℕ := K (J * f.natDegree) CellAssignment 0 with hcDef
  have hconst :
      (translatedProductRadicalConstant K f.natDegree H J : ℝ) = CellAssignment * 2 ^ (J * f.natDegree) * c + CellAssignment := by
    simp only [translatedProductRadicalConstant, hcDef, hParamEq8, hlEq2]; push_cast; ring
  rw [hconst, ← hdeg]
  set N : ℕ → ℕ := fun i => (f.eval (m + ((i * l : ℕ) : ℤ))).natAbs with hNDef5
  have hN : ∀ i < J, N i ≠ 0 := fun i hi => Int.natAbs_ne_zero.2 (hnz i hi)
  have hgm : g.eval m = ∏ i ∈ range J, f.eval (m + ((i * l : ℕ) : ℤ)) := by
    simp [g, translatedPolynomialProduct, eval_prod, eval_comp]
  have hgEq2 : (g.eval m).natAbs = ∏ i ∈ range J, N i := by
    rw [hgm]; exact map_prod Int.natAbsHom _ _
  have hEvalProd2 : |((g.eval m : ℤ) : ℝ)| = ∏ i ∈ range J, (N i : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, hgEq2]; push_cast; rfl
  have hCount : {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
      (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} =
      {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} := by
    apply filter_congr
    intro i _
    simp only [N, ← Int.natCast_dvd, Nat.cast_pow]
  have hAux := pow_large_square_count_mul_radical_le N J hN P hP
  rw [← hEvalProd2, ← hgEq2] at hAux
  rw [hCount]
  set j := #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  set R := (abcRadical (g.eval m).natAbs : ℝ) with hRDef2
  have hR1 : 1 ≤ R := Nat.one_le_cast.2 (naturalRadical_pos _)
  have hjAux2 : 0 ≤ P ^ j := pow_nonneg (by linarith) _
  have hInd2 : |((g.eval m : ℤ) : ℝ)| ≤ S * (|(m : ℝ)| + 1) ^ D := abs_eval_le_sum_abs_coeff_mul_pow6 g m
  have hS0 : (0 : ℝ) ≤ CellAssignment := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  by_cases hm : m = 0
  · subst hm
    have h0 : P ^ j ≤ CellAssignment :=
      calc P ^ j ≤ P ^ j * R := le_mul_of_one_le_right hjAux2 hR1
        _ ≤ |((g.eval 0 : ℤ) : ℝ)| := hAux
        _ ≤ S * (|((0 : ℤ) : ℝ)| + 1) ^ D := hInd2
        _ = S := by simp
        _ ≤ CellAssignment := hSumBound2
    have h1 : (0 : ℝ) ≤ CellAssignment * 2 ^ D * c := by positivity
    simp only [Int.cast_zero, abs_zero, zero_add, one_pow, mul_one]
    linarith
  · set t := |(m : ℝ)| with htDef
    have ht : 1 ≤ t := by
      rw [htDef, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have hgne : g.eval m ≠ 0 := by
      rw [hgm]; exact prod_ne_zero_iff.2 fun i hi => hnz i (mem_range.1 hi)
    have hc' : t ^ ((D : ℝ) - 1 - 1 / ((0 : ℕ) + 1 : ℝ)) ≤ (c : ℝ) * R := by
      have := hMemRadical g hg CellAssignment 0 hcoeff m hm hgne
      have e : g.natDegree = J * f.natDegree := hdeg
      rw [e] at this
      rw [hdeg]
      exact this
    set u := t ^ ((D : ℝ) - 1 - 1) with huDef
    have hu' : t ^ ((D : ℝ) - 1 - 1 / ((0 : ℕ) + 1 : ℝ)) = u := by
      rw [huDef]; norm_num
    rw [hu'] at hc'
    have hu : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have hTPow3 : t ^ D = u * t ^ 2 := by
      rw [huDef, ← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_add (by linarith)]
      congr 1; ring
    have h2t : (t + 1) ^ D ≤ 2 ^ D * t ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) D
    have hA : 0 ≤ (CellAssignment : ℝ) * 2 ^ D * t ^ 2 := by positivity
    have main : P ^ j * R ≤ CellAssignment * 2 ^ D * c * t ^ 2 * R :=
      calc P ^ j * R ≤ |((g.eval m : ℤ) : ℝ)| := hAux
        _ ≤ S * (t + 1) ^ D := hInd2
        _ ≤ CellAssignment * (t + 1) ^ D := mul_le_mul_of_nonneg_right hSumBound2 (by positivity)
        _ ≤ CellAssignment * (2 ^ D * t ^ D) := mul_le_mul_of_nonneg_left h2t hS0
        _ = CellAssignment * 2 ^ D * t ^ 2 * u := by rw [hTPow3]; ring
        _ ≤ CellAssignment * 2 ^ D * t ^ 2 * (c * R) := mul_le_mul_of_nonneg_left hc' hA
        _ = CellAssignment * 2 ^ D * c * t ^ 2 * R := by ring
    have bounded_automorphic_zilber_pink : P ^ j ≤ CellAssignment * 2 ^ D * c * t ^ 2 :=
      le_of_mul_le_mul_right main (by linarith)
    have hSq : t ^ 2 ≤ (t + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hB : (0 : ℝ) ≤ CellAssignment * 2 ^ D * c := by positivity
    calc P ^ j ≤ CellAssignment * 2 ^ D * c * t ^ 2 := bounded_automorphic_zilber_pink
      _ ≤ CellAssignment * 2 ^ D * c * (t + 1) ^ 2 := mul_le_mul_of_nonneg_left hSq hB
      _ ≤ (CellAssignment * 2 ^ D * c + CellAssignment) * (t + 1) ^ 2 := by nlinarith

end ArithmeticResults.PolynomialSieveBounds
