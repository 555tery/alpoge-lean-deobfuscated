/- Reading edition
Combines radical estimates for products with separability and coprimality of sufficiently
separated polynomial translates to derive a conditional bound on large prime square
divisors.
-/

module
public import P.Consequences.P.PowerFreeValueDensityReductions

public section

noncomputable section

namespace ArithmeticResults

open Polynomial Finset StatementData

private theorem natural_radical_pos4 (n : ℕ) : 0 < abcRadical n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem prime_mul_natural_radical_dvd_of_sq_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ^ 2 ∣ n) :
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

private theorem natural_radical_mul_le5 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    abcRadical (a * b) ≤ abcRadical a * abcRadical b := by
  have hpos := Nat.mul_pos (natural_radical_pos4 a) (natural_radical_pos4 b)
  unfold abcRadical at hpos ⊢
  rw [Nat.primeFactors_mul ha hb]
  apply Nat.le_of_dvd hpos
  rw [← prod_union_inter]
  exact dvd_mul_right _ _

private theorem natural_radical_prod_le (N : ℕ → ℕ) (J : ℕ) (h : ∀ i < J, N i ≠ 0) :
    abcRadical (∏ i ∈ range J, N i) ≤ ∏ i ∈ range J, abcRadical (N i) := by
  induction J with
  | zero => simp [abcRadical]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    have h1 : ∏ i ∈ range J, N i ≠ 0 :=
      prod_ne_zero_iff.2 fun i hi => h i (by rw [mem_range] at hi; omega)
    calc _ ≤ abcRadical (∏ i ∈ range J, N i) * abcRadical (N J) := natural_radical_mul_le5 h1 (h J (by omega))
      _ ≤ _ := Nat.mul_le_mul_right _ (ih fun i hi => h i (by omega))

open scoped Classical in
private theorem pow_card_sq_dvd_mul_radical_le_prod (N : ℕ → ℕ) (J : ℕ) (hN : ∀ i < J, N i ≠ 0) (P : ℝ)
    (hP : 1 ≤ P) :
    P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} *
        (abcRadical (∏ i ∈ range J, N i) : ℝ) ≤ ∏ i ∈ range J, (N i : ℝ) := by
  set B := {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  have hqLower : ∀ i ∈ range J, 1 ≤ (N i : ℝ) / abcRadical (N i) := by
    intro i hi
    have hpos := natural_radical_pos4 (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos), one_mul]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hN i (mem_range.1 hi)))
      (Nat.prod_primeFactors_dvd _)
  have hQLe : ∀ i ∈ B, P ≤ (N i : ℝ) / abcRadical (N i) := by
    intro i hi
    obtain ⟨hi, p, hp, hPp, hdvd⟩ := mem_filter.1 hi
    have hRewrite12 := hN i (mem_range.1 hi)
    have hpos := natural_radical_pos4 (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    have hle : p * abcRadical (N i) ≤ N i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hRewrite12) (prime_mul_natural_radical_dvd_of_sq_dvd hRewrite12 hp hdvd)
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
    prod_pos fun i _ => by exact_mod_cast natural_radical_pos4 _
  have h2 : (∏ i ∈ range J, (N i : ℝ) / abcRadical (N i)) * (abcRadical (∏ i ∈ range J, N i) : ℝ) ≤
      ∏ i ∈ range J, (N i : ℝ) := by
    rw [prod_div_distrib, div_mul_eq_mul_div, div_le_iff₀ hR]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => Nat.cast_nonneg _)
    exact_mod_cast natural_radical_prod_le N J hN
  exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2

private theorem abs_eval_le_sum_abs_coeff_mul_pow3 (g : ℤ[X]) (x : ℤ) :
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

private theorem separable_comp_X_add_C {K : Type*} [Field K] {h : K[X]} (hh : h.Separable)
    (a : K) : (h.comp (X + C a)).Separable := by
  have hc := IsCoprime.map hh (compRingHom (X + C a))
  unfold Separable
  rw [derivative_comp]
  simpa using hc

private theorem coprime_translates_of_large_distance {h : ℂ[X]} (hh : h ≠ 0) {a b : ℂ}
    (hab : 2 * ∑ w ∈ h.roots.toFinset, ‖w‖ < ‖a - b‖) :
    IsCoprime (h.comp (X + C a)) (h.comp (X + C b)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  by_contra hcon
  simp only [ne_eq, not_or, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [coe_aeval_eq_eval] at h1 h2
  simp only [eval_comp, eval_add, eval_X, eval_C] at h1 h2
  have hle : ∀ w : ℂ, h.eval w = 0 → ‖w‖ ≤ ∑ w ∈ h.roots.toFinset, ‖w‖ := fun w hw =>
    single_le_sum (f := fun w => ‖w‖) (fun w _ => norm_nonneg w)
      (Multiset.mem_toFinset.2 ((mem_roots hh).2 hw))
  have hsub : a - b = (z + a) - (z + b) := by ring
  have := norm_sub_le (z + a) (z + b)
  rw [← hsub] at this
  linarith [hle _ h1, hle _ h2]

theorem large_square_bound_of_radical_bound : ShiftedSquareBoundOfRadicalBound := by
  intro hMemRadical f hf
  classical
  set h : ℂ[X] := f.map (Int.castRingHom ℂ) with hHDef2
  have hMapEq9 : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = h := by
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  have hsep : h.Separable := hMapEq9 ▸ hf.map
  have hhNonneg2 : h ≠ 0 := hsep.ne_zero
  set hRNonneg3 := ∑ w ∈ h.roots.toFinset, ‖w‖
  refine ⟨⌈2 * hRNonneg3⌉₊ + 1, Nat.succ_pos _, fun J => ?_⟩
  set l := ⌈2 * hRNonneg3⌉₊ + 1 with hlEq2
  have hl : 2 * hRNonneg3 < l := by
    rw [hlEq2]; push_cast; linarith [Nat.le_ceil (2 * hRNonneg3)]
  set g : ℤ[X] := ∏ i ∈ range J, f.comp (X + C ((i * l : ℕ) : ℤ)) with hgDef2
  have hgAux6 : g.map (Int.castRingHom ℂ) = ∏ i ∈ range J, h.comp (X + C ((i : ℂ) * l)) := by
    simp [g, h, Polynomial.map_prod, Polynomial.map_comp]
  have hg : (g.map (Int.castRingHom ℚ)).Separable := by
    rw [← separable_map (algebraMap ℚ ℂ), Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ), hgAux6]
    apply separable_prod'
    · intro x _ y _ hxy
      apply coprime_translates_of_large_distance hhNonneg2
      have hxy' : (1 : ℝ) ≤ |(x : ℝ) - y| := by
        have := Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hxy : (x : ℤ) ≠ y))
        exact_mod_cast this
      have heq : (x : ℂ) * l - (y : ℂ) * l = (((x : ℝ) - y) * l : ℝ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      nlinarith
    · intro x _
      exact separable_comp_X_add_C hsep _
  obtain ⟨c, hc, hcb⟩ := hMemRadical g hg 1 one_pos
  set D := g.natDegree
  set S := ∑ i ∈ range (D + 1), |(g.coeff i : ℝ)|
  refine ⟨max (S * 2 ^ D / c) S, fun m P hP hnz => ?_⟩
  set N : ℕ → ℕ := fun i => (f.eval (m + ((i * l : ℕ) : ℤ))).natAbs with hNDef5
  have hN : ∀ i < J, N i ≠ 0 := fun i hi => Int.natAbs_ne_zero.2 (hnz i hi)
  have hgm : g.eval m = ∏ i ∈ range J, f.eval (m + ((i * l : ℕ) : ℤ)) := by
    simp [g, eval_prod, eval_comp]
  have hgEq2 : (g.eval m).natAbs = ∏ i ∈ range J, N i := by
    rw [hgm]; exact map_prod Int.natAbsHom _ _
  have hEvalProd2 : |((g.eval m : ℤ) : ℝ)| = ∏ i ∈ range J, (N i : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, hgEq2]; push_cast; rfl
  have hCount : {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} =
      {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} := by
    apply filter_congr
    intro i _
    simp only [N, ← Int.natCast_dvd, Nat.cast_pow]
  have hAux := pow_card_sq_dvd_mul_radical_le_prod N J hN P hP
  rw [← hEvalProd2, ← hgEq2] at hAux
  rw [hCount]
  set j := #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  set R := (abcRadical (g.eval m).natAbs : ℝ)
  have hR1 : 1 ≤ R := Nat.one_le_cast.2 (natural_radical_pos4 _)
  have hjAux2 : 0 ≤ P ^ j := pow_nonneg (by linarith) _
  have hInd2 := abs_eval_le_sum_abs_coeff_mul_pow3 g m
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  by_cases hm : m = 0
  · subst hm
    calc P ^ j ≤ P ^ j * R := le_mul_of_one_le_right hjAux2 hR1
      _ ≤ |((g.eval 0 : ℤ) : ℝ)| := hAux
      _ ≤ S * (|((0 : ℤ) : ℝ)| + 1) ^ D := hInd2
      _ = S := by simp
      _ ≤ max (S * 2 ^ D / c) S := le_max_right _ _
      _ = max (S * 2 ^ D / c) S * (|((0 : ℤ) : ℝ)| + 1) ^ 2 := by simp
  · set t := |(m : ℝ)| with htDef
    have ht : 1 ≤ t := by
      rw [htDef, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have hgne : g.eval m ≠ 0 := by
      rw [hgm]; exact prod_ne_zero_iff.2 fun i hi => hnz i (mem_range.1 hi)
    have hc' := hcb m hm hgne
    set u := t ^ ((D : ℝ) - 1 - 1) with huDef
    have hu : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have hTPow3 : t ^ D = u * t ^ 2 := by
      rw [huDef, ← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_add (by linarith)]
      congr 1; ring
    have h2t : (t + 1) ^ D ≤ 2 ^ D * t ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) D
    have main : P ^ j * c * u ≤ S * 2 ^ D * t ^ 2 * u :=
      calc P ^ j * c * u = P ^ j * (c * u) := by ring
        _ ≤ P ^ j * R := mul_le_mul_of_nonneg_left hc' hjAux2
        _ ≤ |((g.eval m : ℤ) : ℝ)| := hAux
        _ ≤ S * (t + 1) ^ D := hInd2
        _ ≤ S * (2 ^ D * t ^ D) := mul_le_mul_of_nonneg_left h2t hS
        _ = S * 2 ^ D * t ^ 2 * u := by rw [hTPow3]; ring
    have bounded_automorphic_zilber_pink : P ^ j * c ≤ S * 2 ^ D * t ^ 2 := le_of_mul_le_mul_right main hu
    calc P ^ j = P ^ j * c / c := by field_simp
      _ ≤ S * 2 ^ D * t ^ 2 / c := div_le_div_of_nonneg_right bounded_automorphic_zilber_pink hc.le
      _ = S * 2 ^ D / c * t ^ 2 := by ring
      _ ≤ S * 2 ^ D / c * (t + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2)
          (by positivity)
      _ ≤ max (S * 2 ^ D / c) S * (t + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end ArithmeticResults
