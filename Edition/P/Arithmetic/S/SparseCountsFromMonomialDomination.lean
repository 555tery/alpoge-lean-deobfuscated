/- Reading edition
Uses monomial domination and degree hypotheses to confine positive integer points to two
rectangles and obtain a sublinear count for bounded polynomial values.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

namespace MonomialDominatedLatticeCount

lemma card_positive_int_interval_le {X : ℝ} (hX : 0 ≤ X) :
    ((Finset.Icc (1 : ℤ) (⌊X⌋₊ : ℤ)).card : ℝ) ≤ X := by
  rw [Int.card_Icc]
  simpa using Nat.floor_le hX

lemma mem_positive_int_interval {n : ℤ} {X : ℝ} (h1 : 1 ≤ n) (hX : (n : ℝ) ≤ X) :
    n ∈ Finset.Icc (1 : ℤ) (⌊X⌋₊ : ℤ) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ n)
  refine Finset.mem_Icc.2 ⟨h1, ?_⟩
  exact Nat.cast_le.2 (Nat.le_floor (by exact_mod_cast hX))

lemma card_two_rectangles_le {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * Y ^ 3 ∧ (z.2 : ℝ) ≤ Y ^ 3 ∧
      ((z.1 : ℝ) ≤ Y ^ 2 ∨ (z.2 : ℝ) ≤ Y ^ 2)) :
    (T.card : ℝ) ≤ (1 + B) * Y ^ 5 := by
  have hsub : T ⊆ (Finset.Icc (1 : ℤ) (⌊Y ^ 2⌋₊ : ℤ) ×ˢ Finset.Icc (1 : ℤ) (⌊Y ^ 3⌋₊ : ℤ)) ∪
      (Finset.Icc (1 : ℤ) (⌊B * Y ^ 3⌋₊ : ℤ) ×ˢ Finset.Icc (1 : ℤ) (⌊Y ^ 2⌋₊ : ℤ)) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4, h5 | h5⟩ := hT z hz
    · exact Finset.mem_union_left _
        (Finset.mem_product.2 ⟨mem_positive_int_interval h1 h5, mem_positive_int_interval h2 h4⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.2 ⟨mem_positive_int_interval h1 h3, mem_positive_int_interval h2 h5⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product] at hc
  have hc' := (Nat.cast_le (α := ℝ)).2 hc
  push_cast at hc'
  have hYAux : 0 ≤ Y ^ 2 := by positivity
  have hYPowBound : 0 ≤ Y ^ 3 := by positivity
  calc (T.card : ℝ) ≤ _ := hc'
    _ ≤ Y ^ 2 * Y ^ 3 + B * Y ^ 3 * Y ^ 2 :=
        add_le_add
          (mul_le_mul (card_positive_int_interval_le hYAux) (card_positive_int_interval_le hYPowBound) (Nat.cast_nonneg _) hYAux)
          (mul_le_mul (card_positive_int_interval_le (by positivity)) (card_positive_int_interval_le hYAux)
            (Nat.cast_nonneg _) (by positivity))
    _ = (1 + B) * Y ^ 5 := by ring

lemma exists_support_exponent_ge_two {f : BinaryPolynomial2} {i : Fin 2} (h : 2 ≤ f.degreeOf i) :
    ∃ m ∈ f.support, 2 ≤ m i := by
  rw [MvPolynomial.degreeOf_eq_sup] at h
  exact (Finset.le_sup_iff (by decide)).1 h

lemma exists_support_degree_ge_three {f : BinaryPolynomial2} (h : 3 ≤ f.totalDegree) :
    ∃ m ∈ f.support, 3 ≤ m 0 + m 1 := by
  rw [MvPolynomial.totalDegree] at h
  obtain ⟨m, hm, h3⟩ := (Finset.le_sup_iff (by decide)).1 h
  refine ⟨m, hm, ?_⟩
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h3

lemma sq_le_of_monomial_bound {a b W : ℝ} {i j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hj : 2 ≤ j)
    (h : a ^ i * b ^ j ≤ W) : b ^ 2 ≤ W :=
  calc b ^ 2 ≤ b ^ j := pow_le_pow_right₀ hb hj
    _ ≤ a ^ i * b ^ j := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    _ ≤ W := h

lemma min_cube_le_of_monomial_bound {a b W : ℝ} {i j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hij : 3 ≤ i + j)
    (h : a ^ i * b ^ j ≤ W) : min a b ^ 3 ≤ W := by
  have ht : 1 ≤ min a b := le_min ha hb
  have hPos12 : 0 ≤ min a b := zero_le_one.trans ht
  calc min a b ^ 3 ≤ min a b ^ (i + j) := pow_le_pow_right₀ ht hij
    _ = min a b ^ i * min a b ^ j := pow_add _ _ _
    _ ≤ a ^ i * b ^ j := mul_le_mul (pow_le_pow_left₀ hPos12 (min_le_left _ _) _)
        (pow_le_pow_left₀ hPos12 (min_le_right _ _) _) (by positivity) (by positivity)
    _ ≤ W := h

lemma le_pow_of_pow_le_pow_mul {a Y : ℝ} {n k : ℕ} (ha : 0 ≤ a) (hY : 0 ≤ Y) (hn : n ≠ 0)
    (h : a ^ n ≤ Y ^ (k * n)) : a ≤ Y ^ k := by
  rw [pow_mul] at h
  exact (pow_le_pow_iff_left₀ ha (by positivity) hn).1 h

end MonomialDominatedLatticeCount

open MonomialDominatedLatticeCount in
theorem weighted_lattice_count : MonomialDominancePowerSaving := by
  intro f S hdom hpos hDegree hDegreeOne hCases
  obtain ⟨c, hc, hdom⟩ := hdom
  obtain ⟨m₁, hm₁, hMOneSpec⟩ := exists_support_exponent_ge_two hDegreeOne
  obtain ⟨m₃, hmThreeBound, hMThreeSpec⟩ := exists_support_degree_ge_three hDegree
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : ℤ × ℤ) (Y : ℝ), 0 ≤ Y → ((z.1 : ℚ), (z.2 : ℚ)) ∈ S →
      (z.2 : ℝ) ≤ Y ^ 3 → (∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ Y ^ 6) →
      (z.1 : ℝ) ≤ B * Y ^ 3 := by
    rcases hCases with h0 | ⟨A, hA⟩
    · obtain ⟨m₀, hm₀, hCompEq3⟩ := exists_support_exponent_ge_two h0
      refine ⟨1, zero_le_one, fun z Y hY hz _ hMon => ?_⟩
      obtain ⟨h1, h2⟩ := hpos _ hz
      dsimp only at h1 h2
      have hFirst : (1 : ℝ) ≤ z.1 := by exact_mod_cast (show (0 : ℤ) < z.1 by exact_mod_cast h1)
      have h2' : (1 : ℝ) ≤ z.2 := by exact_mod_cast (show (0 : ℤ) < z.2 by exact_mod_cast h2)
      have hsq := sq_le_of_monomial_bound h2' hFirst hCompEq3 ((mul_comm _ _).le.trans (hMon m₀ hm₀))
      rw [one_mul]
      exact le_pow_of_pow_le_pow_mul (by linarith) hY two_ne_zero hsq
    · refine ⟨|(A : ℝ)|, abs_nonneg _, fun z Y hY hz hz2 _ => ?_⟩
      have h := (Rat.cast_le (K := ℝ)).2 (hA _ hz)
      push_cast at h
      have h2 : (0 : ℝ) < z.2 := by
        have := (hpos _ hz).2
        dsimp only at this
        exact_mod_cast this
      calc (z.1 : ℝ) ≤ A * z.2 := h
        _ ≤ |(A : ℝ)| * z.2 := mul_le_mul_of_nonneg_right (le_abs_self _) h2.le
        _ ≤ |(A : ℝ)| * Y ^ 3 := mul_le_mul_of_nonneg_left hz2 (abs_nonneg _)
  set K : ℝ := max 1 (1 / (c : ℝ))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨1, 1 / 6, (1 + B) * K ^ (5 / 6 : ℝ), one_ne_zero, by norm_num, fun N hN T hT => ?_⟩
  have hNBound : 0 ≤ N := zero_le_one.trans hN
  have hKN : 0 ≤ K * N := by positivity
  set Y : ℝ := (K * N) ^ (1 / 6 : ℝ) with hYDef
  have hY : 0 ≤ Y := Real.rpow_nonneg hKN _
  have hYSix : Y ^ 6 = K * N := by
    rw [hYDef, ← Real.rpow_natCast, ← Real.rpow_mul hKN]
    norm_num
  have hYFiveLower : Y ^ 5 = K ^ (5 / 6 : ℝ) * N ^ (5 / 6 : ℝ) := by
    rw [hYDef, ← Real.rpow_natCast, ← Real.rpow_mul hKN, ← Real.mul_rpow (by positivity) hNBound]
    norm_num
  have hPoint4 : ∀ z ∈ T, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * Y ^ 3 ∧ (z.2 : ℝ) ≤ Y ^ 3 ∧
      ((z.1 : ℝ) ≤ Y ^ 2 ∨ (z.2 : ℝ) ≤ Y ^ 2) := by
    intro z hz
    obtain ⟨hzLeS, -, hZBound2⟩ := hT z hz
    obtain ⟨h1, h2⟩ := hpos _ hzLeS
    dsimp only at h1 h2
    have hWeightI : 1 ≤ z.1 := by exact_mod_cast (show (0 : ℤ) < z.1 by exact_mod_cast h1)
    have h2i : 1 ≤ z.2 := by exact_mod_cast (show (0 : ℤ) < z.2 by exact_mod_cast h2)
    have hFirst : (1 : ℝ) ≤ z.1 := by exact_mod_cast hWeightI
    have h2' : (1 : ℝ) ≤ z.2 := by exact_mod_cast h2i
    have hMon : ∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ Y ^ 6 := by
      intro m hm
      have h := (Rat.cast_le (K := ℝ)).2 (hdom _ hzLeS m hm)
      change _ ≤ ((|val f z| : ℚ) : ℝ) at h
      push_cast at h
      rw [abs_of_pos (by linarith : (0 : ℝ) < z.1), abs_of_pos (by linarith : (0 : ℝ) < z.2)] at h
      rw [hYSix]
      have hle : (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ N / c := by
        rw [le_div_iff₀ hc']
        linarith
      calc (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ N / c := hle
        _ = (1 / c) * N := by ring
        _ ≤ K * N := mul_le_mul_of_nonneg_right (le_max_right _ _) hNBound
    have hz2 : (z.2 : ℝ) ≤ Y ^ 3 :=
      le_pow_of_pow_le_pow_mul (by linarith) hY two_ne_zero
        (by simpa using sq_le_of_monomial_bound hFirst h2' hMOneSpec (hMon m₁ hm₁))
    have hMin2 : min (z.1 : ℝ) z.2 ≤ Y ^ 2 :=
      le_pow_of_pow_le_pow_mul (by positivity) hY three_ne_zero
        (by simpa using min_cube_le_of_monomial_bound hFirst h2' hMThreeSpec (hMon m₃ hmThreeBound))
    exact ⟨hWeightI, h2i, hB z Y hY hzLeS hz2 hMon, hz2, min_le_iff.1 hMin2⟩
  calc (T.card : ℝ) ≤ (1 + B) * Y ^ 5 := card_two_rectangles_le hB0 hY T hPoint4
    _ = (1 + B) * K ^ (5 / 6 : ℝ) * N ^ (1 - 1 / 6 : ℝ) := by
      rw [hYFiveLower]
      norm_num
      ring

end ArithmeticCore.Deduction2.BinaryValues2
