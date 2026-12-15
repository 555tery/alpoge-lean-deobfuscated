/- Reading edition
Combines bounds on two differential terms with directional valuation comparisons to derive
a dichotomy for their difference and find directions favoring opposite coordinate pairs.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace flat_approximation_frame_reduction


theorem rep {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, -secondaryOrder γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [size2, secondaryOrder]

theorem dim_coe_of_add_to_lex (r : ℝ) (n : ℤ) :
    size2 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [size2]

theorem valuation_order_coe_of_add_to_lex (r : ℝ) (n : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [secondaryOrder]

theorem coe_of_add_to_lex_lt_iff (r s : ℝ) (m n : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ m < n := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem dim_mul21 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x * y) = size2 x + size2 y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, dim_coe_of_add_to_lex]

theorem valuation_order_mul25 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, valuation_order_coe_of_add_to_lex]
  ring


section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem coordinate_sup_eq_max (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem coordinate_sup_swap_pairs (w : Valuation F Γ) (a : Fin 4 → F) : n746359 w (swapPairs3 a) = n746359 w a := by
  rw [coordinate_sup_eq_max, coordinate_sup_eq_max]; simp [swapPairs3, max_comm]

theorem first_pair_ratio_swap_pairs (w : Valuation F Γ) (a : Fin 4 → F) :
    e721402 w (swapPairs3 a) = max (w (a 2)) (w (a 3)) / n746359 w a := by
  rw [e721402, coordinate_sup_swap_pairs]; simp [swapPairs3]

theorem swap_pairs_swap_pairs3 (a : Fin 4 → F) : swapPairs3 (swapPairs3 a) = a := by
  funext i; fin_cases i <;> rfl

theorem valuation_two_le_one (w : Valuation F Γ) : w 2 ≤ 1 := by
  have : (2 : F) = 1 + 1 := by norm_num
  rw [this]; exact (Valuation.map_add w 1 1).trans (by simp)

theorem valuation_four_eq_two_sq (w : Valuation F Γ) : w 4 = w 2 ^ 2 := by
  rw [← map_pow]; norm_num

theorem valuation_four_le_one (w : Valuation F Γ) : w 4 ≤ 1 := by
  rw [valuation_four_eq_two_sq]; exact pow_le_one₀ zero_le (valuation_two_le_one w)

theorem coordinate_sup_ne_zero (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) : n746359 w a ≠ 0 := by
  rw [coordinate_sup_eq_max]; intro h0
  have : w (a 0) ≤ 0 := h0 ▸ le_max_of_le_left (le_max_left _ _)
  exact h 0 ((Valuation.zero_iff w).mp (le_antisymm this zero_le))

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem orient_pairs_false (a : Fin 4 → F) : homogeneous_vanish_of_generic false a = a := rfl
theorem orient_pairs_true (a : Fin 4 → F) : homogeneous_vanish_of_generic true a = swapPairs3 a := rfl

theorem coordinate_sup_orient_pairs (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    n746359 w (homogeneous_vanish_of_generic s a) = n746359 w a := by
  cases s
  · rfl
  · exact coordinate_sup_swap_pairs w a

theorem admissible_ratio_eq_min_pair_ratio (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (s : Bool)
    (hR : IsAdmissibleBlock D w δ (homogeneous_vanish_of_generic s a)) : e721402 w (homogeneous_vanish_of_generic s a) =
        pairMaxRatio w a := by
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (coordinate_sup_ne_zero w a ha)
  have hM : n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := coordinate_sup_eq_max w a
  have hem : e721402 w a = max (w (a 0)) (w (a 1)) / n746359 w a := rfl
  have hNorm4 := first_pair_ratio_swap_pairs w a
  have hFourK : pairMaxRatio w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / n746359 w a := rfl
  set p := max (w (a 0)) (w (a 1))
  set q := max (w (a 2)) (w (a 3))
  have hLabelBound : p ≤ n746359 w a := hM ▸ le_max_left _ _
  have hQ4 : q ≤ n746359 w a := hM ▸ le_max_right _ _
  cases s
  · rw [orient_pairs_false] at hR ⊢
    rw [hem, hFourK]; congr 1
    unfold IsAdmissibleBlock at hR
    split_ifs at hR with h
    · rw [hem, div_lt_one₀ hN] at h
      have : p < q := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      exact (min_eq_left this.le).symm
    · rw [hem, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [hNorm4, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm hLabelBound h, h1, min_self]
  · rw [orient_pairs_true] at hR ⊢
    rw [hNorm4, hFourK]; congr 1
    unfold IsAdmissibleBlock at hR
    split_ifs at hR with h
    · rw [hNorm4, div_lt_one₀ hN] at h
      have : q < p := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
      exact (min_eq_right this.le).symm
    · rw [hNorm4, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [swap_pairs_swap_pairs3, hem, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm hQ4 h, h1, min_self]

theorem unitB_eq_second_pair_difference (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    octicDifference a = a 2 ^ 8 - a 3 ^ 8 := by
  rw [octicDifference]; linear_combination heq

theorem normalized_unitB_orient_pairs (w : Valuation F Γ) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (s : Bool) : o097893 w (homogeneous_vanish_of_generic s a) = o097893 w a := by
  cases s
  · rfl
  · rw [orient_pairs_true, o097893, o097893, coordinate_sup_swap_pairs, unitB_eq_second_pair_difference a heq]; rfl

theorem pair_values_eq_of_controlled_approx (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : LocalConfiguration w a) :
    w (a 0) = w (a 1) ∧ w (a 2) = w (a 3) := by
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (coordinate_sup_ne_zero w a ha)
  have hEightLower : 0 < n746359 w a ^ 8 := pow_pos hN 8
  set m := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3)))
  have hb : w (octicDifference a) < m ^ 8 := by
    have h1 : o097893 w a < (m / n746359 w a) ^ 8 :=
      lt_of_lt_of_le hn (mul_le_of_le_one_left zero_le (valuation_four_le_one w))
    rw [o097893, div_pow] at h1
    exact (div_lt_div_iff_of_pos_right hEightLower).mp h1
  have key : ∀ x y : F, octicDifference a = x ^ 8 - y ^ 8 → m ≤ max (w x) (w y) → w x = w y := by
    intro x y hxy hm
    by_contra hNonzero
    have hSpecial2 : m ^ 8 ≤ max (w x) (w y) ^ 8 := pow_le_pow_left₀ zero_le hm 8
    rcases lt_or_gt_of_ne hNonzero with h | h
    · have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_right _ hMulLe33, map_pow] at hb
      rw [max_eq_right h.le] at hSpecial2; exact absurd (lt_of_lt_of_le hb hSpecial2) (lt_irrefl _)
    · have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow] at hb
      rw [max_eq_left h.le] at hSpecial2; exact absurd (lt_of_lt_of_le hb hSpecial2) (lt_irrefl _)
  exact ⟨key _ _ rfl (min_le_left _ _), key _ _ (unitB_eq_second_pair_difference a heq) (min_le_right _ _)⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem swap_pairs_apply (a : Fin 4 → F) (k : Fin 4) : swapPairs3 a k = a (![2, 3, 0, 1] k) := by
  fin_cases k <;> rfl

theorem minor_sup_swap_pairs_le (w : Valuation F Γ) (a : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 a) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := by
  apply Finset.sup_le
  rintro ⟨i, j⟩ -
  have : derivativeBracket D (swapPairs3 a) i j = derivativeBracket D a (![2, 3, 0, 1] i) (![2, 3, 0, 1] j) := by
    simp only [derivativeBracket, swap_pairs_apply]
  rw [this]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (_, _))

theorem normalized_minor_sup_orient_pairs (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    f670928 D w (homogeneous_vanish_of_generic s a) = f670928 D w a := by
  cases s
  · rfl
  · rw [orient_pairs_true, f670928, f670928, coordinate_sup_swap_pairs]
    congr 1
    apply le_antisymm (minor_sup_swap_pairs_le w a)
    have := minor_sup_swap_pairs_le (D := D) w (swapPairs3 a)
    rwa [swap_pairs_swap_pairs3] at this

theorem within_pair_minor_sup_orient_pairs (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    o153732 D w (homogeneous_vanish_of_generic s a) = o153732 D w a := by
  cases s
  · rfl
  · rw [orient_pairs_true, o153732, o153732, coordinate_sup_swap_pairs, max_comm]; rfl

theorem minor_le_normalized_bound_mul_sq (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    w (derivativeBracket D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  have hN : 0 < n746359 w a ^ 2 := pow_pos (zero_lt_iff.mpr (coordinate_sup_ne_zero w a ha)) 2
  rw [f670928, div_mul_cancel₀ _ hN.ne']
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem lambda_term_sq_eq_ratio_formula (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y = a 1 * a 3) :
    scaledLambdaSquare D a ^ 2 =
      (derivativeBracket D a 3 1 / y ^ 2) ^ 4 * (octicDifference a / y ^ 8) ^ 2 / ((x / y) ^ 4 * (4 * (x / y) ^ 8)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : scaledLambdaSquare D a = derivativeBracket D a 3 1 ^ 2 * octicDifference a / (2 * (a 1 * a 3) ^ 6) := by
    simp only [scaledLambdaSquare, lam]; field_simp
  rw [e, ← hxy]; field_simp; ring

theorem lambda_term_le_of_controlled (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hSolution : NondegenerateSolution D a)
    (hz : AdmissiblePairBounds D w δ a X) (hn : LocalConfiguration w a) (h2 : (2 : F) ≠ 0) : w (scaledLambdaSquare D a) ≤ X := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have ha := hSolution.ne
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (coordinate_sup_ne_zero w a ha)
  obtain ⟨hPair2, h23⟩ := pair_values_eq_of_controlled_approx w a ha hSolution.eq hn
  have hem := admissible_ratio_eq_min_pair_ratio w δ a ha s hR
  have hpos : p531163 D w (homogeneous_vanish_of_generic s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [p531163, hem, normalized_unitB_orient_pairs w a hSolution.eq, normalized_minor_sup_orient_pairs] at hpos
  rw [max_eq_right hn.le] at hpos
  have hnA : n746359 w a = max (w (a 1)) (w (a 3)) := by rw [coordinate_sup_eq_max, hPair2, h23, max_self, max_self]
  have hFourK : pairMaxRatio w a = min (w (a 1)) (w (a 3)) / n746359 w a := by
    rw [pairMaxRatio, hPair2, h23, max_self, max_self]
  have hep : w (derivativeBracket D a 3 1) / n746359 w a ^ 2 ≤ f670928 D w a := by
    rw [div_le_iff₀ (pow_pos hN 2)]; exact minor_le_normalized_bound_mul_sq w a ha 3 1
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 1)
  have hPowBound : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 3)
  have hDegScaleNe : 0 < pairMaxRatio w a := by
    rw [hFourK]; apply div_pos _ hN
    rcases min_choice (w (a 1)) (w (a 3)) with h | h <;> rw [h] <;> exact zero_lt_iff.mpr ‹_›
  have hden : 0 < pairMaxRatio w a ^ 4 * (w 4 * pairMaxRatio w a ^ 8) := by
    have : (0 : Γ) < w 4 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2))
    exact mul_pos (pow_pos hDegScaleNe 4) (mul_pos this (pow_pos hDegScaleNe 8))
  suffices h : w (scaledLambdaSquare D a) ^ 2 ≤ X ^ 2 from
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine le_trans ?_ hpos
  calc w (scaledLambdaSquare D a) ^ 2
      = (w (derivativeBracket D a 3 1) / n746359 w a ^ 2) ^ 4 * o097893 w a ^ 2 / (pairMaxRatio w a ^ 4 *
          (w 4 * pairMaxRatio w a ^ 8)) := by
        rw [o097893, hFourK, hnA]
        rcases le_total (w (a 1)) (w (a 3)) with h | h
        · rw [min_eq_left h, max_eq_right h, ← map_pow,
            lambda_term_sq_eq_ratio_formula a ha (a 1) (a 3) (ha 1) (ha 3) rfl]
          simp only [map_div₀, map_mul, map_pow]
        · rw [min_eq_right h, max_eq_left h, ← map_pow,
            lambda_term_sq_eq_ratio_formula a ha (a 3) (a 1) (ha 3) (ha 1) (mul_comm _ _)]
          simp only [map_div₀, map_mul, map_pow]
    _ ≤ f670928 D w a ^ 4 * o097893 w a ^ 2 / (pairMaxRatio w a ^ 4 * (w 4 * pairMaxRatio w a ^ 8)) := by
        rw [div_le_div_iff_of_pos_right hden]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hep 4) le_rfl
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

def scaledFirstPairMinor (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 0 ^ 7 * derivativeBracket D a 1 0 / a 1) / (2 * a 1 ^ 4 * a 3 ^ 4)
def scaledSecondPairMinor (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 2 ^ 7 * derivativeBracket D a 3 2 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)

theorem deriv_octic_relation (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hMulLe33 : (8 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  apply mul_left_cancel₀ hMulLe33
  norm_num at h
  linear_combination h

theorem lambda_term_eq_pair_difference (a : Fin 4 → F) (hSolution : NondegenerateSolution D a) (hMulLe33 :
    (8 : F) ≠ 0) : scaledLambdaSquare D a = scaledSecondPairMinor D a - scaledFirstPairMinor D a := by
  have h1 := hSolution.ne 1
  have h3 := hSolution.ne 3
  have hd := deriv_octic_relation (D := D) a hSolution.eq hMulLe33
  have hPolyBound4 : a 1 * a 2 ^ 7 * derivativeBracket D a 3 2 - a 0 ^ 7 * a 3 * derivativeBracket D a 1 0 =
      derivativeBracket D a 3 1 * octicDifference a := by
    simp only [derivativeBracket, octicDifference]
    linear_combination (-(a 1 * a 3)) * hd + (a 1 * D (a 3)) * hSolution.eq
  have hAux : a 2 ^ 7 * derivativeBracket D a 3 2 / a 3 - a 0 ^ 7 * derivativeBracket D a 1 0 / a 1 = lam D a * octicDifference a := by
    rw [lam]; field_simp
    linear_combination hPolyBound4
  simp only [scaledLambdaSquare, scaledFirstPairMinor, scaledSecondPairMinor]
  rw [← sub_div, ← mul_sub, hAux]; ring
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_two_pos2 (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) : 0 < w 2 :=
  zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)

theorem normalized_minor_mul_le (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) (i j : Fin 4) (g : F)
    (hg : w g ≤ max (w (derivativeBracket D a 0 1)) (w (derivativeBracket D a 2 3))) :
    w (derivativeBracket D a i j) * w g / (w 2 * n746359 w a ^ 4) ≤ X := by
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (coordinate_sup_ne_zero w a ha)
  have hN2 : 0 < n746359 w a ^ 2 := pow_pos hN 2
  rw [div_le_iff₀ (mul_pos (valuation_two_pos2 w h2) (pow_pos hN 4))]
  have hg' : w g ≤ o153732 D w a * n746359 w a ^ 2 := by
    rw [o153732, div_mul_cancel₀ _ hN2.ne']; exact hg
  calc w (derivativeBracket D a i j) * w g ≤ (f670928 D w a * n746359 w a ^ 2) * (o153732 D w a * n746359 w a ^ 2) :=
        mul_le_mul' (minor_le_normalized_bound_mul_sq w a ha i j) hg'
    _ = (o153732 D w a * f670928 D w a) * n746359 w a ^ 4 := by
        rw [show n746359 w a ^ 4 = n746359 w a ^ 2 * n746359 w a ^ 2 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]
    _ ≤ (w 2 * X) * n746359 w a ^ 4 := mul_le_mul' hnn le_rfl
    _ = X * (w 2 * n746359 w a ^ 4) := by simp only [mul_comm, mul_left_comm]

theorem first_term_le_scaled_bound (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) (hPair2 : w (a 0) = w (a 1)) (hnA : n746359 w a = w (a 3)) :
    w (scaledFirstPairMinor D a) ≤ X * (w (a 1) / w (a 3)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : scaledFirstPairMinor D a = derivativeBracket D a 3 1 * derivativeBracket D a 1 0 / (2 * a 3 ^ 4) *
      (a 1 / a 3) * (a 0 / a 1) ^ 7 := by
    simp only [scaledFirstPairMinor, lam]; field_simp
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr h1
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 0), hPair2, div_self hw1, one_pow, mul_one,
    map_div₀ w (a 1) (a 3)]
  apply mul_le_mul' _ le_rfl
  have := normalized_minor_mul_le w a ha X h2 hnn 3 1 (derivativeBracket D a 1 0) (by
    rw [show derivativeBracket D a 1 0 = -derivativeBracket D a 0 1 by simp only [derivativeBracket]; ring, Valuation.map_neg]
    exact le_max_left _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem second_term_le_scaled_bound (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) (h23 : w (a 2) = w (a 3)) (hnA : n746359 w a = w (a 1)) :
    w (scaledSecondPairMinor D a) ≤ X * (w (a 3) / w (a 1)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : scaledSecondPairMinor D a = derivativeBracket D a 3 1 * derivativeBracket D a 3 2 / (2 * a 1 ^ 4) *
      (a 3 / a 1) * (a 2 / a 3) ^ 7 := by
    simp only [scaledSecondPairMinor, lam]; field_simp
  have hPowBound : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 2), h23, div_self hPowBound, one_pow, mul_one,
    map_div₀ w (a 3) (a 1)]
  apply mul_le_mul' _ le_rfl
  have := normalized_minor_mul_le w a ha X h2 hnn 3 1 (derivativeBracket D a 3 2) (by
    rw [show derivativeBracket D a 3 2 = -derivativeBracket D a 2 3 by simp only [derivativeBracket]; ring, Valuation.map_neg]
    exact le_max_right _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem pair_term_bounds_of_controlled (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (hSolution : NondegenerateSolution D a) (h2 : (2 : F) ≠ 0) (hMulLe33 : (8 : F) ≠ 0) (hz :
        AdmissiblePairBounds D w δ a X) (hn : LocalConfiguration w a)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) :
    w (scaledFirstPairMinor D a) ≤ X ∧ w (scaledSecondPairMinor D a) ≤ X ∧ (w (a 1) < w (a 3) → w (scaledFirstPairMinor D a) < X) ∧
      (w (a 3) < w (a 1) → w (scaledSecondPairMinor D a) < X) := by
  have ha := hSolution.ne
  obtain ⟨hPair2, h23⟩ := pair_values_eq_of_controlled_approx w a ha hSolution.eq hn
  have hE := lambda_term_le_of_controlled w δ a X hSolution hz hn h2
  have he := lambda_term_eq_pair_difference a hSolution hMulLe33
  have hXZero : 0 < X := zero_lt_iff.mpr hX
  have hw1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  have hPowBound : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  have hnA : n746359 w a = max (w (a 1)) (w (a 3)) := by rw [coordinate_sup_eq_max, hPair2, h23, max_self, max_self]
  rcases le_total (w (a 1)) (w (a 3)) with h | h
  · have hA := first_term_le_scaled_bound w a ha X h2 hnn hPair2 (by rw [hnA, max_eq_right h])
    have hA' : w (scaledFirstPairMinor D a) ≤ X :=
      hA.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hPowBound).mpr h))
    have hB : w (scaledSecondPairMinor D a) ≤ X := by
      rw [show scaledSecondPairMinor D a = scaledLambdaSquare D a + scaledFirstPairMinor D a by rw [he]; ring]
      exact (Valuation.map_add w _ _).trans (max_le hE hA')
    refine ⟨hA', hB, fun hl => ?_, fun hl => absurd h (not_le.mpr hl)⟩
    exact lt_of_le_of_lt hA (mul_lt_of_lt_one_right hXZero ((div_lt_one₀ hPowBound).mpr hl))
  · have hB := second_term_le_scaled_bound w a ha X h2 hnn h23 (by rw [hnA, max_eq_left h])
    have hB' : w (scaledSecondPairMinor D a) ≤ X :=
      hB.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hw1).mpr h))
    have hA : w (scaledFirstPairMinor D a) ≤ X := by
      rw [show scaledFirstPairMinor D a = scaledSecondPairMinor D a - scaledLambdaSquare D a by rw [he]; ring]
      exact (Valuation.map_sub w _ _).trans (max_le hB' hE)
    refine ⟨hA, hB', fun hl => absurd h (not_le.mpr hl), fun hl => ?_⟩
    exact lt_of_le_of_lt hB (mul_lt_of_lt_one_right hXZero ((div_lt_one₀ hw1).mpr hl))

theorem minor_product_le_of_small_bound (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hSolution : NondegenerateSolution D a)
    (hz : AdmissiblePairBounds D w δ a X) (hX : X ≤ w 2 * (pairMaxRatio w a * f670928 D w a) ^ 2) :
    o153732 D w a * f670928 D w a ≤ w 2 * X := by
  obtain ⟨s, hR, hz2, hN⟩ := hz
  have hem := admissible_ratio_eq_min_pair_ratio w δ a hSolution.ne s hR
  rw [secondaryBound, if_pos, within_pair_minor_sup_orient_pairs, normalized_minor_sup_orient_pairs] at hN
  · exact hN
  · rw [hz2, hem, normalized_minor_sup_orient_pairs]; exact pow_le_pow_left₀ zero_le hX 2
end

theorem dim_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  induction n with
  | zero => simp [size2]; rfl
  | succ n ih => rw [pow_succ, dim_mul21 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem valuation_order_pow15 {x : Γ} (hx : x ≠ 0) (n : ℕ) : secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero => simp [secondaryOrder]; rfl
  | succ n ih => rw [pow_succ, valuation_order_mul25 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem dim_div12 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x / y) = size2 x - size2 y := by
  have := dim_mul21 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at this; linarith

theorem dim_one16 : size2 (1 : Γ) = 0 := by simp [size2]; rfl

theorem lt_of_dim_lt2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : size2 x < size2 y) : x < y := by
  rw [rep hx, rep hy, coe_of_add_to_lex_lt_iff]; exact Or.inl h

theorem dim_lt_of_lt_of_valuation_order_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) (reduction_main2 :
    secondaryOrder x = secondaryOrder y) :
    size2 x < size2 y := by
  rw [rep hx, rep hy, coe_of_add_to_lex_lt_iff, reduction_main2] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

theorem order_nonneg_of_le_same_dim {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) (hl : size2 x = size2 y)
    (reduction_main2 : secondaryOrder y = 0) : 0 ≤ secondaryOrder x := by
  by_contra hc
  apply absurd h (not_le.mpr _)
  rw [rep hx, rep hy, coe_of_add_to_lex_lt_iff, hl, reduction_main2]
  exact Or.inr ⟨rfl, by omega⟩

theorem eq_of_dim_eq_of_valuation_order_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : size2 x = size2 y) (h2 :
    secondaryOrder x = secondaryOrder y) :
    x = y := by
  rw [rep hx, rep hy, h1, h2]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem direction_lt_of_base_lt6 (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hgh :
    S.projectedUnitValuation g < S.projectedUnitValuation h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgh; exact absurd hgh (not_lt.mpr zero_le)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hh)
  have hGValNe := (Valuation.ne_zero_iff S.projectedUnitValuation).mpr hg
  have hHValNe := (Valuation.ne_zero_iff S.projectedUnitValuation).mpr hh
  have l := dim_lt_of_lt_of_valuation_order_eq hGValNe hHValNe hgh (by rw [S.real2, S.real2])
  rw [← S.size d, ← S.size d] at l
  exact lt_of_dim_lt2 ((Valuation.ne_zero_iff _).mpr hg) ((Valuation.ne_zero_iff _).mpr hh) l

theorem all_directions_eq_of_base_eq (S : DirectionalValuationSystem 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0)
    (reduction_main2 : secondaryOrder X = 0)
    (h0 : S.projectedUnitValuation g = X) (hd : ∀ d, S.w d g ≤ X) : ∀ d, S.w d g = X := by
  have hg : g ≠ 0 := by intro h; rw [h, map_zero] at h0; exact hX h0.symm
  have nd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  have hl : ∀ d, size2 (S.w d g) = size2 X := fun d => by rw [S.size d, h0]
  have hnn : ∀ d, 0 ≤ secondaryOrder (S.w d g) := fun d => order_nonneg_of_le_same_dim (nd d) hX (hd d) (hl d) reduction_main2
  intro d
  have hle := single_le_finsum d (S.fin g) hnn
  rw [S.sum g] at hle
  exact eq_of_dim_eq_of_valuation_order_eq (nd d) hX (hl d) (by rw [reduction_main2]; exact le_antisymm hle (hnn d))

theorem base_lt_of_direction_lt (S : DirectionalValuationSystem 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0)
    (reduction_main2 : secondaryOrder X = 0)
    (h0 : S.projectedUnitValuation g ≤ X) (hd : ∀ d, S.w d g ≤ X) (d1 : S.Dir) (h1 : S.w d1 g < X) : S.projectedUnitValuation g < X := by
  by_contra hc
  have := all_directions_eq_of_base_eq S g X hX reduction_main2 (le_antisymm h0 (not_lt.mp hc)) hd d1
  exact absurd h1 (by rw [this]; exact lt_irrefl _)
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem unitB_lt_four_mul_min_pair_max_pow (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (hn : LocalConfiguration w a) :
    w (octicDifference a) < w 4 * min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ^ 8 := by
  have hEightLower : 0 < n746359 w a ^ 8 := pow_pos (zero_lt_iff.mpr (coordinate_sup_ne_zero w a ha)) 8
  have h := hn
  rw [LocalConfiguration, o097893, pairMaxRatio, div_pow, ← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right hEightLower).mp h

theorem unitB_lt_four_mul_coordinate_pows (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : LocalConfiguration w a) :
    w (octicDifference a) < w (4 * a 1 ^ 8) ∧ w (octicDifference a) < w (4 * a 3 ^ 8) := by
  obtain ⟨hPair2, h23⟩ := pair_values_eq_of_controlled_approx w a ha heq hn
  have h := unitB_lt_four_mul_min_pair_max_pow w a ha hn
  rw [hPair2, h23, max_self, max_self] at h
  rw [map_mul, map_pow, map_mul, map_pow]
  exact ⟨h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_left _ _) 8)),
    h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_right _ _) 8))⟩

theorem controlled_of_unitB_bounds (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (h1 : w (octicDifference a) < w (4 * a 1 ^ 8)) (h3 : w (octicDifference a) < w (4 * a 3 ^ 8)) : LocalConfiguration w a := by
  have hEightLower : 0 < n746359 w a ^ 8 := pow_pos (zero_lt_iff.mpr (coordinate_sup_ne_zero w a ha)) 8
  rw [LocalConfiguration, o097893, pairMaxRatio, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right hEightLower]
  rw [map_mul, map_pow] at h1 h3
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;> rw [h]
  · exact h1.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))
  · exact h3.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))

theorem controlled_direction_of_base (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : LocalConfiguration S.projectedUnitValuation a) :
        LocalConfiguration (S.w d) a := by
  obtain ⟨h1, h3⟩ := unitB_lt_four_mul_coordinate_pows S.projectedUnitValuation a ha heq hn
  exact controlled_of_unitB_bounds (S.w d) a ha (direction_lt_of_base_lt6 S d h1) (direction_lt_of_base_lt6 S d h3)

theorem controlled_of_small_bound_unit_ratio (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hSolution :
    NondegenerateSolution D a)
    (hz : AdmissiblePairBounds D w δ a X) (hFourK : pairMaxRatio w a = 1) (hX : X < w 2 * f670928 D w a ^ 2) :
        LocalConfiguration w a := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have hem := admissible_ratio_eq_min_pair_ratio w δ a hSolution.ne s hR
  have hpos : p531163 D w (homogeneous_vanish_of_generic s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [p531163, hem, hFourK, normalized_unitB_orient_pairs w a hSolution.eq, normalized_minor_sup_orient_pairs,
      one_pow, one_pow, mul_one, one_mul] at hpos
  by_contra hn
  rw [LocalConfiguration, hFourK, one_pow, mul_one, not_lt] at hn
  rw [max_eq_left hn] at hpos
  have hnb : o097893 w a ≠ 0 := by
    rw [o097893]; apply div_ne_zero
    · rw [Valuation.ne_zero_iff, octicDifference]; exact sub_ne_zero.mpr hSolution.off.1
    · exact pow_ne_zero _ (coordinate_sup_ne_zero w a hSolution.ne)
  rw [pow_two (o097893 w a), ← mul_assoc, mul_div_cancel_right₀ _ hnb] at hpos
  have h1 : (w 2 * f670928 D w a ^ 2) ^ 2 ≤ X ^ 2 := by
    rw [mul_pow, ← valuation_four_eq_two_sq, ← pow_mul, mul_comm]
    exact (mul_le_mul' le_rfl hn).trans hpos
  exact absurd h1 (not_le.mpr (pow_lt_pow_left₀ hX zero_le two_ne_zero))

theorem base_normalized_minor_sup_order_zero (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 →
    F) : secondaryOrder (f670928 D S.projectedUnitValuation a) = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.projectedUnitValuation (a i))
  rw [f670928, hq, n746359, hi, ← map_pow, ← map_div₀]
  exact S.real2 _

theorem direction_pair_ratio_dim_zero_ne_zero (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : LocalConfiguration S.projectedUnitValuation a) (hFourK :
        pairMaxRatio S.projectedUnitValuation a = 1) :
    size2 (pairMaxRatio (S.w d) a) = 0 ∧ pairMaxRatio (S.w d) a ≠ 0 := by
  obtain ⟨hPair2, h23⟩ := pair_values_eq_of_controlled_approx S.projectedUnitValuation a ha heq hn
  obtain ⟨hEntry01, hPP23Eq⟩ := pair_values_eq_of_controlled_approx (S.w d) a ha heq (controlled_direction_of_base S d a ha heq hn)
  have hN := coordinate_sup_ne_zero S.projectedUnitValuation a ha
  have h13 : S.projectedUnitValuation (a 1) = S.projectedUnitValuation (a 3) := by
    rw [pairMaxRatio, div_eq_one_iff_eq hN, coordinate_sup_eq_max, hPair2, h23, max_self, max_self] at hFourK
    exact le_antisymm ((le_max_left _ _).trans (hFourK ▸ min_le_right _ _))
      ((le_max_right _ _).trans (hFourK ▸ min_le_left _ _))
  have n1 : S.w d (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have sampleDegrees : S.w d (a 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 3)
  have hDimEq13_2 : size2 (S.w d (a 1)) = size2 (S.w d (a 3)) := by rw [S.size, S.size, h13]
  have hSwapAux : pairMaxRatio (S.w d) a = min (S.w d (a 1)) (S.w d (a 3)) / max (S.w d (a 1)) (S.w d (a 3)) := by
    rw [pairMaxRatio, coordinate_sup_eq_max, hEntry01, hPP23Eq, max_self, max_self]
  have hMin2 : size2 (min (S.w d (a 1)) (S.w d (a 3))) = size2 (S.w d (a 1)) := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact hDimEq13_2.symm
  have hmax : size2 (max (S.w d (a 1)) (S.w d (a 3))) = size2 (S.w d (a 1)) := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact hDimEq13_2.symm
  have combinedGeneratorSystem : min (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  have hMax2 : max (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  rw [hSwapAux]
  exact ⟨by rw [dim_div12 combinedGeneratorSystem hMax2, hMin2, hmax, sub_self], div_ne_zero combinedGeneratorSystem hMax2⟩

theorem direction_scaled_square_lower_bound (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (X L : Γ) (hXZero : X ≠ 0) (reduction_main2 : secondaryOrder X = 0)
    (hn : LocalConfiguration S.projectedUnitValuation a) (hFourK : pairMaxRatio S.projectedUnitValuation a =
        1) (hLBound : pairNormalizedMinorBound D S.projectedUnitValuation a = L)
    (hLocal : pairNormalizedMinorBound D (S.w d) a = L) (hLeftAux : X < S.projectedUnitValuation 2 * L ^ 2) (h2 : (2 : F) ≠ 0) :
    X ≤ S.w d 2 * (pairMaxRatio (S.w d) a * f670928 D (S.w d) a) ^ 2 := by
  obtain ⟨hl, hs0⟩ := direction_pair_ratio_dim_zero_ne_zero S d a ha heq hn hFourK
  have hep : f670928 D (S.w d) a = L * pairMaxRatio (S.w d) a := by
    rw [← hLocal, pairNormalizedMinorBound, div_mul_cancel₀ _ hs0]
  have hL : L ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero, mul_zero] at hLeftAux; exact absurd hLeftAux (not_lt.mpr zero_le)
  have hOrderZero7 : secondaryOrder L = 0 := by rw [← hLBound, pairNormalizedMinorBound, hFourK, div_one,
      base_normalized_minor_sup_order_zero]
  have hTwoNe4 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hTwoBaseNe : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero _ hL
  apply le_of_lt
  rw [hep]
  have hA : pairMaxRatio (S.w d) a * (L * pairMaxRatio (S.w d) a) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero hL hs0)
  apply lt_of_dim_lt2 hXZero (mul_ne_zero hTwoNe4 (pow_ne_zero _ hA))
  have h1 := dim_lt_of_lt_of_valuation_order_eq hXZero (mul_ne_zero hTwoBaseNe hL2) hLeftAux
    (by rw [reduction_main2, valuation_order_mul25 hTwoBaseNe hL2, valuation_order_pow15 hL, hOrderZero7, S.real2]; simp)
  rw [dim_mul21 hTwoBaseNe hL2, dim_pow hL] at h1
  rw [dim_mul21 hTwoNe4 (pow_ne_zero _ hA), dim_pow hA, dim_mul21 hs0 (mul_ne_zero hL hs0), dim_mul21 hL hs0, hl,
    S.size]
  linarith

theorem mul_congr_mod_valuation_lt_one (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (he : w e ≤ 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x * y - c * e) < 1 := by
  have : x * y - c * e = x * (y - e) + e * (x - c) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hx, one_mul]; exact h2
  · rw [map_mul]
    calc w e * w (x - c) ≤ 1 * w (x - c) := mul_le_mul' he le_rfl
      _ < 1 := by rw [one_mul]; exact h1

theorem div_congr_mod_valuation_lt_one (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (hy : w y = 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x / y - c / e) < 1 := by
  have he : w e = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := y) (y := e)
      (by rw [Valuation.map_sub_swap, hy]; exact h2), hy]
  have hc : w c = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := x) (y := c)
      (by rw [Valuation.map_sub_swap, hx]; exact h1), hx]
  have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have he0 : e ≠ 0 := by intro h; rw [h, map_zero] at he; exact zero_ne_one he
  have : x / y - c / e = (e * (x - c) - c * (y - e)) / (y * e) := by field_simp; ring
  rw [this, map_div₀, map_mul, hy, he, mul_one, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (by rw [map_mul, he, one_mul]; exact h1) (by rw [map_mul, hc, one_mul]; exact h2))

theorem exists_opposite_pair_directions (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hSolution :
    NondegenerateSolution D a) (hn : LocalConfiguration S.projectedUnitValuation a)
    (hFourK : pairMaxRatio S.projectedUnitValuation a = 1) (hUnfold : HasNonconstantReduction S a) :
    (∃ d, S.w d (a 1) < S.w d (a 3)) ∧ ∃ d, S.w d (a 3) < S.w d (a 1) := by
  have ha := hSolution.ne
  have heq := hSolution.eq
  obtain ⟨hPair2, h23⟩ := pair_values_eq_of_controlled_approx S.projectedUnitValuation a ha heq hn
  have hN := coordinate_sup_ne_zero S.projectedUnitValuation a ha
  have h13 : S.projectedUnitValuation (a 1) = S.projectedUnitValuation (a 3) := by
    rw [pairMaxRatio, div_eq_one_iff_eq hN, coordinate_sup_eq_max, hPair2, h23, max_self, max_self] at hFourK
    exact le_antisymm ((le_max_left _ _).trans (hFourK ▸ min_le_right _ _))
      ((le_max_right _ _).trans (hFourK ▸ min_le_left _ _))
  have imported_bound_spec : ∀ k, S.projectedUnitValuation (a k) = S.projectedUnitValuation (a 1) := by
    intro k; fin_cases k
    · exact hPair2
    · rfl
    · exact h23.trans h13.symm
    · exact h13.symm
  have n1 : S.projectedUnitValuation (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have one : ∀ i j, S.projectedUnitValuation (a i / a j) = 1 := by
    intro i j; rw [map_div₀, imported_bound_spec i, imported_bound_spec j, div_self n1]
  have pos : ∀ (d : S.Dir) k, 0 < S.w d (a k) :=
    fun d k => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (ha k))
  have reg : ∀ i j, (∀ d, S.w d (a i) = S.w d (a j)) →
      ∃ c : K, S.projectedUnitValuation (a i / a j - algebraMap K F c) < 1 := by
    intro i j h
    exact S.regular _ fun d => by rw [map_div₀, h d, div_self (pos d j).ne']
  obtain ⟨c0, hrZeroCond⟩ := reg 0 1 fun d => (pair_values_eq_of_controlled_approx _ a ha heq
      (controlled_direction_of_base S d a ha heq hn)).1
  obtain ⟨c2, r2⟩ := reg 2 3 fun d => (pair_values_eq_of_controlled_approx _ a ha heq (controlled_direction_of_base S d a ha heq hn)).2
  have key : (∃ c : K, S.projectedUnitValuation (a 3 / a 1 - algebraMap K F c) < 1) → False := by
    rintro ⟨finiteness_branch_of_auxiliary_results, hImageEq2⟩
    have hMul7 : S.projectedUnitValuation (algebraMap K F finiteness_branch_of_auxiliary_results) ≤ 1 := by
      rw [Valuation.map_eq_of_sub_lt S.projectedUnitValuation (x := a 3 / a 1) (y :=
          algebraMap K F finiteness_branch_of_auxiliary_results)
        (by rw [Valuation.map_sub_swap, one]; exact hImageEq2), one]
    have happ : ∀ k, ∃ c : K, S.projectedUnitValuation (a k / a 1 - algebraMap K F c) < 1 := by
      intro k; fin_cases k
      · exact ⟨c0, hrZeroCond⟩
      · refine ⟨1, ?_⟩
        simp only [Fin.mk_one, Fin.isValue, map_one]
        rw [div_self (ha 1), sub_self, map_zero]; exact zero_lt_one
      · refine ⟨c2 * finiteness_branch_of_auxiliary_results, ?_⟩
        have : a 2 / a 1 = a 2 / a 3 * (a 3 / a 1) := by field_simp [ha 1, ha 3]
        simp only [Fin.reduceFinMk, Fin.isValue]
        rw [this, map_mul]
        exact mul_congr_mod_valuation_lt_one S.projectedUnitValuation (one 2 3) hMul7 r2 hImageEq2
      · exact ⟨finiteness_branch_of_auxiliary_results, hImageEq2⟩
    obtain ⟨i, j, -, hj⟩ := hUnfold
    obtain ⟨ci, hci⟩ := happ i
    obtain ⟨powAct, hcj⟩ := happ j
    apply hj (powAct / ci)
    have : a j / a i = a j / a 1 / (a i / a 1) := by field_simp [ha 1, ha i]
    rw [this, map_div₀]
    exact div_congr_mod_valuation_lt_one S.projectedUnitValuation (one j 1) (one i 1) hcj hci
  constructor
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    apply key
    exact S.regular _ fun d => by rw [map_div₀]; exact (div_le_one₀ (pos d 1)).mpr (hno d)
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀]; exact (div_le_one₀ (pos d 3)).mpr (hno d)
    apply key
    refine ⟨1 / c, ?_⟩
    rw [show a 3 / a 1 = 1 / (a 1 / a 3) by field_simp [ha 1, ha 3], map_div₀, map_one]
    exact div_congr_mod_valuation_lt_one S.projectedUnitValuation (map_one _) (one 1 3) (by rw [sub_self, map_zero]; exact zero_lt_one) hc
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem first_pair_ratio_lt_of_coord_lt (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : LocalConfiguration w a) (h : w (a 1) < w (a 3)) :
    e721402 w a < 1 := by
  obtain ⟨hPair2, h23⟩ := pair_values_eq_of_controlled_approx w a ha heq hn
  have h3 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  rw [e721402, coordinate_sup_eq_max, hPair2, h23, max_self, max_self, max_eq_right h.le, div_lt_one₀ h3]
  exact h

theorem swapped_pair_ratio_lt_of_coord_lt (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : LocalConfiguration w a) (h : w (a 3) < w (a 1)) :
    e721402 w (swapPairs3 a) < 1 := by
  obtain ⟨hPair2, h23⟩ := pair_values_eq_of_controlled_approx w a ha heq hn
  have h1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  rw [first_pair_ratio_swap_pairs, coordinate_sup_eq_max, hPair2, h23, max_self, max_self, max_eq_left h.le, div_lt_one₀ h1]
  exact h
end
end flat_approximation_frame_reduction

theorem flat_approximation_frame_reduction : Hypotheses2 FlatApproximationBounds := by
  unfold Hypotheses2 FlatApproximationBounds ForAllDyadicData
  intro _ _ _ K F _ _ _ _ _ D S a z X _ hSolution L hFlat3 hst
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hMulLe33 : (8 : F) ≠ 0 := by norm_num
  obtain ⟨hXZero, reduction_main2, hF0, hDiff⟩ := hFlat3
  obtain ⟨hLBound, hLocal, -⟩ := hst
  have ha := hSolution.ne
  have heq := hSolution.eq
  refine ⟨fun hn => ?_, fun hLeftAux hFourK => ?_⟩
  · have hnd := fun d => flat_approximation_frame_reduction.controlled_direction_of_base S d a ha heq hn
    have hNonneg6 := flat_approximation_frame_reduction.lambda_term_le_of_controlled S.projectedUnitValuation
        S.δ0 a X hSolution hF0.1 hn h2
    by_cases hlt : S.projectedUnitValuation (scaledLambdaSquare D a) < X
    · exact Or.inl hlt
    · exact Or.inr (flat_approximation_frame_reduction.all_directions_eq_of_base_eq S _ X hXZero reduction_main2
        (le_antisymm hNonneg6 (not_lt.mp hlt))
        fun d => flat_approximation_frame_reduction.lambda_term_le_of_controlled (S.w d) (S.δ d) a X hSolution (hDiff d).1 (hnd d) h2)
  · have hPos10 : pairNormalizedMinorBound D S.projectedUnitValuation a =
      f670928 D S.projectedUnitValuation a := by rw [pairNormalizedMinorBound, hFourK, div_one]
    have hn : LocalConfiguration S.projectedUnitValuation a :=
        flat_approximation_frame_reduction.controlled_of_small_bound_unit_ratio                    S.projectedUnitValuation
        S.δ0 a X hSolution hF0.1 hFourK
      (by rw [← hPos10, hLBound]; exact hLeftAux)
    refine ⟨hn, fun hUnfold => ?_⟩
    obtain ⟨⟨d1, hBasicBound⟩, ⟨d2, hDistLe5⟩⟩ := flat_approximation_frame_reduction.exists_opposite_pair_directions            S a hSolution hn hFourK hUnfold
    have hnd := fun d => flat_approximation_frame_reduction.controlled_direction_of_base S d a                          ha heq hn
    have prodB := flat_approximation_frame_reduction.pair_term_bounds_of_controlled S.projectedUnitValuation
        S.δ0 a X                  hXZero hSolution h2 hMulLe33 hF0.1 hn
      (flat_approximation_frame_reduction.minor_product_le_of_small_bound S.projectedUnitValuation S.δ0 a X hSolution hF0.1
        (by rw [hFourK, one_mul, ← hPos10, hLBound]; exact hLeftAux.le))
    have rowSchedule := fun d => flat_approximation_frame_reduction.pair_term_bounds_of_controlled
        (S.w                       d) (S.δ d) a X hXZero hSolution h2 hMulLe33 (hDiff d).1
      (hnd d) (flat_approximation_frame_reduction.minor_product_le_of_small_bound (S.w d)
          (S.δ d) a                        X hSolution (hDiff d).1
        (flat_approximation_frame_reduction.direction_scaled_square_lower_bound S d a ha heq X L
            hXZero                       reduction_main2 hn hFourK hLBound (hLocal d) hLeftAux h2))
    have hA := flat_approximation_frame_reduction.base_lt_of_direction_lt S
        (flat_approximation_frame_reduction.scaledFirstPairMinor                       D a) X hXZero reduction_main2
        prodB.1 (fun d => (rowSchedule d).1) d1
      ((rowSchedule d1).2.2.1 hBasicBound)
    have hB := flat_approximation_frame_reduction.base_lt_of_direction_lt S
        (flat_approximation_frame_reduction.scaledSecondPairMinor                       D a) X hXZero
        reduction_main2 prodB.2.1 (fun d => (rowSchedule d).2.1) d2
      ((rowSchedule d2).2.2.2 hDistLe5)
    refine ⟨?_, ⟨d1, flat_approximation_frame_reduction.first_pair_ratio_lt_of_coord_lt _ a ha heq
        (hnd                    d1) hBasicBound⟩,
      ⟨d2, flat_approximation_frame_reduction.swapped_pair_ratio_lt_of_coord_lt _ a ha heq
          (hnd                              d2) hDistLe5⟩⟩
    rw [flat_approximation_frame_reduction.lambda_term_eq_pair_difference a hSolution hMulLe33]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt              hB hA)

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
