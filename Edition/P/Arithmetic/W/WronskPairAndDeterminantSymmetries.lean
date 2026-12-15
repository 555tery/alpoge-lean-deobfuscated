/- Reading edition
Collects cancellation and power rearrangement lemmas in a valuation group, antisymmetry
and cocycle identities for pairwise derivative combinations, determinant minor
permutations, and a combined generator bound.
-/

import P.Arithmetic.L.LogDerivativeShiftStatements

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
theorem mul_lt_mul_right_of_ne_zero2 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c := by
  by_contra h'
  push_neg at h'
  have h2 := mul_le_mul' h' (le_refl c⁻¹)
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2
  exact absurd h (not_lt.2 h2)

theorem mul_lt_mul_left_of_ne_zero {a b c : Γ} (h : a < b) (hc : c ≠ 0) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_lt_mul_right_of_ne_zero2 h hc

theorem lt_of_mul_lt_mul_right2 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra h'
  push_neg at h'
  exact absurd h (not_lt.2 (mul_le_mul' h' le_rfl))

theorem lt_of_mul_lt_mul_left2 {a b c : Γ} (h : c * a < c * b) : a < b :=
  lt_of_mul_lt_mul_right2 (by rwa [mul_comm c a, mul_comm c b] at h)

theorem le_of_mul_le_mul_left_ne_zero {a b c : Γ} (h : c * a ≤ c * b) (hc : c ≠ 0) : a ≤ b := by
  rw [mul_comm c a, mul_comm c b] at h
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

theorem lt_mul_pow_of_mul_div_pow_succ_lt {N y X : Γ} (hN : N ≠ 0) (n : ℕ) (h : N * (y / N ^ (n + 1)) < X) : y < X * N ^ n := by
  have e : N * (y / N ^ (n + 1)) = y / N ^ n := by
    first
    | (rw [pow_succ, mul_comm (N ^ n) N, mul_div_assoc', mul_div_mul_left y (N ^ n) hN])
    | field_simp
  rw [e] at h
  exact (div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero n hN))).1 h

theorem div_mul_div_sq_eq (M E N : Γ) : (M / N * (E / N ^ 2)) ^ 2 = (M * E) ^ 2 / N ^ 6 := by
  first
  | (rw [div_mul_div_comm, div_pow, ← pow_succ', ← pow_mul])
  | field_simp
theorem div_sq_mul_div_sq_eq (P E N : Γ) : P / N ^ 2 * (E / N ^ 2) = P * E / N ^ 4 := by
  first
  | (rw [div_mul_div_comm, ← pow_add])
  | field_simp
theorem div_cube_sq_eq (m N : Γ) : (m / N ^ 3) ^ 2 = m ^ 2 / N ^ 6 := by
  first
  | (rw [div_pow, ← pow_mul])
  | field_simp
theorem mul_mul_pow_four_eq (X N : Γ) : N * N * (X * N ^ 4) = X * N ^ 6 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem pow_seven_mul_pow_six_eq (X N : Γ) : N ^ 7 * (X * N ^ 6) = X * N ^ 13 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem mul_pow_eight_rearrange (M E : Γ) : E * (M ^ 8 * M * E) = M ^ 7 * (M * E) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem mul_pow_nine_rearrange (P Q N : Γ) : P * (N ^ 8 * N * Q) = P * Q * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem pow_thirteen_split (X N : Γ) : X * N ^ 13 = X * N ^ 4 * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem wronskPair_swap (a : Fin 4 → F) (i j : Fin 4) : derivativeBracket D a j i = -derivativeBracket D a i j := by
  simp only [derivativeBracket]; ring

theorem wronskPair_self (a : Fin 4 → F) (i : Fin 4) : derivativeBracket D a i i = 0 := by
  simp only [derivativeBracket]; ring

theorem wronskPair_cocycle (a : Fin 4 → F) (i j k : Fin 4) :
    a k * derivativeBracket D a i j = a j * derivativeBracket D a i k - a i * derivativeBracket D a j k := by
  simp only [derivativeBracket]; ring

theorem derivation_pow_eight2 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  first
  | (rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; norm_num <;> ring)
  | (rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring)
  | (simp [Derivation.leibniz_pow]; ring)

theorem wronskPair_fermat_relation [CharZero F] (b : Fin 4 → F) (e : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 2 ^ 7 * derivativeBracket D b 2 3 = b 0 ^ 7 * derivativeBracket D b 0 3 - b 1 ^ 7 * derivativeBracket D b 1 3 := by
  have hQ : 8 * b 0 ^ 7 * D (b 0) + 8 * b 3 ^ 7 * D (b 3) = 8 * b 1 ^ 7 * D (b 1) + 8 * b 2 ^ 7 * D (b 2) := by
    have h := congrArg D e
    rw [map_add, map_add, derivation_pow_eight2 D, derivation_pow_eight2 D, derivation_pow_eight2 D, derivation_pow_eight2 D] at h
    exact h
  have hAuxBound : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hAuxBound
  simp only [derivativeBracket]
  linear_combination (-8 * D (b 3)) * e + b 3 * hQ

theorem detMinor_zero_eq (a c : Fin 4 → F) :
    deletedRowDerivativeMinor D a c 0 = Matrix.det !![a 1, D (a 1), c 1; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold deletedRowDerivativeMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem detMinor_two_eq (a c : Fin 4 → F) :
    deletedRowDerivativeMinor D a c 2 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 3, D (a 3), c 3] := by
  unfold deletedRowDerivativeMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem detMinor_three_eq (a c : Fin 4 → F) :
    deletedRowDerivativeMinor D a c 3 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 2, D (a 2), c 2] := by
  unfold deletedRowDerivativeMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem detMinor_swapHalves_zero (x y : Fin 4 → F) :
    deletedRowDerivativeMinor D ![x 2, x 3, x 0, x 1] ![y 2, y 3, y 0, y 1] 0 = deletedRowDerivativeMinor D x y 2 := by
  rw [detMinor_zero_eq, detMinor_two_eq]; simp [Matrix.det_fin_three] <;> ring
theorem detMinor_reverse_zero (x y : Fin 4 → F) :
    deletedRowDerivativeMinor D ![x 3, x 2, x 1, x 0] ![y 3, y 2, y 1, y 0] 0 = -deletedRowDerivativeMinor D x y 3 := by
  rw [detMinor_zero_eq, detMinor_three_eq]; simp [Matrix.det_fin_three] <;> ring
theorem detMinor_swapPairs_two (x y : Fin 4 → F) :
    deletedRowDerivativeMinor D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 2 = -deletedRowDerivativeMinor D x y 3 := by
  rw [detMinor_two_eq, detMinor_three_eq]; simp [Matrix.det_fin_three] <;> ring

theorem comp_vecCons_four (δ : F → F) (b : Fin 4 → F) (i j k l : Fin 4) :
    δ ∘ ![b i, b j, b k, b l] = ![(δ ∘ b) i, (δ ∘ b) j, (δ ∘ b) k, (δ ∘ b) l] := by
  funext x; fin_cases x <;> rfl

theorem crossTerm_permute_two (δ : F → F) (b : Fin 4 → F) : ExistsOcticWithUniqueSingularRoot.m768693 D δ
    (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 2 b) 0 = ExistsOcticWithUniqueSingularRoot.m768693 D δ b 2 := by
  show 4 * deletedRowDerivativeMinor D ![b 2, b 3, b 0, b 1] (δ ∘ ![b 2, b 3, b 0, b 1]) 0 = 4 * deletedRowDerivativeMinor D b (δ ∘ b) 2
  rw [comp_vecCons_four δ b 2 3 0 1, detMinor_swapHalves_zero]
theorem crossTerm_permute_three (δ : F → F) (b : Fin 4 → F) : ExistsOcticWithUniqueSingularRoot.m768693 D δ
    (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 3 b) 0 = -ExistsOcticWithUniqueSingularRoot.m768693 D δ b 3 := by
  show 4 * deletedRowDerivativeMinor D ![b 3, b 2, b 1, b 0] (δ ∘ ![b 3, b 2, b 1, b 0]) 0 =
      -(4 * deletedRowDerivativeMinor D b (δ ∘ b) 3)
  rw [comp_vecCons_four δ b 3 2 1 0, detMinor_reverse_zero]; ring
theorem crossTerm_permute_one_two (δ : F → F) (b : Fin 4 → F) : ExistsOcticWithUniqueSingularRoot.m768693 D δ
    (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 1 b) 2 = -ExistsOcticWithUniqueSingularRoot.m768693 D δ b 3 := by
  show 4 * deletedRowDerivativeMinor D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 2 =
      -(4 * deletedRowDerivativeMinor D b (δ ∘ b) 3)
  rw [comp_vecCons_four δ b 1 0 3 2, detMinor_swapPairs_two]; ring

theorem maxValuation_perm_invariant (w : Valuation F Γ) (x c : Fin 4 → F) (h1 : ∀ i, ∃ j, c i = x j)
    (h2 : ∀ j, ∃ i, c i = x j) : n746359 w c = n746359 w x := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ _
    apply Finset.sup_le; intro i _; obtain ⟨j, hj⟩ := h1 i; rw [hj]; exact coord_valuation_le_max w x j
  · show (Finset.univ.sup fun i => w (x i)) ≤ _
    apply Finset.sup_le; intro j _; obtain ⟨i, hi⟩ := h2 j; rw [← hi]; exact coord_valuation_le_max w c i
end

end ArithmeticCore.GaussNorm

namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem combined_generator_bound [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 →
    F} (s : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D b)
    {X : Γ} (hem : ExistsOcticWithUniqueSingularRoot.e721402 w b < 1) (h1 :
        (ExistsOcticWithUniqueSingularRoot.e721402 w b * f670928 D w b) ^ 2 ≤ X)
    (h2 : ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor D w b * f670928 D w b ≤ X) (h3 :
        ExistsOcticWithUniqueSingularRoot.chartBoundSup D w δ b < X) :
    ExistsOcticWithUniqueSingularRoot.normalizedCubicMinor D w δ b 2 ^ 2 < X ∧
        ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor D w b * f670928 D w b < X := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (s.ne i)
  obtain ⟨N, hNe⟩ : ∃ N, n746359 w b = N := ⟨_, rfl⟩
  obtain ⟨E, heEstimate⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) = E := ⟨_, rfl⟩
  obtain ⟨M, hMAux2⟩ : ∃ M, max (w (b 0)) (w (b 1)) = M := ⟨_, rfl⟩
  have hle : ∀ i, w (b i) ≤ N := fun i => by rw [← hNe]; exact coord_valuation_le_max w b i
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hb 0)) (hle 0))
  have hpBound : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.2 (pow_ne_zero n hN)
  have hDetermined2 : ∀ i j, w (derivativeBracket D b i j) ≤ E := fun i j => by
    rw [← heEstimate]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hPair01 : w (derivativeBracket D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (s.exists_nondegenerate_index 0 1 (by decide))
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hPair01) (hDetermined2 0 1))
  have hX : X ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h3)
  have hNonneg6 : w (b 0) ≤ M := by rw [← hMAux2]; exact le_max_left _ _
  have hb1 : w (b 1) ≤ M := by rw [← hMAux2]; exact le_max_right _ _
  have hMN : M < N := by
    have h := hem
    unfold ExistsOcticWithUniqueSingularRoot.e721402 at h
    rw [hNe, hMAux2] at h
    exact (div_lt_one₀ (zero_lt_iff.2 hN)).1 h
  have hXFourth : X * N ^ 4 ≠ 0 := mul_ne_zero hX (pow_ne_zero 4 hN)
  have hPowSucc : X * N ^ 6 ≠ 0 := mul_ne_zero hX (pow_ne_zero 6 hN)
  have hFirst : (M * E) ^ 2 ≤ X * N ^ 6 := by
    have h := h1
    unfold ExistsOcticWithUniqueSingularRoot.e721402 f670928 at h
    rw [hNe, hMAux2, heEstimate, div_mul_div_sq_eq] at h
    exact (div_le_iff₀ (hpBound 6)).1 h
  have h2' : w (derivativeBracket D b 0 1) * E ≤ X * N ^ 4 := by
    have h := h2
    unfold ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor f670928 at h
    rw [hNe, heEstimate, div_sq_mul_div_sq_eq] at h
    exact (div_le_iff₀ (hpBound 4)).1 h
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' hNonneg6 8
    · exact pow_le_pow_left₀ zero_le' hb1 8
  have hBNe5 : w (b 1 ^ 8 - b 0 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' hb1 8
    · exact pow_le_pow_left₀ zero_le' hNonneg6 8
  have hEightBound3 : M ^ 8 < N ^ 8 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have hSeventhPower : M ^ 7 < N ^ 7 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have h23 : w (b 2) = N ∧ w (b 3) = N := by
    have hmax : max (w (b 2)) (w (b 3)) = N := by
      apply le_antisymm (max_le (hle 2) (hle 3))
      obtain ⟨i, hi⟩ := exists_coord_valuation_eq_max w b
      rw [hNe] at hi
      fin_cases i
      · exact absurd ((le_of_eq hi.symm).trans hNonneg6) (not_le.2 hMN)
      · exact absurd ((le_of_eq hi.symm).trans hb1) (not_le.2 hMN)
      · exact (le_of_eq hi.symm).trans (le_max_left _ _)
      · exact (le_of_eq hi.symm).trans (le_max_right _ _)
    apply both_eq_max_of_octic_diff_lt w hN hmax
    have e2 : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
    rw [e2]; exact lt_of_le_of_lt hbe hEightBound3
  obtain ⟨hWeightAux4, hPowBound⟩ := h23
  have swapLabel : ∀ i j, w (derivativeBracket D b j i) = w (derivativeBracket D b i j) := fun i j => by
    rw [wronskPair_swap D, Valuation.map_neg]
  have hScaled01Le : N * w (derivativeBracket D b 0 1) ≤ M * E := by
    have h := congrArg w (wronskPair_cocycle D b 0 1 3)
    rw [map_mul, hPowBound] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' hb1 (hDetermined2 0 3)
    · exact mul_le_mul' hNonneg6 (hDetermined2 1 3)
  have hScaled23Le : N ^ 7 * w (derivativeBracket D b 2 3) ≤ M ^ 7 * E := by
    have h := congrArg w (wronskPair_fermat_relation D b s.eq)
    rw [map_mul, map_pow, hWeightAux4] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul, map_pow]
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' hNonneg6 7) (hDetermined2 0 3)
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' hb1 7) (hDetermined2 1 3)
  have hScaled03LeMax : N * w (derivativeBracket D b 0 3) ≤ max (N * w (derivativeBracket D b 0 2)) (M *
      w (derivativeBracket D b 2 3)) := by
    have h := congrArg w (wronskPair_cocycle D b 0 3 2)
    rw [map_mul, hWeightAux4] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' hPowBound.le le_rfl
    · exact mul_le_mul' hNonneg6 (swapLabel 2 3).le
  have NoetherianSpecializationCovers : N * w (derivativeBracket D b 1 2) ≤ max (N * w (derivativeBracket D b 1 3))
      (M * w (derivativeBracket D b 2 3)) := by
    have h := congrArg w (wronskPair_cocycle D b 1 2 3)
    rw [map_mul, hPowBound] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' hWeightAux4.le le_rfl
    · exact mul_le_mul' hb1 le_rfl
  have eq_zero_or_one : w (derivativeBracket D b 0 1) < E :=
    lt_of_mul_lt_mul_left2 (lt_of_le_of_lt hScaled01Le (mul_lt_mul_right_of_ne_zero2 hMN hE))
  have hCombo23LtE : w (derivativeBracket D b 2 3) < E :=
    lt_of_mul_lt_mul_left2 (lt_of_le_of_lt hScaled23Le (mul_lt_mul_right_of_ne_zero2 hSeventhPower hE))
  have hCombo03LeMax : w (derivativeBracket D b 0 3) ≤ max (w (derivativeBracket D b 0 2)) (w (derivativeBracket D b 2 3)) :=
    le_of_mul_le_mul_left_ne_zero (hScaled03LeMax.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have hCombo12LeMax : w (derivativeBracket D b 1 2) ≤ max (w (derivativeBracket D b 1 3)) (w (derivativeBracket D b 2 3)) :=
    le_of_mul_le_mul_left_ne_zero (NoetherianSpecializationCovers.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have hUnit : ∀ k, ExistsOcticWithUniqueSingularRoot.chartBound5 D w δ
      (ExistsOcticWithUniqueSingularRoot.kleinFourPermute k b) < X := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := fun k => ExistsOcticWithUniqueSingularRoot.chartBound5 D w δ
        (ExistsOcticWithUniqueSingularRoot.kleinFourPermute k b)) (Finset.mem_univ k)) h3
  have hHalfBound : w (ExistsOcticWithUniqueSingularRoot.m768693 D δ b 2) ^ 2 < X * N ^ 6 := by
    have h := hUnit 2
    have hA : n746359 w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 2 b) = N := by rw [← hNe]; exact coord_max_swap_pairs w b
    have h0 : w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 2 b 0) =
        n746359 w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 2 b) := by rw [hA]; exact hWeightAux4
    unfold ExistsOcticWithUniqueSingularRoot.chartBound5 at h
    rw [if_pos h0, hA] at h
    have e : ExistsOcticWithUniqueSingularRoot.firstChartExpression D δ
        (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 2 b) = (ExistsOcticWithUniqueSingularRoot.m768693 D δ
        (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 2 b) 0 ^ 2 +
        b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) / b 2 ^ 7 := rfl
    rw [e, map_div₀, map_pow, hWeightAux4] at h
    have h' := lt_mul_pow_of_mul_div_pow_succ_lt hN 6 h
    have hT : w (b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hPowBound, swapLabel 1 3]
      calc N * w (b 0) * w (derivativeBracket D b 1 3) * w (derivativeBracket D b 0 1)
          ≤ N * M * (w (derivativeBracket D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 0))]
            exact mul_le_mul' (mul_le_mul' le_rfl hNonneg6) (by rw [mul_comm]; exact mul_le_mul' le_rfl (hDetermined2 1 3))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := mul_lt_mul_right_of_ne_zero2 (mul_lt_mul_left_of_ne_zero hMN hN) hXFourth
        _ = X * N ^ 6 := mul_mul_pow_four_eq X N
    rw [← crossTerm_permute_two D δ b, ← map_pow]
    have e2 : ExistsOcticWithUniqueSingularRoot.m768693 D δ (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 2 b) 0 ^ 2 =
        (ExistsOcticWithUniqueSingularRoot.m768693 D δ (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 2 b) 0 ^ 2 +
        b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) - b 3 * b 0 * derivativeBracket D b 3 1 *
            derivativeBracket D b 0 1 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have hCubeLe : w (ExistsOcticWithUniqueSingularRoot.m768693 D δ b 3) ^ 2 < X * N ^ 6 := by
    have h := hUnit 3
    have hA : n746359 w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 3 b) = N := by
      rw [← hNe]
      refine maxValuation_perm_invariant w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
      · fin_cases j
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    have h0 : w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 3 b 0) =
        n746359 w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 3 b) := by rw [hA]; exact hPowBound
    unfold ExistsOcticWithUniqueSingularRoot.chartBound5 at h
    rw [if_pos h0, hA] at h
    have e : ExistsOcticWithUniqueSingularRoot.firstChartExpression D δ
        (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 3 b) = (ExistsOcticWithUniqueSingularRoot.m768693 D δ
        (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 3 b) 0 ^ 2 +
        b 2 * b 1 * derivativeBracket D b 2 0 * derivativeBracket D b 1 0) / b 3 ^ 7 := rfl
    rw [e, map_div₀, map_pow, hPowBound] at h
    have h' := lt_mul_pow_of_mul_div_pow_succ_lt hN 6 h
    have hT : w (b 2 * b 1 * derivativeBracket D b 2 0 * derivativeBracket D b 1 0) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hWeightAux4, swapLabel 0 2, swapLabel 0 1]
      calc N * w (b 1) * w (derivativeBracket D b 0 2) * w (derivativeBracket D b 0 1)
          ≤ N * M * (w (derivativeBracket D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 1))]
            exact mul_le_mul' (mul_le_mul' le_rfl hb1) (by rw [mul_comm]; exact mul_le_mul' le_rfl (hDetermined2 0 2))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := mul_lt_mul_right_of_ne_zero2 (mul_lt_mul_left_of_ne_zero hMN hN) hXFourth
        _ = X * N ^ 6 := mul_mul_pow_four_eq X N
    have e3 : ExistsOcticWithUniqueSingularRoot.m768693 D δ b 3 = -ExistsOcticWithUniqueSingularRoot.m768693 D δ
        (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 3 b) 0 := by rw [crossTerm_permute_three D δ b]; ring
    rw [e3, Valuation.map_neg, ← map_pow]
    have e2 : ExistsOcticWithUniqueSingularRoot.m768693 D δ (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 3 b) 0 ^ 2 =
        (ExistsOcticWithUniqueSingularRoot.m768693 D δ (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 3 b) 0 ^ 2 +
        b 2 * b 1 * derivativeBracket D b 2 0 * derivativeBracket D b 1 0) - b 2 * b 1 * derivativeBracket D b 2 0 *
            derivativeBracket D b 1 0 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have h13 : w (derivativeBracket D b 1 3) * w (derivativeBracket D b 0 1) < X * N ^ 4 := by
    have h := hUnit 0
    have hA : n746359 w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 0 b) = N := hNe
    have hnNonneg : ¬ w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 0 b 0) =
        n746359 w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 0 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hNonneg6 hMN)
    have hcBound3 : w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 0 b 2) =
        n746359 w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 0 b) := by rw [hA]; exact hWeightAux4
    unfold ExistsOcticWithUniqueSingularRoot.chartBound5 at h
    rw [if_neg hnNonneg, if_pos hcBound3, hA] at h
    have e : ExistsOcticWithUniqueSingularRoot.secondChartExpression D δ
        (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 0 b) =
        (b 0 ^ 7 * ExistsOcticWithUniqueSingularRoot.m768693 D δ b 2 ^ 2 + derivativeBracket D b 1 3 *
        (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * derivativeBracket D b 1 3)) / b 2 ^ 14 := rfl
    rw [e, map_div₀, map_pow, hWeightAux4] at h
    have h' := lt_mul_pow_of_mul_div_pow_succ_lt hN 13 h
    have hA1 : w (b 0 ^ 7 * ExistsOcticWithUniqueSingularRoot.m768693 D δ b 2 ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow]
      calc w (b 0) ^ 7 * w (ExistsOcticWithUniqueSingularRoot.m768693 D δ b 2) ^ 2 ≤ N ^ 7 *
          w (ExistsOcticWithUniqueSingularRoot.m768693 D δ b 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 0) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_left_of_ne_zero hHalfBound (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := pow_seven_mul_pow_six_eq X N
    have hA2 : w (derivativeBracket D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * derivativeBracket D b 1 3)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (derivativeBracket D b 1 3) * (w (b 0 ^ 8 - b 1 ^ 8) * w (b 0) * w (derivativeBracket D b 1 3))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (hDetermined2 1 3) (mul_le_mul' (mul_le_mul' hbe hNonneg6) (hDetermined2 1 3))
        _ = M ^ 7 * (M * E) ^ 2 := mul_pow_eight_rearrange M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl hFirst
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_right_of_ne_zero2 hSeventhPower hPowSucc
        _ = X * N ^ 13 := pow_seven_mul_pow_six_eq X N
    have e3 : derivativeBracket D b 1 3 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1) =
        (b 0 ^ 7 * ExistsOcticWithUniqueSingularRoot.m768693 D δ b 2 ^ 2 + derivativeBracket D b 1 3 *
        (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * derivativeBracket D b 1 3)) -
        b 0 ^ 7 * ExistsOcticWithUniqueSingularRoot.m768693 D δ b 2 ^ 2 - derivativeBracket D b 1 3 * ((b 0 ^ 8 -
            b 1 ^ 8) * b 0 * derivativeBracket D b 1 3) := by ring
    have hMainBound : w (derivativeBracket D b 1 3 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1)) < X * N ^ 13 := by
      rw [e3]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, hWeightAux4, hPowBound, mul_pow_nine_rearrange, pow_thirteen_split] at hMainBound
    exact lt_of_mul_lt_mul_right2 hMainBound
  have hNondeg9 : w (derivativeBracket D b 0 2) * w (derivativeBracket D b 0 1) < X * N ^ 4 := by
    have h := hUnit 1
    have hA : n746359 w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 1 b) = N := by
      rw [← hNe]
      refine maxValuation_perm_invariant w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
      · fin_cases j
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    have hnNonneg : ¬ w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 1 b 0) =
        n746359 w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 1 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hb1 hMN)
    have hcBound3 : w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 1 b 2) =
        n746359 w (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 1 b) := by rw [hA]; exact hPowBound
    unfold ExistsOcticWithUniqueSingularRoot.chartBound5 at h
    rw [if_neg hnNonneg, if_pos hcBound3, hA] at h
    have e : ExistsOcticWithUniqueSingularRoot.secondChartExpression D δ
        (ExistsOcticWithUniqueSingularRoot.kleinFourPermute 1 b) =
        (b 1 ^ 7 * ExistsOcticWithUniqueSingularRoot.m768693 D δ (ExistsOcticWithUniqueSingularRoot.kleinFourPermute
        1 b) 2 ^ 2 + derivativeBracket D b 0 2 *
        (b 3 ^ 8 * b 2 * derivativeBracket D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * derivativeBracket D b 0 2)) / b 3 ^ 14 := rfl
    rw [e, crossTerm_permute_one_two D δ b, map_div₀, map_pow, hPowBound] at h
    have h' := lt_mul_pow_of_mul_div_pow_succ_lt hN 13 h
    have hA1 : w (b 1 ^ 7 * (-ExistsOcticWithUniqueSingularRoot.m768693 D δ b 3) ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow, Valuation.map_neg]
      calc w (b 1) ^ 7 * w (ExistsOcticWithUniqueSingularRoot.m768693 D δ b 3) ^ 2 ≤ N ^ 7 *
          w (ExistsOcticWithUniqueSingularRoot.m768693 D δ b 3) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 1) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_left_of_ne_zero hCubeLe (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := pow_seven_mul_pow_six_eq X N
    have hA2 : w (derivativeBracket D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * derivativeBracket D b 0 2)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (derivativeBracket D b 0 2) * (w (b 1 ^ 8 - b 0 ^ 8) * w (b 1) * w (derivativeBracket D b 0 2))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (hDetermined2 0 2) (mul_le_mul' (mul_le_mul' hBNe5 hb1) (hDetermined2 0 2))
        _ = M ^ 7 * (M * E) ^ 2 := mul_pow_eight_rearrange M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl hFirst
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_right_of_ne_zero2 hSeventhPower hPowSucc
        _ = X * N ^ 13 := pow_seven_mul_pow_six_eq X N
    have e3 : derivativeBracket D b 0 2 * (b 3 ^ 8 * b 2 * derivativeBracket D b 1 0) =
        (b 1 ^ 7 * (-ExistsOcticWithUniqueSingularRoot.m768693 D δ b 3) ^ 2 + derivativeBracket D b 0 2 *
        (b 3 ^ 8 * b 2 * derivativeBracket D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * derivativeBracket D b 0 2)) -
        b 1 ^ 7 * (-ExistsOcticWithUniqueSingularRoot.m768693 D δ b 3) ^ 2 - derivativeBracket D b 0 2 *
            ((b 1 ^ 8 - b 0 ^ 8) * b 1 * derivativeBracket D b 0 2) := by ring
    have hMainBound : w (derivativeBracket D b 0 2 * (b 3 ^ 8 * b 2 * derivativeBracket D b 1 0)) < X * N ^ 13 := by
      rw [e3]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, hPowBound, hWeightAux4, swapLabel 0 1, mul_pow_nine_rearrange,
        pow_thirteen_split] at hMainBound
    exact lt_of_mul_lt_mul_right2 hMainBound
  have hSquareBound5 : w (derivativeBracket D b 0 1) * w (derivativeBracket D b 0 1) < X * N ^ 4 :=
      lt_of_lt_of_le (mul_lt_mul_left_of_ne_zero eq_zero_or_one hPair01) h2'
  have SpreadingOutProperties : w (derivativeBracket D b 0 1) * w (derivativeBracket D b 2 3) < X * N ^ 4 :=
      lt_of_lt_of_le (mul_lt_mul_left_of_ne_zero hCombo23LtE hPair01) h2'
  have hCombo01Mul02Lt : w (derivativeBracket D b 0 1) * w (derivativeBracket D b 0 2) < X * N ^ 4 := by rw [mul_comm]; exact hNondeg9
  have ProjectiveNullstellensatzAux : w (derivativeBracket D b 0 1) * w (derivativeBracket D b 1 3) < X *
      N ^ 4 := by rw [mul_comm]; exact h13
  have sf : ∀ i, w (derivativeBracket D b i i) = 0 := fun i => by rw [wronskPair_self D, map_zero]
  have key : ∀ i j, w (derivativeBracket D b i j) ≤ w (derivativeBracket D b 0 2) ∨
      w (derivativeBracket D b i j) ≤ w (derivativeBracket D b 1 3) ∨
      w (derivativeBracket D b i j) ≤ w (derivativeBracket D b 0 1) ∨ w (derivativeBracket D b i j) ≤ w (derivativeBracket D b 2 3) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl (by rw [sf]; exact zero_le')
      | exact Or.inl le_rfl
      | exact Or.inr (Or.inl le_rfl)
      | exact Or.inr (Or.inr (Or.inl le_rfl))
      | exact Or.inr (Or.inr (Or.inr le_rfl))
      | exact Or.inl (le_of_eq (swapLabel _ _))
      | exact Or.inr (Or.inl (le_of_eq (swapLabel _ _)))
      | exact Or.inr (Or.inr (Or.inl (le_of_eq (swapLabel _ _))))
      | exact Or.inr (Or.inr (Or.inr (le_of_eq (swapLabel _ _))))
      | exact (le_max_iff.1 hCombo03LeMax).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((swapLabel _ _).trans_le hCombo03LeMax)).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 hCombo12LeMax).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((swapLabel _ _).trans_le hCombo12LeMax)).elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr (Or.inr h)))
  have base : ∀ i j, w (derivativeBracket D b 0 1) * w (derivativeBracket D b i j) < X * N ^ 4 := fun i j => by
    rcases key i j with h | h | h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hCombo01Mul02Lt
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) ProjectiveNullstellensatzAux
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hSquareBound5
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) SpreadingOutProperties
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
  rw [heEstimate] at hq
  have hCombo01MulELt : w (derivativeBracket D b 0 1) * E < X * N ^ 4 := by rw [hq]; exact base q.1 q.2
  unfold ExistsOcticWithUniqueSingularRoot.normalizedCubicMinor ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor f670928
  rw [hNe, heEstimate, div_sq_mul_div_sq_eq, div_cube_sq_eq]
  exact ⟨(div_lt_iff₀ (hpBound 6)).2 hHalfBound, (div_lt_iff₀ (hpBound 4)).2 hCombo01MulELt⟩

theorem combinedGeneratorBound_holds : Statement2.CostBoundStatement := by
  intro K F _ _ _ _ D w δ b X _ s hem h1 h2 h3
  exact combined_generator_bound w δ s hem h1 h2 h3

end
end ArithmeticCore.GaussNorm
