/- Reading edition
Rules out a strict pairing gap for four nonzero field elements summing to zero, using
logarithmic derivative identities, permutation invariance and valuation inequality case
splits on which coordinates dominate.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace StrictGapCases

theorem logDeriv_div7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold logDeriv2
  rw [h]
  field_simp
  ring

theorem seventh_power_bound_single {B A N c a b a' o one_le_I_one : Γ} (h : B * o ≤ a' * one_le_I_one)
    (h1 : a' * a * one_le_I_one ^ 7 * c ≤ N) (hb : b ≤ A) (ha' : a' ≤ A) :
    B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  calc B ^ 7 * (a * b * o ^ 7 * c) = b * (a * (B * o) ^ 7 * c) := by
        rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ b * (a * (a' * one_le_I_one) ^ 7 * c) :=
        mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) le_rfl)
    _ = (b * a' ^ 6) * (a' * a * one_le_I_one ^ 7 * c) := by
        rw [mul_pow, show a' ^ 7 = a' ^ 6 * a' by rw [← pow_succ]]
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (A * A ^ 6) * N := mul_le_mul' (mul_le_mul' hb (pow_le_pow_left₀ zero_le ha' 6)) h1
    _ = A ^ 7 * N := by rw [← pow_succ']

theorem seventh_power_bound_of_max {B A N c a b a' b' o one_le_I_one three_le_two_pow_I_one : Γ} (h :
    B * o ≤ max (a' * one_le_I_one) (b' * three_le_two_pow_I_one))
    (h1 : a' * a * one_le_I_one ^ 7 * c ≤ N) (h2 : b' * b * three_le_two_pow_I_one ^ 7 * c ≤ N) (ha : a ≤ A) (hb : b ≤ A)
    (ha' : a' ≤ A) (hb' : b' ≤ A) : B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  rcases max_choice (a' * one_le_I_one) (b' * three_le_two_pow_I_one) with hm | hm <;> rw [hm] at h
  · exact seventh_power_bound_single h h1 hb ha'
  · rw [mul_comm a b]
    exact seventh_power_bound_single h h2 ha hb'

theorem sum_pow_mul_pairing_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : NondegenerateSolution D u) :
    w (u 0 + u 1) ^ 7 * f670928 D w u ≤ n746359 w u ^ 7 * o153732 D w u := by
  have hNonzero := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨l, hl⟩ : ∃ l : Fin 4 → F, ∀ i, logDeriv2 D (u i) = l i := ⟨fun i => logDeriv2 D (u i), fun _ => rfl⟩
  have hD : u 0 * l 0 + u 1 * l 1 + u 2 * l 2 + u 3 * l 3 = 0 := by
    have e : ∀ i, u i * l i = D (u i) := fun i => by
      rw [← hl i, logDeriv2, mul_div_cancel₀ _ (hNonzero i)]
    rw [e, e, e, e, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hom : ∀ i j, logDeriv2 D (u i / u j) = l i - l j := fun i j => by
    rw [logDeriv_div7 D (hNonzero i) (hNonzero j), hl, hl]
  set A := n746359 w u with hADef
  have hle : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (l i - l j) ^ 7 * (A ^ 2)⁻¹ := by
    intro i j
    simp only [pp]
    rw [hom, map_mul, map_mul, map_pow, div_eq_mul_inv]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j
    rw [hpp, hpp, Valuation.map_sub_swap w (l i) (l j), mul_comm (w (u i))]
  have hPair2 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have hAux2 : pp D w u 1 0 ≤ o153732 D w u := hsym 0 1 ▸ hPair2
  have h32 : pp D w u 3 2 ≤ o153732 D w u := hsym 2 3 ▸ h23
  have hdiag : ∀ i, pp D w u i i ≤ o153732 D w u := fun i => by
    rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_mul]
    exact zero_le
  have hB : w (u 0 + u 1) ≤ A := le_trans (Valuation.map_add w _ _) (max_le (hle 0) (hle 1))
  have hUpper : ∀ i j, pp D w u i j ≤ o153732 D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * o153732 D w u := fun i j h =>
    mul_le_mul' (pow_le_pow_left₀ zero_le hB 7) h
  have hIdem : ∀ i i' j j' : Fin 4, u i + u i' = u 0 + u 1 →
      u i * l i + u i' * l i' + u j * l j + u j' * l j' = 0 →
      u i + u i' + u j + u j' = 0 →
      pp D w u i' i ≤ o153732 D w u → pp D w u j' j ≤ o153732 D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * o153732 D w u := by
    intro i i' j j' hb hDEstimate2 hs hi hj
    have auxiliaryBlockCompatibility : (u 0 + u 1) * (l i - l j) = -(u i' * (l i' - l i) + u j' * (l j' - l j)) := by
      rw [← hb]; linear_combination hDEstimate2 - l j * hs
    have hWitness : w (u 0 + u 1) * w (l i - l j) ≤
        max (w (u i') * w (l i' - l i)) (w (u j') * w (l j' - l j)) := by
      rw [← map_mul, ← map_mul, ← map_mul, auxiliaryBlockCompatibility, Valuation.map_neg]
      exact Valuation.map_add w _ _
    rw [hpp] at hi hj ⊢
    exact seventh_power_bound_of_max hWitness hi hj (hle i) (hle j) (hle i') (hle j')
  have hDiffOneThreeBound := hIdem 1 0 3 2 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    hPair2 h23
  have hEqImp := hIdem 0 1 3 2 rfl (by linear_combination hD) (by linear_combination hsum) hAux2 h23
  have hWeightLe4 := hIdem 1 0 2 3 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    hPair2 h32
  have hDiffValEq := hIdem 0 1 2 3 rfl (by linear_combination hD) (by linear_combination hsum) hAux2 h32
  have key : ∀ c : Fin 4 × Fin 4, w (u 0 + u 1) ^ 7 * pp D w u c.1 c.2 ≤ A ^ 7 * o153732 D w u := by
    rintro ⟨i, j⟩
    have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    · exact hUpper _ _ (hdiag 0)
    · exact hUpper _ _ hPair2
    · exact hDiffValEq
    · exact hEqImp
    · exact hUpper _ _ hAux2
    · exact hUpper _ _ (hdiag 1)
    · exact hWeightLe4
    · exact hDiffOneThreeBound
    · rw [hsym 2 0]; exact hDiffValEq
    · rw [hsym 2 1]; exact hWeightLe4
    · exact hUpper _ _ (hdiag 2)
    · exact hUpper _ _ h23
    · rw [hsym 3 0]; exact hEqImp
    · rw [hsym 3 1]; exact hDiffOneThreeBound
    · exact hUpper _ _ h32
    · exact hUpper _ _ (hdiag 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : f670928 D w u = pp D w u c.1 c.2 := hc
  rw [hep]
  exact key c

theorem deriv_eq_mul_logDeriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x : F} (hx : x ≠ 0) : D x = x * logDeriv2 D x := by
  unfold logDeriv2; field_simp

theorem logDeriv_div4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem logDeriv_neg4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2; rw [map_neg, neg_div_neg_eq]

theorem gap_case_bounds {s β N L B J E n : Γ} (hs1 : s < 1) (hβ : 0 < β) (hBetaAux19 : β < s)
    (hB : B ≤ max (s * N) (β * L)) (hE : E = s * L ^ 7) (hn : n = max (s * s * N ^ 7) (B ^ 7))
    (hNormBound7 : n < E) (hpos : 0 < E * n) (htLower : β ^ 7 * E ^ 2 / s ^ 5 ≤ E * n)
    (hjs : (J ^ 7 / s ^ 5) ^ 2 ≤ E * n) :
    n = s * s * N ^ 7 ∧ 0 < L ∧ 0 < N ∧ J ^ 2 < L * s * N ∧ B ^ 2 < L * s * N ∧
      β ^ 2 * L ^ 2 < L * s * N ∧ β * L * B < L * s * N := by
  have hs0 : 0 < s := hβ.trans hBetaAux19
  have hsne : s ≠ 0 := hs0.ne'
  have hBetaNe : β ≠ 0 := hβ.ne'
  have hEBound3 : E * n ≠ 0 := hpos.ne'
  have hENonneg : E ≠ 0 := left_ne_zero_of_mul hEBound3
  have hnNonneg : n ≠ 0 := right_ne_zero_of_mul hEBound3
  have hLBound : L ≠ 0 := by
    rintro rfl
    exact hENonneg (by rw [hE]; simp)
  have hLp : 0 < L := zero_lt_iff.2 hLBound
  have hBetaLe : β < 1 := hBetaAux19.trans hs1
  have k1_2 : β ^ 7 * E ≤ s ^ 5 * n := by
    rw [div_le_iff₀ (pow_pos hs0 5)] at htLower
    have e1 : β ^ 7 * E ^ 2 = (β ^ 7 * E) * E := by field_simp
    have e2 : E * n * s ^ 5 = (s ^ 5 * n) * E := by field_simp
    rw [e1, e2] at htLower
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 hENonneg)).1 htLower
  have hLeFifth : s ^ 5 < s := by
    have : s ^ 5 = s * s ^ 4 := by field_simp
    rw [this]
    calc s * s ^ 4 < s * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le (hs1) (by norm_num)) hs0
      _ = s := mul_one s
  have hnn : n = s * s * N ^ 7 := by
    rw [hn]
    refine max_eq_left ?_
    rcases le_max_iff.1 hB with hB1 | hB1
    ·
      have a1 : B ^ 7 ≤ (s * N) ^ 7 := pow_le_pow_left₀ zero_le hB1 7
      have a2 : (s * N) ^ 7 = (s * s * N ^ 7) * s ^ 5 := by field_simp
      rw [a2] at a1
      exact a1.trans (mul_le_of_le_one_right' (pow_le_one₀ zero_le hs1.le))
    ·
      by_contra h
      have h' : n = B ^ 7 := by rw [hn, max_eq_right (le_of_not_ge h)]
      have a1 : n ≤ (β * L) ^ 7 := by rw [h']; exact pow_le_pow_left₀ zero_le hB1 7
      have a2 : β ^ 7 * E ≤ β ^ 7 * (s ^ 5 * L ^ 7) := by
        calc β ^ 7 * E ≤ s ^ 5 * n := k1_2
          _ ≤ s ^ 5 * (β * L) ^ 7 := mul_le_mul' le_rfl a1
          _ = β ^ 7 * (s ^ 5 * L ^ 7) := by field_simp
      have a3 : E ≤ s ^ 5 * L ^ 7 := (mul_le_mul_iff_of_pos_left (pow_pos hβ 7)).1 a2
      rw [hE] at a3
      have hMulLeftLe : s ^ 5 * L ^ 7 < s * L ^ 7 := mul_lt_mul_of_pos_right hLeFifth (pow_pos hLp 7)
      exact absurd a3 (not_le.2 hMulLeftLe)
  have hNBound : N ≠ 0 := by
    rintro rfl
    exact hnNonneg (by rw [hnn]; simp)
  have hpBound : 0 < N := zero_lt_iff.2 hNBound
  have hM : 0 < L * s * N := mul_pos (mul_pos hLp hs0) hpBound
  have k2 : β ^ 7 * L ^ 7 ≤ s ^ 6 * N ^ 7 := by
    have a1 : s * (β ^ 7 * L ^ 7) ≤ s * (s ^ 6 * N ^ 7) := by
      calc s * (β ^ 7 * L ^ 7) = β ^ 7 * E := by rw [hE]; field_simp
        _ ≤ s ^ 5 * n := k1_2
        _ = s * (s ^ 6 * N ^ 7) := by rw [hnn]; field_simp
    exact (mul_le_mul_iff_of_pos_left hs0).1 a1
  have hBetaPowBound2 : β ^ 2 * L ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    have hSeventh2 : β ^ 7 < s := (pow_le_of_le_one zero_le hBetaLe.le (by norm_num)).trans_lt hBetaAux19
    calc (β ^ 2 * L ^ 2) ^ 7 = (β ^ 7 * L ^ 7) * (β ^ 7 * L ^ 7) := by field_simp
      _ ≤ (s ^ 6 * N ^ 7) * (β ^ 7 * L ^ 7) := mul_le_mul' k2 le_rfl
      _ = (s ^ 6 * N ^ 7 * L ^ 7) * β ^ 7 := by field_simp
      _ < (s ^ 6 * N ^ 7 * L ^ 7) * s :=
          mul_lt_mul_of_pos_left hSeventh2
            (mul_pos (mul_pos (pow_pos hs0 6) (pow_pos hpBound 7)) (pow_pos hLp 7))
      _ = (L * s * N) ^ 7 := by field_simp
  have hB2 : B < L := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    calc B ^ 7 ≤ n := by rw [hn]; exact le_max_right _ _
      _ < E := hNormBound7
      _ = s * L ^ 7 := hE
      _ ≤ L ^ 7 := mul_le_of_le_one_left' hs1.le
  have hsN : 0 < s * N := mul_pos hs0 hpBound
  have hTwoLe : B ^ 2 < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc B ^ 2 = B * B := pow_two B
        _ ≤ B * (s * N) := mul_le_mul' le_rfl hB1
        _ < L * (s * N) := mul_lt_mul_of_pos_right hB2 hsN
        _ = L * s * N := (mul_assoc _ _ _).symm
    · calc B ^ 2 ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le hB1 2
        _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
        _ < L * s * N := hBetaPowBound2
  have hIndexJ : J ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hs0 5) 2), hE, hnn] at hjs
    have hSPow6 : s ^ 6 < 1 := pow_lt_one₀ zero_le hs1 (by norm_num)
    calc (J ^ 2) ^ 7 = (J ^ 7) ^ 2 := by field_simp
      _ ≤ s * L ^ 7 * (s * s * N ^ 7) * (s ^ 5) ^ 2 := hjs
      _ = (L * s * N) ^ 7 * s ^ 6 := by field_simp
      _ < (L * s * N) ^ 7 * 1 := mul_lt_mul_of_pos_left hSPow6 (pow_pos hM 7)
      _ = (L * s * N) ^ 7 := mul_one _
  have hBetaLBLt : β * L * B < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc β * L * B ≤ β * L * (s * N) := mul_le_mul' le_rfl hB1
        _ = β * (L * s * N) := by field_simp
        _ < 1 * (L * s * N) := mul_lt_mul_of_pos_right hBetaLe hM
        _ = L * s * N := one_mul _
    · calc β * L * B ≤ β * L * (β * L) := mul_le_mul' le_rfl hB1
        _ = β ^ 2 * L ^ 2 := by field_simp
        _ < L * s * N := hBetaPowBound2
  exact ⟨hnn, hLp, hpBound, hIndexJ, hTwoLe, hBetaPowBound2, hBetaLBLt⟩

theorem coordSup_comp_perm4 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ n746359 w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem pairing_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [coordSup_comp_perm4]; rfl

theorem maxPairing_comp_perm2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pairing_comp_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [pairing_comp_perm]; simp
      _ ≤ f670928 D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
          (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem matchedBasic_comp_perm7 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem pairing_prod_le_nu_of_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0)
    (hNonzero : ∀ i, u i ≠ 0) (hNonneg6 : u 0 + u 1 ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hN : LocalConfiguration D w u) (h13 : w (u 1) < w (u 3))
    (hz : localValuationBound D w δ u = (f670928 D w u * o153732 D w u) ^ 7) (hpos : 0 < f670928 D w u * o153732 D w u)
    (hep : f670928 D w u ≤ pp D w u 1 3) :
    (f670928 D w u * o153732 D w u) ^ 7 ≤ nu2 w u (hAConditions D δ q u / u 0) := by
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2' := hNonzero 2
  have h3 := hNonzero 3
  have hPowBound : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hbs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hbs, Valuation.map_neg]
  have hPair2 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : n746359 w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (hPair2.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hqPos2 : w (u 0 / u 3) = w (u 1 / u 3) := by rw [map_div₀, map_div₀, hPair2]
  have hTwoLe7 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self hPowBound]
  have huZeroOne : w (u 0 / u 1) = 1 := by
    rw [map_div₀, hPair2, div_self ((Valuation.ne_zero_iff w).2 h1)]
  have hs1 : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hPowBound)]; exact h13
  have hBeta : 0 < w ((u 0 + u 1) / u 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero hNonneg6 h3))
  have hBetaAux19 : w ((u 0 + u 1) / u 3) < w (u 1 / u 3) := by
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right (zero_lt_iff.2 hPowBound)).2 hN.2.1
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (logDeriv2 D (u i) - logDeriv2 D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, logDeriv_div4 D (hNonzero i) (hNonzero j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hE : f670928 D w u = w (u 1 / u 3) * w (logDeriv2 D (u 1) - logDeriv2 D (u 3)) ^ 7 := by
    apply le_antisymm
    · rw [hpp, div_self h3, map_one, mul_one] at hep; exact hep
    · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
      rw [hpp, div_self h3, map_one, mul_one] at this; exact this
  have hn : o153732 D w u = max (w (u 1 / u 3) * w (u 1 / u 3) * w (logDeriv2 D (u 0) - logDeriv2 D (u 1)) ^ 7)
      (w (logDeriv2 D (u 2) - logDeriv2 D (u 3)) ^ 7) := by
    unfold o153732; rw [hpp, hpp, hqPos2, hTwoLe7, div_self h3, map_one, one_mul, one_mul]
  have hWeightedLogDeriv : u 2 * logDeriv2 D (u 2) = -(u 0 * logDeriv2 D (u 0) + u 1 * logDeriv2 D (u 1) + u 3 * logDeriv2 D (u 3)) := by
    rw [← deriv_eq_mul_logDeriv D h2', ← deriv_eq_mul_logDeriv D h0, ← deriv_eq_mul_logDeriv D h1,
      ← deriv_eq_mul_logDeriv D h3]
    have : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    rw [this, map_neg, map_add, map_add]
  have hLogDeriv : logDeriv2 D ((u 0 + u 1) / u 3) =
      (u 0 * logDeriv2 D (u 0) + u 1 * logDeriv2 D (u 1)) / (u 0 + u 1) - logDeriv2 D (u 3) := by
    rw [logDeriv_div4 D hNonneg6 h3, ← deriv_eq_mul_logDeriv D h0, ← deriv_eq_mul_logDeriv D h1, ← map_add]
    rfl
  have hPolyRel : u 2 / u 3 * (logDeriv2 D (u 2) - logDeriv2 D (u 3)) =
      -(u 0 / u 3 * (logDeriv2 D (u 0) - logDeriv2 D (u 1))) - (u 0 + u 1) / u 3 * (logDeriv2 D (u 1) - logDeriv2 D (u 3)) := by
    field_simp
    linear_combination hWeightedLogDeriv - logDeriv2 D (u 3) * hsum
  have hDBound6 : (u 0 + u 1) / u 3 * logDeriv2 D ((u 0 + u 1) / u 3) =
      -(u 2 / u 3 * (logDeriv2 D (u 2) - logDeriv2 D (u 3))) := by
    rw [hLogDeriv]
    field_simp
    linear_combination hWeightedLogDeriv - logDeriv2 D (u 3) * hsum
  have hB : w (logDeriv2 D (u 2) - logDeriv2 D (u 3)) ≤ max (w (u 1 / u 3) * w (logDeriv2 D (u 0) - logDeriv2 D (u 1)))
      (w ((u 0 + u 1) / u 3) * w (logDeriv2 D (u 1) - logDeriv2 D (u 3))) := by
    have := congrArg w hPolyRel
    rw [map_mul, hTwoLe7, one_mul] at this
    rw [this]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [Valuation.map_neg, map_mul, hqPos2]
    · rw [map_mul]
  have hFourK : pairMaxRatio w u = w (u 1 / u 3) := by
    unfold pairMaxRatio; rw [hnA, hPair2, max_self, h23, max_self, min_eq_left h13.le, map_div₀]
  unfold localValuationBound at hz
  have htLower := (le_max_of_le_left (le_max_right _ _)).trans hz.le
  have hjs := (le_max_of_le_right (le_max_right _ _)).trans hz.le
  rw [pow_le_pow_iff_left₀ zero_le zero_le (by norm_num), hnA, ← map_div₀, hFourK] at htLower
  rw [show symbolOrMinorSize D w δ u ^ 14 = (symbolOrMinorSize D w δ u ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)] at hjs
  have hJEq6 : symbolOrMinorSize D w δ u = w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 /
      w (u 1 / u 3) ^ 5 := by
    unfold symbolOrMinorSize
    simp only [hN, ↓reduceIte]
    rw [hnA, ← map_pow w (u 3), ← map_mul]
    have : (∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u 3 ^ 3 =
        ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 / (u 1 / u 3) ^ 5 *
          (u 0 / u 1 * (u 2 / u 3)) := by
      unfold scaledPairSumHalfSymbol; rw [Fin.prod_univ_four]; field_simp
    rw [this, map_mul, map_mul, huZeroOne, hTwoLe7, mul_one, mul_one, map_div₀, map_pow, map_pow]
  rw [hJEq6] at hjs
  obtain ⟨hnn, hLp, hpBound, hIndexJ, hTwoLe, hBetaPowBound2, hBetaLBLt⟩ :=
    gap_case_bounds hs1 hBeta hBetaAux19 hB hE hn hN.1 hpos htLower hjs
  have hLBound : logDeriv2 D (u 1) - logDeriv2 D (u 3) ≠ 0 := (Valuation.ne_zero_iff w).1 hLp.ne'
  have hNBound : logDeriv2 D (u 0) - logDeriv2 D (u 1) ≠ 0 := (Valuation.ne_zero_iff w).1 hpBound.ne'
  have hT : (u 0 + u 1) / u 3 * (logDeriv2 D ((u 0 + u 1) / u 3) - (logDeriv2 D (u 1) - logDeriv2 D (u 3))) =
      u 0 / u 3 * (logDeriv2 D (u 0) - logDeriv2 D (u 1)) := by
    rw [hLogDeriv]; field_simp; ring
  have hU : -u 1 / u 3 = -(u 1 / u 3) := neg_div _ _
  have hLogDerivRatio : logDeriv2 D (-u 1 / u 3) = logDeriv2 D (u 1) - logDeriv2 D (u 3) := by
    rw [hU, logDeriv_neg4, logDeriv_div4 D h1 h3]
  have hbNeZero : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hNonneg6 h3
  have hcNeZero : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hUne : -u 1 / u 3 ≠ 0 := by rw [hU]; exact neg_ne_zero.2 hcNeZero
  have hDerivVal3 : w ((u 0 + u 1) / u 3 * logDeriv2 D ((u 0 + u 1) / u 3)) = w (logDeriv2 D (u 2) - logDeriv2 D (u 3)) := by
    rw [hDBound6, Valuation.map_neg, map_mul, hTwoLe7, one_mul]
  have hDeltaNonneg : δ 0 = 0 := by
    have := hδ.mul 0 0
    simpa using this
  have hDeltaAux7 : w (δ (u 1 / u 3) + δ (-(u 1 / u 3))) ≤ w 2 * w (u 1 / u 3) := by
    have := hδ.add (u 1 / u 3) (-(u 1 / u 3))
    rw [add_neg_cancel, hDeltaNonneg, Valuation.map_neg, max_self,
      show (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) = -(δ (u 1 / u 3) + δ (-(u 1 / u 3))) by ring,
      Valuation.map_neg] at this
    simpa using this
  have hScaledIdentity : (u 0 + u 1) / u 3 * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (δ (u 1 / u 3) + δ (-(u 1 / u 3))) * D ((u 0 + u 1) / u 3) / (2 * (u 1 / u 3)) := by
    rw [hU]; unfold halfSymbol symbol; rw [map_neg]; field_simp; ring
  have hWeightAux4 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have hJLe : w ((u 0 + u 1) / u 3 * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (w (logDeriv2 D (u 2) - logDeriv2 D (u 3))) := by
    rw [hScaledIdentity]
    refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
    rw [map_div₀, map_mul, map_mul, deriv_eq_mul_logDeriv D hbNeZero, hDerivVal3,
      div_le_iff₀ (zero_lt_iff.2 (mul_ne_zero hWeightAux4 ((Valuation.ne_zero_iff w).2 hcNeZero)))]
    calc _ ≤ w 2 * w (u 1 / u 3) * w (logDeriv2 D (u 2) - logDeriv2 D (u 3)) := mul_le_mul' hDeltaAux7 le_rfl
      _ = w (logDeriv2 D (u 2) - logDeriv2 D (u 3)) * (w 2 * w (u 1 / u 3)) := mul_comm _ _
  set M := w (logDeriv2 D (u 1) - logDeriv2 D (u 3)) * w (u 1 / u 3) * w (logDeriv2 D (u 0) - logDeriv2 D (u 1)) with hM
  have hMBound : M ≠ 0 := (mul_pos (mul_pos hLp (hBeta.trans hBetaAux19)) hpBound).ne'
  have e1 : w (((u 0 + u 1) / u 3 * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_pow]
    rcases le_max_iff.1 hJLe with h | h
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt hIndexJ
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt hTwoLe
  have e2 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
      ((u 0 + u 1) / u 3 * logDeriv2 D ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_mul, map_pow (w) ((u 0 + u 1) / u 3 * logDeriv2 D ((u 0 + u 1) / u 3)), hDerivVal3]
    refine lt_of_le_of_lt ?_ hTwoLe
    refine mul_le_of_le_one_left' ?_
    rw [map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hUne)) 2)]
    exact hq.bound _
  have e3 : w (q ((u 0 + u 1) / u 3) * (logDeriv2 D (u 1) - logDeriv2 D (u 3)) ^ 2) < M := by
    rw [map_mul, map_pow]
    refine lt_of_le_of_lt ?_ hBetaPowBound2
    exact mul_le_mul' (hq.bound _) le_rfl
  have hEstimate12 : w ((u 0 + u 1) / u 3 * (logDeriv2 D (u 1) - logDeriv2 D (u 3)) *
      ((u 0 + u 1) / u 3 * logDeriv2 D ((u 0 + u 1) / u 3))) < M := by
    rw [map_mul, map_mul, hDerivVal3]; exact hBetaLBLt
  have hTEstimate : w ((u 0 + u 1) / u 3 * (logDeriv2 D (u 1) - logDeriv2 D (u 3)) *
      (logDeriv2 D ((u 0 + u 1) / u 3) - (logDeriv2 D (u 1) - logDeriv2 D (u 3)))) = M := by
    rw [show ∀ x y z : F, x * y * z = y * (x * z) from fun x y z => by ring, hT, map_mul, map_mul,
      hqPos2, hM, mul_assoc]
  have hnum : hAConditions D δ q u = ((u 0 + u 1) / u 3 * (logDeriv2 D (u 1) - logDeriv2 D (u 3)) *
      (logDeriv2 D ((u 0 + u 1) / u 3) - (logDeriv2 D (u 1) - logDeriv2 D (u 3))) +
      ((((u 0 + u 1) / u 3 * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
        q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * ((u 0 + u 1) / u 3 * logDeriv2 D ((u 0 + u 1) / u 3)) ^ 2 +
        q ((u 0 + u 1) / u 3) * (logDeriv2 D (u 1) - logDeriv2 D (u 3)) ^ 2) +
        (u 0 + u 1) / u 3 * (logDeriv2 D (u 1) - logDeriv2 D (u 3)) *
          ((u 0 + u 1) / u 3 * logDeriv2 D ((u 0 + u 1) / u 3)))) / (1 + (u 0 + u 1) / u 3) ^ 2 := by
    simp only [hAConditions, quadraticSymbol, hLogDerivRatio]
    congr 1
    field_simp
    ring
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [show 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) by field_simp; linear_combination hsum,
      Valuation.map_neg, hTwoLe7]
  have hHtBound : w (hAConditions D δ q u) = M := by
    rw [hnum, map_div₀, map_pow, h1b, one_pow, div_one, Valuation.map_add_eq_of_lt_left w, hTEstimate]
    rw [hTEstimate]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w e1 e2) e3) hEstimate12
  have hwMem8 : w ((logDeriv2 D (u 1) - logDeriv2 D (u 3)) * (u 0 / u 3 * (logDeriv2 D (u 0) - logDeriv2 D (u 1)))) = M := by
    rw [map_mul, map_mul, hqPos2, hM, mul_assoc]
  have hTNeZero : (logDeriv2 D (u 1) - logDeriv2 D (u 3)) * (u 0 / u 3 * (logDeriv2 D (u 0) - logDeriv2 D (u 1))) ≠ 0 :=
    mul_ne_zero hLBound (mul_ne_zero (div_ne_zero h0 h3) hNBound)
  have hr : w (hAConditions D δ q u /
      ((logDeriv2 D (u 1) - logDeriv2 D (u 3)) * (u 0 / u 3 * (logDeriv2 D (u 0) - logDeriv2 D (u 1))))) = 1 := by
    rw [map_div₀, hHtBound, hwMem8, div_self hMBound]
  have auxiliaryBlockCompatibility : (∏ i, u i) ^ 2 * (hAConditions D δ q u / u 0) ^ 7 / u 0 =
      (u 1 / u 3 * (logDeriv2 D (u 1) - logDeriv2 D (u 3)) ^ 7) *
        (u 0 / u 3 * (u 1 / u 3) * (logDeriv2 D (u 0) - logDeriv2 D (u 1)) ^ 7) * (u 2 / u 3) ^ 2 *
        (hAConditions D δ q u /
          ((logDeriv2 D (u 1) - logDeriv2 D (u 3)) * (u 0 / u 3 * (logDeriv2 D (u 0) - logDeriv2 D (u 1))))) ^ 7 := by
    rw [Fin.prod_univ_four]; field_simp
  unfold nu2
  rw [auxiliaryBlockCompatibility, map_mul, map_pow w (hAConditions D δ q u / _) 7, hr, one_pow, mul_one, map_mul,
    map_pow w (u 2 / u 3) 2, hTwoLe7, one_pow, mul_one, hE, hnn]
  apply le_of_eq
  simp only [map_mul, map_pow, hqPos2]

theorem false_of_controlled_lt_pairing_case (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type)
    [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hL : ActiveKeysBounded D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : LocalConfiguration D w u) (h13 : w (u 1) < w (u 3)) (hR : pairingGrowth D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoNe2 : (2 : F) ≠ 0 := two_ne_zero
  have hSum7 := hS K F D u hu w δ q h2 hδ hq
  have hDataZ : pairingGrowth D w δ u = localValuationBound D w δ u := hSum7.2.2 hnn
  have hpos : 0 < f670928 D w u * o153732 D w u := by
    refine zero_lt_iff.2 fun h0 => hSum7.1 ?_
    rw [hR, h0]; exact zero_pow (by norm_num)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; exact this
  have hPowBound : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 3)
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hsum, Valuation.map_neg]
  have hPair2 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : n746359 w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (hPair2.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (logDeriv2 D (u i) - logDeriv2 D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, logDeriv_div4 D (hu.ne i) (hu.ne j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hle : ∀ k, w (u k / u 3) ≤ 1 := fun k => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hPowBound), ← hnA]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have ha : ∀ i j, pp D w u i j ≤
      max (w (u i / u 3) * w (logDeriv2 D (u i) - logDeriv2 D (u 3)) ^ 7)
        (w (u j / u 3) * w (logDeriv2 D (u j) - logDeriv2 D (u 3)) ^ 7) := by
    intro i j
    rw [hpp]
    have hm : w (logDeriv2 D (u i) - logDeriv2 D (u j)) ≤
        max (w (logDeriv2 D (u i) - logDeriv2 D (u 3))) (w (logDeriv2 D (u j) - logDeriv2 D (u 3))) := by
      have := Valuation.map_sub w (logDeriv2 D (u i) - logDeriv2 D (u 3)) (logDeriv2 D (u j) - logDeriv2 D (u 3))
      rwa [sub_sub_sub_cancel_right] at this
    rcases le_max_iff.1 hm with h | h
    · refine le_max_of_le_left ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (logDeriv2 D (u i) - logDeriv2 D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u j / u 3) * (w (u i / u 3) * w (logDeriv2 D (u i) - logDeriv2 D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u i / u 3) * w (logDeriv2 D (u i) - logDeriv2 D (u 3)) ^ 7) := mul_le_mul' (hle j) le_rfl
        _ = _ := one_mul _
    · refine le_max_of_le_right ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (logDeriv2 D (u j) - logDeriv2 D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u i / u 3) * (w (u j / u 3) * w (logDeriv2 D (u j) - logDeriv2 D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u j / u 3) * w (logDeriv2 D (u j) - logDeriv2 D (u 3)) ^ 7) := mul_le_mul' (hle i) le_rfl
        _ = _ := one_mul _
  have hp3 : ∀ k, pp D w u k 3 = w (u k / u 3) * w (logDeriv2 D (u k) - logDeriv2 D (u 3)) ^ 7 := fun k => by
    rw [hpp, div_self (hu.ne 3), map_one, mul_one]
  have hak : ∀ k, w (u k / u 3) * w (logDeriv2 D (u k) - logDeriv2 D (u 3)) ^ 7 ≤
      max (max (pp D w u 1 3) (pp D w u 0 3)) (o153732 D w u) := by
    intro k
    rw [← hp3]
    rcases k with ⟨_ | _ | _ | _ | n, hn⟩
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
    · refine le_of_eq_of_le ?_ zero_le
      show pp D w u 3 3 = 0
      rw [hpp, sub_self]; simp
    · omega
  have hEVal : f670928 D w u ≤ max (pp D w u 1 3) (pp D w u 0 3) := by
    have h : f670928 D w u ≤ max (max (pp D w u 1 3) (pp D w u 0 3)) (o153732 D w u) :=
      Finset.sup_le fun c _ => (ha c.1 c.2).trans (max_le (hak _) (hak _))
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hnn)
  have hz : localValuationBound D w δ u = (f670928 D w u * o153732 D w u) ^ 7 := hDataZ.symm.trans hR
  rcases le_total (pp D w u 0 3) (pp D w u 1 3) with hc | hc
  · have hECompare : f670928 D w u ≤ pp D w u 1 3 := hEVal.trans (max_le le_rfl hc)
    have key := pairing_prod_le_nu_of_lt D w δ q u hTwoNe2 hu.ne (hu.off 0 1 (by decide)) hsum hδ hq hN h13 hz
      hpos hECompare
    have hLow4 := hL (Equiv.refl _) (hAConditions D δ q u / u 0) (Or.inl ⟨hN, rfl⟩)
    change nu2 w u (hAConditions D δ q u / u 0) < pairingGrowth D w δ u at hLow4
    rw [hR] at hLow4
    exact absurd key (not_le.2 hLow4)
  · have e0 : swap (0 : Fin 4) 1 0 = 1 := swap_apply_left _ _
    have e1 : swap (0 : Fin 4) 1 1 = 0 := swap_apply_right _ _
    have e2 : swap (0 : Fin 4) 1 2 = 2 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have e3 : swap (0 : Fin 4) 1 3 = 3 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have hNz2 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by rw [Function.comp_apply, e0]
    have hv1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by rw [Function.comp_apply, e1]
    have hVal : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by rw [Function.comp_apply, e3]
    have hSqrtPos := matchedBasic_comp_perm7 hu (swap (0 : Fin 4) 1)
    have hFEq7 : f670928 D w (u ∘ swap (0 : Fin 4) 1) = f670928 D w u := maxPairing_comp_perm2 D w u _
    have hOppositeEq : o153732 D w (u ∘ swap (0 : Fin 4) 1) = o153732 D w u := by
      unfold o153732
      rw [pairing_comp_perm, pairing_comp_perm, e0, e1, e2, e3, hpp 1 0, hpp 0 1,
        Valuation.map_sub_swap w (logDeriv2 D (u 1))]
      congr 1
      ac_rfl
    have hAbsNLe : LocalConfiguration D w (u ∘ swap (0 : Fin 4) 1) := by
      refine ⟨by rw [hFEq7, hOppositeEq]; exact hnn, ?_, ?_⟩
      · rw [hNz2, hv1, add_comm, hPair2]; exact hN.2.1
      · rw [hNz2, hv1, hVal, add_comm]; exact hN.2.2
    have hPermValEq : w ((u ∘ swap (0 : Fin 4) 1) 1) < w ((u ∘ swap (0 : Fin 4) 1) 3) := by
      rw [hv1, hVal, hPair2]; exact h13
    have hSApply := hS K F D (u ∘ swap (0 : Fin 4) 1) hSqrtPos w δ q h2 hδ hq
    have hValNe : localValuationBound D w δ (u ∘ swap (0 : Fin 4) 1) =
        (f670928 D w (u ∘ swap (0 : Fin 4) 1) * o153732 D w (u ∘ swap (0 : Fin 4) 1)) ^ 7 := by
      rw [← hSApply.2.2 hAbsNLe.1, hSum7.2.1 (swap (0 : Fin 4) 1), hR, hFEq7, hOppositeEq]
    have hProdAux14 : 0 < f670928 D w (u ∘ swap (0 : Fin 4) 1) * o153732 D w (u ∘ swap (0 : Fin 4) 1) := by
      rw [hFEq7, hOppositeEq]; exact hpos
    have hELeMax : f670928 D w (u ∘ swap (0 : Fin 4) 1) ≤ pp D w (u ∘ swap (0 : Fin 4) 1) 1 3 := by
      rw [hFEq7, pairing_comp_perm, e1, e3]; exact hEVal.trans (max_le hc le_rfl)
    have hEvalAux4 : (u ∘ swap (0 : Fin 4) 1) 0 + (u ∘ swap (0 : Fin 4) 1) 1 +
        (u ∘ swap (0 : Fin 4) 1) 2 + (u ∘ swap (0 : Fin 4) 1) 3 = 0 := by
      have := hSqrtPos.eq; rw [Fin.sum_univ_four] at this; exact this
    have key := pairing_prod_le_nu_of_lt D w δ q (u ∘ swap (0 : Fin 4) 1) hTwoNe2 hSqrtPos.ne
      (hSqrtPos.off 0 1 (by decide)) hEvalAux4 hδ hq hAbsNLe hPermValEq hValNe hProdAux14 hELeMax
    have hLow4 := hL (swap (0 : Fin 4) 1)
      (hAConditions D δ q (u ∘ swap (0 : Fin 4) 1) / (u ∘ swap (0 : Fin 4) 1) 0) (Or.inl ⟨hAbsNLe, rfl⟩)
    rw [hR, ← hFEq7, ← hOppositeEq] at hLow4
    exact absurd key (not_le.2 hLow4)

theorem coordSup_comp_perm5 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ n746359 w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ _)

theorem pairing_comp_perm3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [coordSup_comp_perm5]
  rfl

theorem maxPairing_comp_perm3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · show pp D w (u ∘ σ) c.1 c.2 ≤ f670928 D w u
    rw [pairing_comp_perm3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · show pp D w u c.1 c.2 ≤ f670928 D w (u ∘ σ)
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [pairing_comp_perm3]; simp
      _ ≤ f670928 D w (u ∘ σ) :=
          Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem matchedBasic_comp_perm8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (σ : Perm (Fin 4)) (hu : NondegenerateSolution D u) : NondegenerateSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem activeKeysBounded_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (σ : Perm (Fin 4))
    (hSigmaScale : pairingGrowth D w δ (u ∘ σ) = pairingGrowth D w δ u) (hL : ActiveKeysBounded D w δ q u) :
    ActiveKeysBounded D w δ q (u ∘ σ) := by
  intro τ E hE
  rw [hSigmaScale]
  exact hL (σ * τ) E hE


theorem false_of_controlled_gt_pairing_case (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type)
    [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hL : ActiveKeysBounded D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : LocalConfiguration D w u) (h31 : w (u 3) < w (u 1)) (hR : pairingGrowth D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  obtain ⟨-, hRs, -⟩ := hS K F D u hu w δ q h2 hδ hq
  have key : ∀ σ : Perm (Fin 4), σ 0 = 2 → σ 1 = 3 → σ 2 = 0 → σ 3 = 1 → False := by
    intro σ s0 s1 s2 hSumEstimate3
    have hu' := matchedBasic_comp_perm8 σ hu
    have hep := maxPairing_comp_perm3 D w u σ
    have hnn' : o153732 D w (u ∘ σ) = o153732 D w u := by
      unfold o153732
      rw [pairing_comp_perm3, pairing_comp_perm3, s0, s1, s2, hSumEstimate3]
      exact max_comm _ _
    have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    have hsum : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
      simp only [Function.comp_apply, s0, s1]
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]
    have hN' : LocalConfiguration D w (u ∘ σ) := by
      unfold LocalConfiguration at hN ⊢
      refine ⟨by rw [hnn', hep]; exact hnn, ?_, ?_⟩
      · rw [hsum]; simpa only [Function.comp_apply, s1] using hN.2.2
      · rw [hsum]; simpa only [Function.comp_apply, hSumEstimate3] using hN.2.1
    have hEstimate13_2 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
      simpa only [Function.comp_apply, s1, hSumEstimate3] using h31
    have hR' : pairingGrowth D w δ (u ∘ σ) = (f670928 D w (u ∘ σ) * o153732 D w (u ∘ σ)) ^ 7 := by
      rw [hRs σ, hep, hnn']; exact hR
    exact false_of_controlled_lt_pairing_case hA hS K F D (u ∘ σ) hu' w δ q h2 hδ hq (activeKeysBounded_comp_perm σ (hRs σ) hL)
      (by rw [hnn', hep]; exact hnn) hN' hEstimate13_2 hR'
  exact key (swap 0 2 * swap 1 3) (by decide) (by decide) (by decide) (by decide)

theorem logDeriv_div_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : logDeriv2 D (g / h) = D g / g - D h / h := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem logDeriv_neg5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2; rw [map_neg, neg_div_neg_eq]


theorem halfSymbol_neg_diff_le {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) :
    w (b * halfSymbol D δ (-x) b - b * halfSymbol D δ x b) ≤ w (D b) := by
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at this
    simpa using this
  have hs : w (δ (-x) + δ x) ≤ w 2 * w x := by
    have := hδ.add (-x) x
    rw [neg_add_cancel, h0, Valuation.map_neg, max_self,
      show (0 : F) - δ (-x) - δ x = -(δ (-x) + δ x) by ring, Valuation.map_neg] at this
    exact this
  have key : b * halfSymbol D δ (-x) b - b * halfSymbol D δ x b = -(δ (-x) + δ x) * D b / (2 * x) := by
    unfold halfSymbol symbol
    rw [map_neg]
    field_simp
    ring
  rw [key, map_div₀, map_mul, map_mul, Valuation.map_neg]
  have hpos : 0 < w 2 * w x := by
    exact mul_pos ((Valuation.pos_iff w).2 hTwoNe2) ((Valuation.pos_iff w).2 hx)
  rw [div_le_iff₀ hpos]
  calc w (δ (-x) + δ x) * w (D b) ≤ (w 2 * w x) * w (D b) := mul_le_mul' hs le_rfl
    _ = w (D b) * (w 2 * w x) := mul_comm _ _

theorem matched_correction_identities {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) :
    D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * logDeriv2 D (u 2 / u 3) ∧
    (u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3) =
      -(u 2 / u 3) * logDeriv2 D (u 2 / u 3) - u 0 / u 3 * logDeriv2 D (u 0 / u 1) ∧
    hAConditions D δ q u * (1 + (u 0 + u 1) / u 3) ^ 2 =
      ((u 0 + u 1) / u 3 * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * logDeriv2 D (u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      logDeriv2 D (u 1 / u 3) * (u 0 / u 3 * logDeriv2 D (u 0 / u 1)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hb : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp; linear_combination hsum
  have hDBound6 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * logDeriv2 D (u 2 / u 3) := by
    rw [hb, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold logDeriv2; field_simp
  have hrel : (u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3) =
      -(u 2 / u 3) * logDeriv2 D (u 2 / u 3) - u 0 / u 3 * logDeriv2 D (u 0 / u 1) := by
    rw [logDeriv_div_eq D h1 h3, logDeriv_div_eq D h2 h3, logDeriv_div_eq D h0 h1]
    field_simp
    linear_combination u 1 * u 3 * hD - u 1 * D (u 3) * hsum
  refine ⟨hDBound6, hrel, ?_⟩
  have hNonneg6 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have h1b : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    rw [hb]; intro h; apply h2; field_simp at h; linear_combination -h
  have hU : logDeriv2 D (-u 1 / u 3) = logDeriv2 D (u 1 / u 3) := by
    rw [neg_div, logDeriv_neg5]
  have hLogDeriv : logDeriv2 D ((u 0 + u 1) / u 3) = D ((u 0 + u 1) / u 3) / ((u 0 + u 1) / u 3) := rfl
  have hAux : D ((u 0 + u 1) / u 3) - (u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3) =
      u 0 / u 3 * logDeriv2 D (u 0 / u 1) := by
    rw [hDBound6, hrel]; ring
  unfold hAConditions quadraticSymbol
  simp only []
  rw [hU, hLogDeriv, div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  set b := (u 0 + u 1) / u 3
  set o := logDeriv2 D (u 1 / u 3)
  rw [← hAux]
  field_simp

theorem correction_valuation_eq {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : NondegenerateSolution D u)
    (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (hAtomCount2 : ∀ i, w (u i) = w (u 3)) (hb : w (u 0 + u 1) < w (u 3))
    (hrp : w (logDeriv2 D (u 2 / u 3)) ≤ w (logDeriv2 D (u 0 / u 1)))
    (hpe : w (logDeriv2 D (u 0 / u 1)) < w (logDeriv2 D (u 1 / u 3)))
    (hp0 : 0 < w (logDeriv2 D (u 0 / u 1)))
    (hx : w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 8 ≤
      w (logDeriv2 D (u 1 / u 3)) * w (logDeriv2 D (u 0 / u 1)) ^ 7) :
    w (hAConditions D δ q u) = w (logDeriv2 D (u 1 / u 3)) * w (logDeriv2 D (u 0 / u 1)) := by
  obtain ⟨hDBound6, hrel, hExp⟩ := matched_correction_identities D δ q u hu
  have h3 := hu.ne 3
  have hwThree : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hunit : ∀ i, w (u i / u 3) = 1 := fun i => by rw [map_div₀, hAtomCount2 i, div_self hwThree]
  set p := w (logDeriv2 D (u 0 / u 1)) with hp
  set r := w (logDeriv2 D (u 2 / u 3)) with hr
  set e := w (logDeriv2 D (u 1 / u 3)) with he
  set b := (u 0 + u 1) / u 3 with hbDef
  have hNonneg6 : b ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have hwb : w b < 1 := by
    rw [hbDef, map_div₀, div_lt_one₀ ((Valuation.pos_iff w).2 h3)]; exact hb
  have hValOneAddB : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have he0 : 0 < e := lt_trans hp0 hpe
  have hep : 0 < e * p := mul_pos he0 hp0
  have hDerivVal3 : w (D b) = r := by
    rw [hDBound6, map_mul, Valuation.map_neg, hunit 2, one_mul]
  have hbe : w b * e ≤ p := by
    rw [he, ← map_mul, hrel]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, hunit 2, one_mul]; exact hrp
    · rw [map_mul, hunit 0, one_mul]
  have hpp : p * p < e * p := mul_lt_mul_of_pos_right hpe hp0
  have hrSq : r * r < e * p := lt_of_le_of_lt (mul_le_mul' hrp hrp) hpp
  have hx2 : w (b * halfSymbol D δ (u 1 / u 3) b) ^ 2 < e * p := by
    refine lt_of_pow_lt_pow_left₀ 4 zero_le ?_
    rw [← pow_mul]
    refine lt_of_le_of_lt hx ?_
    have h3 : p ^ 3 < e ^ 3 := pow_lt_pow_left₀ hpe zero_le (by norm_num)
    have hpos : 0 < e * p ^ 4 := mul_pos he0 (pow_pos hp0 4)
    calc e * p ^ 7 = (e * p ^ 4) * p ^ 3 := by rw [mul_assoc, ← pow_add]
      _ < (e * p ^ 4) * e ^ 3 := mul_lt_mul_of_pos_left h3 hpos
      _ = (e * p) ^ 4 := by
        rw [mul_pow]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hValBound4 : w (b * halfSymbol D δ (-u 1 / u 3) b) ^ 2 < e * p := by
    have hd := halfSymbol_neg_diff_le D w δ hδ (x := u 1 / u 3) (div_ne_zero (hu.ne 1) h3) hNonneg6
    rw [hDerivVal3] at hd
    have hle : w (b * halfSymbol D δ (-u 1 / u 3) b) ≤ max (w (b * halfSymbol D δ (u 1 / u 3) b)) r := by
      have : b * halfSymbol D δ (-u 1 / u 3) b =
          (b * halfSymbol D δ (-(u 1 / u 3)) b - b * halfSymbol D δ (u 1 / u 3) b) + b * halfSymbol D δ (u 1 / u 3) b := by
        rw [neg_div]; ring
      rw [this]
      refine le_trans (Valuation.map_add w _ _) (max_le (le_max_of_le_right hd) (le_max_left _ _))
    rw [pow_two]
    rcases le_max_iff.1 hle with h | h
    · refine lt_of_le_of_lt (mul_le_mul' h h) ?_
      rw [← pow_two]; exact hx2
    · exact lt_of_le_of_lt (mul_le_mul' h h) hrSq
  have hqLower : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
    have hU : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, hunit 1]
    rw [map_div₀, map_pow, hU, one_pow, div_one]
    simpa [hU] using hq.bound (-u 1 / u 3)
  have hUpperBound : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2) < e * p := by
    rw [map_mul, map_pow, hDerivVal3]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le hqLower) ?_
    rw [pow_two]; exact hrSq
  have hTCube : w (q b * logDeriv2 D (u 1 / u 3) ^ 2) < e * p := by
    rw [map_mul, map_pow, ← he]
    calc w (q b) * e ^ 2 ≤ w b ^ 2 * e ^ 2 := mul_le_mul' (hq.bound b) le_rfl
      _ = (w b * e) * (w b * e) := by rw [← mul_pow, pow_two]
      _ ≤ p * p := mul_le_mul' hbe hbe
      _ < e * p := hpp
  have hFourLe : w (b * logDeriv2 D (u 1 / u 3) * D b) < e * p := by
    rw [map_mul, map_mul, ← he, hDerivVal3]
    exact lt_of_le_of_lt (mul_le_mul' hbe hrp) hpp
  have hT1 : w ((b * halfSymbol D δ (-u 1 / u 3) b) ^ 2) < e * p := by rw [map_pow]; exact hValBound4
  have hL : w (logDeriv2 D (u 1 / u 3) * (u 0 / u 3 * logDeriv2 D (u 0 / u 1))) = e * p := by
    rw [map_mul, map_mul, hunit 0, one_mul]
  have hR : w ((b * halfSymbol D δ (-u 1 / u 3) b) ^ 2 + q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2 +
      q b * logDeriv2 D (u 1 / u 3) ^ 2 + b * logDeriv2 D (u 1 / u 3) * D b) < e * p :=
    lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt hT1 hUpperBound)) hTCube)) hFourLe)
  have hsum := congrArg w hExp
  rw [map_mul, map_pow, hValOneAddB, one_pow, mul_one, Valuation.map_add_eq_of_lt_right w (hL ▸ hR),
    hL] at hsum
  exact hsum

theorem auxRadius_eq_halfSymbol_pow {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0)
    (hN : LocalConfiguration D w u) (hAtomCount2 : ∀ i, w (u i) = w (u 3)) (hnA : n746359 w u = w (u 3)) :
    symbolOrMinorSize D w δ u = w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
  have hNonneg : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero 3)
  unfold symbolOrMinorSize
  simp only [hN, ↓reduceIte]
  have hj : scaledPairSumHalfSymbol D δ u = (u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
    unfold scaledPairSumHalfSymbol; field_simp [hNonzero 1, hNonzero 3]
  rw [hj, Fin.prod_univ_four, map_mul, map_pow, map_div₀, map_mul, map_mul, map_mul,
    hAtomCount2 0, hAtomCount2 1, hAtomCount2 2, hnA, div_pow]
  generalize w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) = X
  generalize w (u 3) = A at *
  field_simp

theorem nu_div_eq_of_equal_valuations {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (E : F)
    (hNonzero : ∀ i, u i ≠ 0) (hAtomCount2 : ∀ i, w (u i) = w (u 3)) :
    nu2 w u (E / u 0) = (w E ^ 7) ^ 7 := by
  have hNonneg : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero 3)
  unfold nu2
  rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
    map_mul, hAtomCount2 0, hAtomCount2 1, hAtomCount2 2]
  congr 1
  generalize w E = X
  generalize w (u 3) = A at *
  field_simp

theorem radius_le_nu_eq_case {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : NondegenerateSolution D u)
    (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hN : LocalConfiguration D w u) (h13 : w (u 1) = w (u 3))
    (hrp : w (logDeriv2 D (u 2 / u 3)) ≤ w (logDeriv2 D (u 0 / u 1)))
    (hDataZ : pairingGrowth D w δ u = localValuationBound D w δ u) (hR : pairingGrowth D w δ u = (f670928 D w u * o153732 D w u) ^ 7)
    (hRBound : pairingGrowth D w δ u ≠ 0) :
    pairingGrowth D w δ u ≤ nu2 w u (hAConditions D δ q u / u 0) := by
  have hNonzero : ∀ i, u i ≠ 0 := hu.ne
  have hSum23Eq : u 0 + u 1 = -(u 2 + u 3) := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hSum23Eq, Valuation.map_neg]
  have hPair2 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hAtomCount2 : ∀ i, w (u i) = w (u 3) := by
    intro i; fin_cases i
    · exact hPair2.trans h13
    · exact h13
    · exact h23
    · rfl
  set A := w (u 3) with hADef
  have hNonneg : A ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero 3)
  have hnA : n746359 w u = A := by
    refine le_antisymm (Finset.sup_le fun i _ => (hAtomCount2 i).le) ?_
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
  have hpp : ∀ i j, pp D w u i j = w (logDeriv2 D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, hAtomCount2 i, hAtomCount2 j, hnA, pow_two, mul_comm (A * A),
      mul_div_assoc, div_self (mul_ne_zero hNonneg hNonneg), mul_one]
  set p := w (logDeriv2 D (u 0 / u 1)) with hp
  set r := w (logDeriv2 D (u 2 / u 3)) with hr
  set e := w (logDeriv2 D (u 1 / u 3)) with he
  have hl : ∀ i j, logDeriv2 D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => logDeriv_div_eq D (hNonzero i) (hNonzero j)
  have hc : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max e (max p r) := by
    intro i; fin_cases i
    · have : D (u 0) / u 0 - D (u 3) / u 3 = logDeriv2 D (u 0 / u 1) + logDeriv2 D (u 1 / u 3) := by
        rw [hl, hl]; ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this]
      exact le_trans (Valuation.map_add w _ _)
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    · simp only [Fin.mk_one, Fin.isValue]
      rw [← hl]; exact le_max_left _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [← hl]; exact le_max_of_le_right (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]
      exact zero_le
  have imported_bound_spec : ∀ i j, w (logDeriv2 D (u i / u j)) ≤ max e (max p r) := by
    intro i j
    rw [hl, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (hc i) (hc j))
  have hM : max e (max p r) = max e p := by rw [max_eq_left hrp]
  have hnn : o153732 D w u = p ^ 7 := by
    unfold o153732; rw [hpp, hpp]; exact max_eq_left (pow_le_pow_left₀ zero_le hrp 7)
  have hELe8 : f670928 D w u ≤ (max e p) ^ 7 := by
    refine Finset.sup_le fun c _ => ?_
    rw [hpp, ← hM]
    exact pow_le_pow_left₀ zero_le (imported_bound_spec _ _) 7
  have hpe : p < e := by
    have h1 : p ^ 7 < (max e p) ^ 7 := hnn ▸ lt_of_lt_of_le hN.1 hELe8
    have h2 := lt_of_pow_lt_pow_left₀ 7 zero_le h1
    rcases lt_max_iff.1 h2 with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have hep : f670928 D w u ≤ e ^ 7 := by rw [← max_eq_left hpe.le]; exact hELe8
  have hScaleEstimate13 : e ^ 7 ≤ f670928 D w u := by
    rw [← hpp 1 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
  have hp0 : 0 < p := by
    refine zero_lt_iff.2 fun h => hRBound ?_
    rw [hR, hnn, h]; simp
  have hFourK : pairMaxRatio w u = 1 := by
    unfold pairMaxRatio
    rw [hnA, hAtomCount2 0, hAtomCount2 1, hAtomCount2 2, ← hADef]
    simp only [max_self, min_self]
    exact div_self hNonneg
  set X := w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) with hX
  have hjs : symbolOrMinorSize D w δ u = X ^ 7 := auxRadius_eq_halfSymbol_pow D w δ u hNonzero hN hAtomCount2 hnA
  have hPowEightLe3 : X ^ 8 ≤ e * p ^ 7 := by
    have hz : (pairMaxRatio w u * f670928 D w u) ^ 6 * symbolOrMinorSize D w δ u ^ 8 ≤ pairingGrowth D w δ u := by
      rw [hDataZ]; unfold localValuationBound; exact le_max_of_le_right (le_max_left _ _)
    rw [hFourK, one_mul, hjs, hR, hnn] at hz
    have hpos : 0 < f670928 D w u ^ 6 := pow_pos (lt_of_lt_of_le (pow_pos (lt_trans hp0 hpe) 7) hScaleEstimate13) 6
    have h1 : (X ^ 8) ^ 7 ≤ (e * p ^ 7) ^ 7 := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc f670928 D w u ^ 6 * (X ^ 8) ^ 7 = f670928 D w u ^ 6 * (X ^ 7) ^ 8 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (f670928 D w u * p ^ 7) ^ 7 := hz
        _ = f670928 D w u ^ 6 * (f670928 D w u * (p ^ 7) ^ 7) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ f670928 D w u ^ 6 * (e ^ 7 * (p ^ 7) ^ 7) := mul_le_mul' le_rfl (mul_le_mul' hep le_rfl)
        _ = f670928 D w u ^ 6 * (e * p ^ 7) ^ 7 := by rw [mul_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h1
  have hAllValEq : ∀ i, w (u i) = w (u 3) := hAtomCount2
  have hKey5 := correction_valuation_eq D w δ q u hu hδ hq hAllValEq hN.2.2 hrp hpe hp0 hPowEightLe3
  have hUnit : nu2 w u (hAConditions D δ q u / u 0) = ((e * p) ^ 7) ^ 7 := by
    rw [nu_div_eq_of_equal_valuations w u _ hNonzero hAtomCount2, hKey5]
  rw [hUnit, hR, hnn]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [mul_pow]
  exact mul_le_mul' hep le_rfl

theorem matchedBasic_comp_perm9 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j h => hu.off (σ i) (σ j) (σ.injective.ne h)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem coordSup_comp_perm6 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem pairing_comp_perm4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [coordSup_comp_perm6]; rfl

theorem maxPairing_comp_perm4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · rw [pairing_comp_perm4]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pairing_comp_perm4] using this

theorem false_of_controlled_eq_pairing_case (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type)
    [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hL : ActiveKeysBounded D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : LocalConfiguration D w u) (h13 : w (u 1) = w (u 3)) (hR : pairingGrowth D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  have hSum7 := hS K F D u hu w δ q h2 hδ hq
  have hRBound : pairingGrowth D w δ u ≠ 0 := hSum7.1
  have hDataZ : pairingGrowth D w δ u = localValuationBound D w δ u := hSum7.2.2 hnn
  by_cases hrp : w (logDeriv2 D (u 2 / u 3)) ≤ w (logDeriv2 D (u 0 / u 1))
  · have hTailBound := radius_le_nu_eq_case D w δ q u hu hδ hq hN h13 hrp hDataZ hR hRBound
    have hLow4 := hL (Equiv.refl _) (hAConditions D δ q u / u 0)
      (Or.inl ⟨by simpa using hN, by simp⟩)
    simp only [Equiv.coe_refl, Function.comp_id] at hLow4
    exact absurd hTailBound (not_le.2 hLow4)
  · set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
    have hSigma : σ 0 = 2 := by decide
    have hσ1 : σ 1 = 3 := by decide
    have hσ2 : σ 2 = 0 := by decide
    have hSigmaCube : σ 3 = 1 := by decide
    have hNz2 : (u ∘ σ) 0 = u 2 := by simp [hSigma]
    have hv1 : (u ∘ σ) 1 = u 3 := by simp [hσ1]
    have hVSpec3 : (u ∘ σ) 2 = u 0 := by simp [hσ2]
    have hVal : (u ∘ σ) 3 = u 1 := by simp [hSigmaCube]
    have hvs : NondegenerateSolution D (u ∘ σ) := matchedBasic_comp_perm9 hu σ
    have hSApply := hS K F D (u ∘ σ) hvs w δ q h2 hδ hq
    have hR2 : pairingGrowth D w δ (u ∘ σ) = pairingGrowth D w δ u := hSum7.2.1 σ
    have hFEq7 : f670928 D w (u ∘ σ) = f670928 D w u := maxPairing_comp_perm4 D w u σ
    have hOppositeEq : o153732 D w (u ∘ σ) = o153732 D w u := by
      unfold o153732; rw [pairing_comp_perm4, pairing_comp_perm4, hSigma, hσ1, hσ2, hSigmaCube]
      exact max_comm _ _
    have hSum23Eq : u 0 + u 1 = -(u 2 + u 3) := by
      have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
      linear_combination hsum
    have hbw : w (u 2 + u 3) = w (u 0 + u 1) := by rw [hSum23Eq, Valuation.map_neg]
    have hAbsNLe : LocalConfiguration D w (u ∘ σ) := by
      refine ⟨by rw [hFEq7, hOppositeEq]; exact hnn, ?_, ?_⟩
      · rw [hNz2, hv1, hbw]; exact h13 ▸ hN.2.1
      · rw [hNz2, hv1, hVal, hbw]; exact hN.2.1
    have hPermValEq : w ((u ∘ σ) 1) = w ((u ∘ σ) 3) := by rw [hv1, hVal]; exact h13.symm
    have hPermLogDerivLe : w (logDeriv2 D ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ w (logDeriv2 D ((u ∘ σ) 0 / (u ∘ σ) 1)) := by
      rw [hNz2, hv1, hVSpec3, hVal]; exact (not_le.1 hrp).le
    have hTailBound := radius_le_nu_eq_case D w δ q (u ∘ σ) hvs hδ hq hAbsNLe hPermValEq hPermLogDerivLe
      (hSApply.2.2 (by rw [hFEq7, hOppositeEq]; exact hnn)) (by rw [hR2, hR, hFEq7, hOppositeEq]) (hR2 ▸ hRBound)
    have hLow4 := hL σ (hAConditions D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨hAbsNLe, rfl⟩)
    rw [hR2] at hTailBound
    exact absurd hTailBound (not_le.2 hLow4)

theorem logDeriv_div2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem logDeriv_neg2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem halfSymbol_eq_logDeriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    halfSymbol D δ g h = (δ g / g * logDeriv2 D h - δ h / h * logDeriv2 D g) / 2 := by
  unfold halfSymbol symbol logDeriv2
  field_simp

theorem delta_zero2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) :
    δ 0 = 0 := by
  have h := hδ.mul 0 0
  simp only [mul_zero, map_zero, zero_mul, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem delta_one_le2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem half_combination_le_max {F : Type} [Field F] {w : Valuation F Γ} (hTwoNe2 : (2 : F) ≠ 0)
    {e1 e2 one_le_I_one three_le_two_pow_I_one : F} (h1 : w e1 ≤ w 2) (h2 : w e2 ≤ w 2) :
    w ((e1 * one_le_I_one + e2 * three_le_two_pow_I_one) / 2) ≤ max (w one_le_I_one) (w three_le_two_pow_I_one) := by
  have hWeightAux4 : 0 < w 2 := (Valuation.pos_iff w).2 hTwoNe2
  rw [map_div₀, div_le_iff₀ hWeightAux4]
  refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) h1
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) h2

theorem halfSymbol_neg_neg_sub_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (hTwoNe2 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (halfSymbol D δ (-x) (-y) - halfSymbol D δ x y) ≤ max (w (logDeriv2 D x)) (w (logDeriv2 D y)) := by
  have e : halfSymbol D δ (-x) (-y) - halfSymbol D δ x y =
      ((δ (-y) + δ y) / y * logDeriv2 D x + (-(δ (-x) + δ x) / x) * logDeriv2 D y) / 2 := by
    rw [halfSymbol_eq_logDeriv D δ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy), halfSymbol_eq_logDeriv D δ hx hy,
      logDeriv_neg2, logDeriv_neg2]
    field_simp
    ring
  have hn : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / z) ≤ w 2 := by
    intro z hz
    have h := hδ.add z (-z)
    rw [add_neg_cancel, delta_zero2 hδ, Valuation.map_neg, max_self] at h
    rw [show (0 : F) - δ z - δ (-z) = -(δ (-z) + δ z) by ring, Valuation.map_neg] at h
    have hz' : 0 < w z := (Valuation.pos_iff w).2 hz
    rw [map_div₀, div_le_iff₀ hz']
    exact h
  rw [e]
  refine half_combination_le_max hTwoNe2 (hn y hy) ?_
  rw [neg_div, Valuation.map_neg]
  exact hn x hx

theorem halfSymbol_inv_add_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (hTwoNe2 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (halfSymbol D δ (1 / A) (B / A) + halfSymbol D δ A B) ≤ max (w (logDeriv2 D (B / A))) (w (logDeriv2 D A)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB hA
  have e : halfSymbol D δ (1 / A) (B / A) + halfSymbol D δ A B =
      ((A * δ (1 / A) + δ A / A) * logDeriv2 D (B / A) +
        (δ (B / A) / (B / A) + δ A / A - δ B / B) * logDeriv2 D A) / 2 := by
    rw [halfSymbol_eq_logDeriv D δ (one_div_ne_zero hA) hBA, halfSymbol_eq_logDeriv D δ hA hB,
      logDeriv_div2 D one_ne_zero hA, logDeriv_div2 D hB hA]
    have h1 : logDeriv2 D (1 : F) = 0 := by unfold logDeriv2; simp
    rw [h1]
    field_simp
    ring
  rw [e]
  have hwAux5 : 0 < w A := (Valuation.pos_iff w).2 hA
  have hwB : 0 < w B := (Valuation.pos_iff w).2 hB
  refine half_combination_le_max hTwoNe2 ?_ ?_
  · have h := hδ.mul A (1 / A)
    rw [mul_one_div_cancel hA, map_div₀, map_one, mul_one_div_cancel hwAux5.ne', mul_one] at h
    have e2 : A * δ (1 / A) + δ A / A = δ 1 - (δ 1 - A * δ (1 / A) - 1 / A * δ A) := by ring
    rw [e2]
    refine le_trans (Valuation.map_sub w _ _) (max_le (delta_one_le2 hδ) h)
  · have h := hδ.mul (B / A) A
    rw [div_mul_cancel₀ B hA, map_div₀, div_mul_cancel₀ _ hwAux5.ne'] at h
    have e2 : δ (B / A) / (B / A) + δ A / A - δ B / B =
        -((δ B - B / A * δ A - A * δ (B / A)) / B) := by
      field_simp
      ring
    rw [e2, Valuation.map_neg, map_div₀, div_le_iff₀ hwB]
    exact h

theorem tripleForm_le_max_sq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : QuadraticCorrectionBounds w δ q) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    w (quadraticSymbol D δ q g h) ≤ max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h))) ^ 2 := by
  set m := max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h)))
  have hj : w (halfSymbol D δ g h) ≤ m := le_max_left _ _
  have hg' : w (logDeriv2 D g) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (logDeriv2 D h) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hqLower : ∀ z : F, z ≠ 0 → w (q z / z ^ 2) ≤ 1 := by
    intro z hz
    have hz2 : 0 < w z ^ 2 := pow_pos ((Valuation.pos_iff w).2 hz) 2
    rw [map_div₀, map_pow, div_le_iff₀ hz2, one_mul]
    exact hq.bound z
  unfold quadraticSymbol
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hj 2
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (hqLower g hg) (pow_le_pow_left₀ zero_le hh' 2)
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (hqLower h hk) (pow_le_pow_left₀ zero_le hg' 2)
  · rw [map_mul, pow_two]; exact mul_le_mul' hg' hh'

theorem nu_lower_bound_unbalanced {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hNonzero : ∀ i, v i ≠ 0) (hTwoNe2 : (2 : F) ≠ 0)
    (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (a s X : Γ) (ha : 0 < a) (hArith2 : w (v 2) = a)
    (h3a : w (v 3) = a) (h0 : w (v 0) ≤ s * a) (h1 : w (v 1) ≤ s * a) (hs : s < 1) (hX : 0 < X)
    (hK : (w (v 0) * w (v 1) * w (halfSymbol D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 / a ^ 2) ^ 2 ≤ X)
    (hP03 : (s * (w (v 0) * a * w (logDeriv2 D (v 0 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (hCombo13Eq : (s * (w (v 1) * a * w (logDeriv2 D (v 1 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (hP : X ≤ (w (v 1) * a * w (logDeriv2 D (v 1 / v 3)) ^ 7 / a ^ 2) *
      (w (v 0) * w (v 1) * w (logDeriv2 D (v 0 / v 1)) ^ 7 / a ^ 2))
    (h23 : w (logDeriv2 D (v 2 / v 3)) < w (logDeriv2 D (v 0 / v 1))) :
    X ^ 7 ≤ nu2 w v (v 0 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
      logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2) := by
  have hx0 : 0 < w (v 0) := (Valuation.pos_iff w).2 (hNonzero 0)
  have hx1 : 0 < w (v 1) := (Valuation.pos_iff w).2 (hNonzero 1)
  have hVal : v 3 ≠ 0 := hNonzero 3
  set x0 := w (v 0) with hXZeroDef3
  set x1 := w (v 1) with hxOne
  set first_offset_add_width_le_q_one := w (logDeriv2 D (v 1 / v 3)) with hXDef8
  set hBlock01Val := w (logDeriv2 D (v 0 / v 1)) with hYDef6
  set valRatio03 := w (logDeriv2 D (v 0 / v 3)) with hZDef4
  set adjoinRingHom := w (halfSymbol D δ (v 1 / v 3) (v 0 / v 3)) with hSymbolDef2
  set hNonneg33 := x1 * a * first_offset_add_width_le_q_one ^ 7 / a ^ 2 with hScaleDef5
  set pairValue := x0 * x1 * hBlock01Val ^ 7 / a ^ 2 with hPairValueDef
  have hProdPos : 0 < hNonneg33 * pairValue := lt_of_lt_of_le hX hP
  have hRatio13_2 : 0 < first_offset_add_width_le_q_one := by
    refine zero_lt_iff.2 fun h => (left_ne_zero_of_mul hProdPos.ne') ?_
    rw [hScaleDef5, h]; simp
  have hVal01 : 0 < hBlock01Val := by
    refine zero_lt_iff.2 fun h => (right_ne_zero_of_mul hProdPos.ne') ?_
    rw [hPairValueDef, h]; simp
  set c := x0 * x1 ^ 2 * a ^ 4 with hcd
  have hΦ : c * (first_offset_add_width_le_q_one * hBlock01Val / a) ^ 7 = hNonneg33 * pairValue := by
    rw [hcd, hScaleDef5, hPairValueDef]
    field_simp
  have key : ∀ y : Γ, c * y ^ 7 < X → y < first_offset_add_width_le_q_one * hBlock01Val / a := by
    intro y hy
    by_contra hc
    push Not at hc
    have := mul_le_mul' (le_refl c) (pow_le_pow_left₀ zero_le hc 7)
    rw [hΦ] at this
    exact absurd (lt_of_lt_of_le hy (hP.trans this)) (lt_irrefl _)
  have hxa : x0 / a ≤ s := (div_le_iff₀ ha).2 h0
  have hRpowLower : x1 / a ≤ s := (div_le_iff₀ ha).2 h1
  have hSPow6 : s ^ 6 * X < X := mul_lt_of_lt_one_left hX (pow_lt_one₀ zero_le hs (by norm_num))
  set combinedGeneratorSystem := logDeriv2 D (v 1 / v 3) * logDeriv2 D (v 0 / v 1) / v 2 with hGeneratorTwo
  have hmn : w combinedGeneratorSystem = first_offset_add_width_le_q_one * hBlock01Val / a := by
    rw [hGeneratorTwo, map_div₀, map_mul, hArith2]
  have hE : v 0 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2 =
      combinedGeneratorSystem + (logDeriv2 D (v 1 / v 3) * logDeriv2 D (v 2 / v 3) / v 2 +
        v 0 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) := by
    rw [hGeneratorTwo]; unfold sumLogDerivRatios; ring
  have hr1 : w (logDeriv2 D (v 1 / v 3) * logDeriv2 D (v 2 / v 3) / v 2) < w combinedGeneratorSystem := by
    rw [hmn, map_div₀, map_mul, hArith2]
    set hBlock23Val := w (logDeriv2 D (v 2 / v 3))
    show first_offset_add_width_le_q_one * hBlock23Val / a < first_offset_add_width_le_q_one * hBlock01Val / a
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h23 hRatio13_2) (inv_pos.2 ha)
  have hHeightBound3 : auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) = quadraticSymbol D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    unfold auxiliaryExpression
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div]
  have hjn : w (halfSymbol D δ (-(v 1 / v 3)) (-(v 0 / v 3))) ≤ max adjoinRingHom (max first_offset_add_width_le_q_one valRatio03) := by
    have e := halfSymbol_neg_neg_sub_le D hδ hTwoNe2 (div_ne_zero (hNonzero 1) hVal) (div_ne_zero (hNonzero 0) hVal)
    rw [show halfSymbol D δ (-(v 1 / v 3)) (-(v 0 / v 3)) = (halfSymbol D δ (-(v 1 / v 3)) (-(v 0 / v 3)) -
      halfSymbol D δ (v 1 / v 3) (v 0 / v 3)) + halfSymbol D δ (v 1 / v 3) (v 0 / v 3) by ring]
    exact le_trans (Valuation.map_add w _ _)
      (max_le (le_trans e (le_max_right _ _)) (le_max_left _ _))
  have hBoundAux5 : w (auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2)) ≤ max adjoinRingHom
      (max first_offset_add_width_le_q_one valRatio03) ^ 2 := by
    rw [hHeightBound3]
    refine le_trans (tripleForm_le_max_sq D hq (neg_ne_zero.2 (div_ne_zero (hNonzero 1) hVal))
      (neg_ne_zero.2 (div_ne_zero (hNonzero 0) hVal))) (pow_le_pow_left₀ zero_le ?_ 2)
    rw [logDeriv_neg2, logDeriv_neg2]
    exact max_le hjn
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have hPointwise : ∀ t : Γ, c * (x0 * t ^ 2 / a ^ 2) ^ 7 < X → x0 * t ^ 2 / a ^ 2 < w combinedGeneratorSystem := by
    intro t ht; rw [hmn]; exact key _ ht
  have hmax : x0 * max adjoinRingHom (max first_offset_add_width_le_q_one valRatio03) ^ 2 / a ^ 2 < w combinedGeneratorSystem := by
    rcases max_choice adjoinRingHom (max first_offset_add_width_le_q_one valRatio03) with hm | hm <;> rw [hm]
    · refine hPointwise _ (lt_of_le_of_lt ?_ hSPow6)
      have e : c * (x0 * adjoinRingHom ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * (x0 * x1 * adjoinRingHom ^ 7 / a ^ 2) ^ 2 := by
        rw [hcd]; field_simp
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) hK
    · rcases max_choice first_offset_add_width_le_q_one valRatio03 with hm' | hm' <;> rw [hm'] <;>
        refine hPointwise _ (lt_of_le_of_lt ?_ hSPow6)
      · have e : c * (x0 * first_offset_add_width_le_q_one ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * ((x0 / a) * hNonneg33) ^ 2 := by
          rw [hcd, hScaleDef5]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ hCombo13Eq)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hxa le_rfl) 2
      · have e : c * (x0 * valRatio03 ^ 2 / a ^ 2) ^ 7 =
            (x0 / a) ^ 6 * ((x1 / a) * (x0 * a * valRatio03 ^ 7 / a ^ 2)) ^ 2 := by
          rw [hcd]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ hP03)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hRpowLower le_rfl) 2
  have hR5 : w (v 0 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) < w combinedGeneratorSystem := by
    refine lt_of_le_of_lt ?_ hmax
    rw [map_div₀, map_mul, map_pow, hArith2, div_le_iff₀ (pow_pos ha 2),
      div_mul_cancel₀ _ (pow_pos ha 2).ne']
    exact mul_le_mul' le_rfl hBoundAux5
  have hw : w (v 0 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2) =
      w combinedGeneratorSystem := by
    rw [hE]
    exact Valuation.map_add_eq_of_lt_left w (Valuation.map_add_lt w hr1 hR5)
  unfold nu2
  refine pow_le_pow_left₀ zero_le (le_trans hP (le_of_eq ?_)) 7
  rw [map_div₀, map_mul, map_pow, map_pow, hw, hmn, Fin.prod_univ_four, map_mul, map_mul, map_mul,
    hArith2, h3a, ← hΦ, hcd]
  field_simp
  rfl

theorem le_of_pow_seven_le2 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_not_gt fun hc => absurd h (not_le.2 (pow_lt_pow_left₀ hc zero_le (by norm_num)))

theorem coordSup_eq_of_attained {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (a : Γ)
    (hle : ∀ i, w (v i) ≤ a) (k : Fin 4) (hk : w (v k) = a) : n746359 w v = a :=
  le_antisymm (Finset.sup_le fun i _ => hle i)
    (hk ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k))

theorem halfSymbol_antisymm2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : halfSymbol D δ g h = -halfSymbol D δ h g := by
  unfold halfSymbol symbol
  rw [mul_comm h g]
  ring

theorem pairing_self2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) (hi : u i ≠ 0) : pp D w u i i = 0 := by
  unfold pp logDeriv2
  rw [div_self hi]
  simp

theorem pairing_symm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u j i = pp D w u i j := by
  unfold pp
  have e : logDeriv2 D (u j / u i) = -logDeriv2 D (u i / u j) := by
    rw [logDeriv_div2 D hj hi, logDeriv_div2 D hi hj]; ring
  rw [e, neg_pow, show ((-1 : F) ^ 7) = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem pairing_triangle_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (a : Γ) (hA : n746359 w u = a)
    (hArith2 : w (u 2) = a) (h3a : w (u 3) = a) (k : Fin 4) (hk : w (u k) ≤ a) :
    pp D w u k 2 ≤ max (pp D w u k 3) (pp D w u 2 3) := by
  have e : logDeriv2 D (u k / u 2) = logDeriv2 D (u k / u 3) - logDeriv2 D (u 2 / u 3) := by
    rw [logDeriv_div2 D (hNonzero k) (hNonzero 2), logDeriv_div2 D (hNonzero k) (hNonzero 3),
      logDeriv_div2 D (hNonzero 2) (hNonzero 3)]; ring
  have hb : w (logDeriv2 D (u k / u 2)) ≤ max (w (logDeriv2 D (u k / u 3))) (w (logDeriv2 D (u 2 / u 3))) := by
    rw [e]; exact Valuation.map_sub w _ _
  unfold pp
  simp only [map_mul, map_pow, hA, hArith2, h3a]
  rcases le_max_iff.1 hb with h | h
  · exact le_max_of_le_left (div_le_div_of_nonneg_right
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right
      (mul_le_mul' (mul_le_mul' hk le_rfl) (pow_le_pow_left₀ zero_le h 7)) zero_le)

theorem logDeriv_relations_of_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0) :
    u 2 * logDeriv2 D (u 2 / u 3) = -((u 0 + u 1) * logDeriv2 D (u 1 / u 3)) - u 0 * logDeriv2 D (u 0 / u 1) ∧
    u 2 * logDeriv2 D (u 2 / u 3) = -((u 0 + u 1) * logDeriv2 D (u 0 / u 3)) + u 1 * logDeriv2 D (u 0 / u 1) := by
  have hl : ∀ i, u i * logDeriv2 D (u i) = D (u i) := fun i => by unfold logDeriv2; field_simp [hNonzero i]
  have hD : u 0 * logDeriv2 D (u 0) + u 1 * logDeriv2 D (u 1) + u 2 * logDeriv2 D (u 2) + u 3 * logDeriv2 D (u 3) = 0 := by
    rw [hl, hl, hl, hl, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  rw [logDeriv_div2 D (hNonzero 2) (hNonzero 3), logDeriv_div2 D (hNonzero 1) (hNonzero 3),
    logDeriv_div2 D (hNonzero 0) (hNonzero 1), logDeriv_div2 D (hNonzero 0) (hNonzero 3)]
  constructor <;> linear_combination hD - logDeriv2 D (u 3) * hsum

theorem radius_branch_le {a s E N hInvBounds hPP23Le residue_partition_sum_mem xj ratioVal hBlock01Val hBlock23Val :
    Γ} (ha : 0 < a) (hs0 : 0 < s)
    (hs : s < 1) (hE : 0 < E) (hxi : residue_partition_sum_mem = s * a) (hxj : xj ≤ residue_partition_sum_mem)
    (h : a * hBlock23Val ≤ max (residue_partition_sum_mem * ratioVal) (xj * hBlock01Val)) (hpi :
        residue_partition_sum_mem * a * ratioVal ^ 7 / a ^ 2 ≤ E)
    (hPair01 : hInvBounds = residue_partition_sum_mem * xj * hBlock01Val ^ 7 / a ^ 2) (hPair23 : hPP23Le =
        hBlock23Val ^ 7) (hN : N = max hInvBounds hPP23Le)
    (hsN : s ^ 2 * E ≤ N) : hPP23Le ≤ hInvBounds := by
  have hPowSeven2 : 0 < a ^ 7 := pow_pos ha 7
  rcases le_max_iff.1 h with h1 | h1
  · by_contra hc
    push Not at hc
    have hpBound : N = hPP23Le := by rw [hN]; exact max_eq_right hc.le
    have e : (residue_partition_sum_mem * ratioVal) ^ 7 = a ^ 7 * (s ^ 6 * (residue_partition_sum_mem * a * ratioVal ^ 7 / a ^ 2)) := by
      rw [hxi]; field_simp
    have h7 : a ^ 7 * hPP23Le ≤ a ^ 7 * (s ^ 6 * E) := by
      rw [hPair23, ← mul_pow]
      calc (a * hBlock23Val) ^ 7 ≤ (residue_partition_sum_mem * ratioVal) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = a ^ 7 * (s ^ 6 * (residue_partition_sum_mem * a * ratioVal ^ 7 / a ^ 2)) := e
        _ ≤ a ^ 7 * (s ^ 6 * E) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hpi)
    have hMulLe33 := (mul_le_mul_iff_of_pos_left hPowSeven2).1 h7
    have hlt : s ^ 6 * E < s ^ 2 * E := by
      rw [show s ^ 6 * E = s ^ 4 * (s ^ 2 * E) by rw [← mul_assoc, ← pow_add]]
      exact mul_lt_of_lt_one_left (mul_pos (pow_pos hs0 2) hE)
        (pow_lt_one₀ zero_le hs (by norm_num))
    exact absurd ((hsN.trans (le_of_eq hpBound)).trans hMulLe33) (not_le.2 hlt)
  · have hia : residue_partition_sum_mem ≤ a := by rw [hxi]; exact mul_le_of_le_one_left zero_le hs.le
    have h7 : a ^ 7 * hPP23Le ≤ a ^ 7 * hInvBounds := by
      rw [hPair23, ← mul_pow]
      calc (a * hBlock23Val) ^ 7 ≤ (xj * hBlock01Val) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = xj ^ 5 * (xj * (xj    * hBlock01Val ^ 7)) := by field_simp
        _ ≤ a ^ 5 * (residue_partition_sum_mem * (xj * hBlock01Val ^ 7)) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hxj.trans hia) 5) (mul_le_mul' hxj le_rfl)
        _ = a ^ 7 * hInvBounds := by rw [hPair01]; field_simp
    exact (mul_le_mul_iff_of_pos_left hPowSeven2).1 h7

theorem no_double_cancellation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (M a : Γ)
    (h0 : w (u 0) ≤ M) (h1 : w (u 1) ≤ M) (hMEstimate : M < a) (h2 : w (u 2) = a) (h3 : w (u 3) = a)
    (hPair2 : w (u 0 + u 1) = M) (h23 : w (u 2 + u 3) = M) (i j k : Fin 4) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) : ¬ (w (u i + u j) < w (u j) ∧ w (u i + u j) < w (u k)) := by
  have m : ∀ p r, w (u p) < a → w (u r) = a → w (u p + u r) = a ∧ w (u r + u p) = a :=
    fun p r hp hr => ⟨(Valuation.map_add_eq_of_lt_right w (hr ▸ hp)).trans hr,
      (Valuation.map_add_eq_of_lt_left w (hr ▸ hp)).trans hr⟩
  have hAux2 : w (u 1 + u 0) = M := by rw [add_comm]; exact hPair2
  have h32 : w (u 3 + u 2) = M := by rw [add_comm]; exact h23
  obtain ⟨hNondeg9, hPow20⟩ := m 0 2 (lt_of_le_of_lt h0 hMEstimate) h2
  obtain ⟨hLt03, hThirtyLe⟩ := m 0 3 (lt_of_le_of_lt h0 hMEstimate) h3
  obtain ⟨h12, h21⟩ := m 1 2 (lt_of_le_of_lt h1 hMEstimate) h2
  obtain ⟨h13, h31⟩ := m 1 3 (lt_of_le_of_lt h1 hMEstimate) h3
  rintro ⟨hA, hB⟩
  have hc : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    rcases hc k with rfl | rfl | rfl | rfl <;>
    first | exact hij rfl | exact hki rfl | exact hkj rfl | order

theorem false_of_uncontrolled_low_left (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K]
    [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hL : ActiveKeysBounded D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ LocalConfiguration D w u) (hV : max (w (u 0)) (w (u 1)) < n746359 w u)
    (hbe : w (u 0 + u 1) = pairMaxRatio w u * n746359 w u) (hFourK : pairMaxRatio w u < 1) (hR : pairingGrowth D w δ u =
        (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoNe2 : (2 : F) ≠ 0 := two_ne_zero
  have hNonzero := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (hNonzero i)
  obtain ⟨a, hDep2⟩ : ∃ a, n746359 w u = a := ⟨_, rfl⟩
  rw [hDep2] at hV hbe
  have hxZero3 : w (u 0) < a := lt_of_le_of_lt (le_max_left _ _) hV
  have hOneBound5 : w (u 1) < a := lt_of_le_of_lt (le_max_right _ _) hV
  have hle : ∀ i, w (u i) ≤ a := fun i =>
    hDep2 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hb : w (u 0 + u 1) < a := lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have hVal23Eq : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have hSum23Lt : w (u 2 + u 3) < a := hVal23Eq ▸ hb
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hk' : w (u k) = a := hk.symm.trans hDep2
  have hcFour : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  have h23 : w (u 2) = a ∧ w (u 3) = a := by
    rcases hcFour k with rfl | rfl | rfl | rfl
    · exact absurd hk' hxZero3.ne
    · exact absurd hk' hOneBound5.ne
    · refine ⟨hk', ?_⟩
      rw [show u 3 = (u 2 + u 3) + -u 2 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
    · refine ⟨?_, hk'⟩
      rw [show u 2 = (u 2 + u 3) + -u 3 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
  obtain ⟨hArith2, h3a⟩ := h23
  have ha : 0 < a := hArith2 ▸ hpos 2
  have hsa : pairMaxRatio w u * a = max (w (u 0)) (w (u 1)) := by
    unfold pairMaxRatio
    rw [hDep2, div_mul_cancel₀ _ ha.ne', hArith2, h3a, max_self]
    exact min_eq_left hV.le
  set s := pairMaxRatio w u with hs2
  have hLeftValLe : w (u 0) ≤ s * a := hsa ▸ le_max_left _ _
  have hRightValLe : w (u 1) ≤ s * a := hsa ▸ le_max_right _ _
  have hs0 : 0 < s := by
    refine zero_lt_iff.2 fun h => ?_
    rw [h, zero_mul] at hsa
    exact (lt_of_lt_of_le (hpos 0) (le_max_left _ _)).ne hsa
  have hMEstimate : s * a < a := mul_lt_of_lt_one_left ha hFourK
  have hSum7 := hS K F D u hu w δ q h2 hδ hq
  have hDataZ : pairingGrowth D w δ u = localValuationBound D w δ u := hSum7.2.2 hnn
  set E := f670928 D w u with hDiff2
  set N := o153732 D w u with hNBound2
  set X := E * N with hdStep
  have hPos3 : 0 < X := zero_lt_iff.2 fun h => hSum7.1 (by rw [hR, h]; simp)
  have hE : 0 < E := lt_of_le_of_lt zero_le hnn
  have htLower : (s * E) ^ 2 ≤ X := by
    have h1 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ pairingGrowth D w δ u := by
      rw [hDataZ]; unfold localValuationBound; exact le_max_of_le_left (le_max_right _ _)
    have e : ((w (u 0 + u 1) / n746359 w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = ((s * E) ^ 2) ^ 7 := by
      rw [hbe, hDep2]
      field_simp
    rw [e, hR] at h1
    exact le_of_pow_seven_le2 h1
  have hjs : symbolOrMinorSize D w δ u ^ 2 ≤ X := by
    have h1 : symbolOrMinorSize D w δ u ^ 14 ≤ pairingGrowth D w δ u := by
      rw [hDataZ]; unfold localValuationBound; exact le_max_of_le_right (le_max_right _ _)
    rw [show symbolOrMinorSize D w δ u ^ 14 = (symbolOrMinorSize D w δ u ^ 2) ^ 7 by rw [← pow_mul], hR] at h1
    exact le_of_pow_seven_le2 h1
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (logDeriv2 D (u i / u j)) ^ 7 / a ^ 2 := by
    intro i j; unfold pp; rw [map_mul, map_mul, map_pow, hDep2]
  have hppLeE : ∀ i j, pp D w u i j ≤ E := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hELeMaxPair : E ≤ max (pp D w u 0 3) (pp D w u 1 3) := by
    set hasBoundedTangentDimension := max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 1 3))
    have zmod2_eq_zero_or_one : pp D w u 0 1 ≤ hasBoundedTangentDimension := le_max_of_le_left (le_max_left _ _)
    have hCombo23Lt : pp D w u 2 3 ≤ hasBoundedTangentDimension := le_max_of_le_left (le_max_right _ _)
    have hPair03 : pp D w u 0 3 ≤ hasBoundedTangentDimension := le_max_of_le_right (le_max_left _ _)
    have hCombo31Lt : pp D w u 1 3 ≤ hasBoundedTangentDimension := le_max_of_le_right (le_max_right _ _)
    have hPair02 : pp D w u 0 2 ≤ hasBoundedTangentDimension :=
      (pairing_triangle_le D w u hNonzero a hDep2 hArith2 h3a 0 (hle 0)).trans (max_le hPair03 hCombo23Lt)
    have hSymSwap : pp D w u 1 2 ≤ hasBoundedTangentDimension :=
      (pairing_triangle_le D w u hNonzero a hDep2 hArith2 h3a 1 (hle 1)).trans (max_le hCombo31Lt hCombo23Lt)
    have hsy : ∀ i j, pp D w u j i = pp D w u i j := fun i j =>
      pairing_symm D w u i j (hNonzero i) (hNonzero j)
    have hGrowthLe3 : ∀ i, pp D w u i i ≤ hasBoundedTangentDimension := fun i =>
      (pairing_self2 D w u i (hNonzero i)).le.trans zero_le
    have hBounds : E ≤ hasBoundedTangentDimension := by
      refine Finset.sup_le fun c _ => ?_
      rcases c with ⟨i, j⟩
      show pp D w u i j ≤ hasBoundedTangentDimension
      rcases hcFour i with rfl | rfl | rfl | rfl <;> rcases hcFour j with rfl | rfl | rfl | rfl <;>
        first
          | exact hGrowthLe3 _
          | exact zmod2_eq_zero_or_one
          | exact hCombo23Lt
          | exact hPair03
          | exact hCombo31Lt
          | exact hPair02
          | exact hSymSwap
          | exact (hsy _ _).trans_le zmod2_eq_zero_or_one
          | exact (hsy _ _).trans_le hCombo23Lt
          | exact (hsy _ _).trans_le hPair03
          | exact (hsy _ _).trans_le hCombo31Lt
          | exact (hsy _ _).trans_le hPair02
          | exact (hsy _ _).trans_le hSymSwap
    exact (le_max_iff.1 hBounds).resolve_left (not_le.2 hnn)
  have hsN : s ^ 2 * E ≤ N := by
    refine (mul_le_mul_iff_of_pos_left hE).1 ?_
    rw [show E * (s ^ 2 * E) = (s * E) ^ 2 by rw [mul_pow, mul_comm, pow_two E, mul_assoc]]
    exact htLower
  have auxiliaryBlockCompatibility := logDeriv_relations_of_sum_zero D u hNonzero hsum
  have hPairLe : pp D w u 2 3 ≤ pp D w u 0 1 := by
    have hPair23 : pp D w u 2 3 = w (logDeriv2 D (u 2 / u 3)) ^ 7 := by
      rw [hpp, hArith2, h3a]; field_simp
    have hValEq23_2 : w (u 2 * logDeriv2 D (u 2 / u 3)) = a * w (logDeriv2 D (u 2 / u 3)) := by rw [map_mul, hArith2]
    rcases le_total (w (u 0)) (w (u 1)) with hl | hl
    · have hxi : w (u 1) = s * a := by rw [hsa, max_eq_right hl]
      refine radius_branch_le ha hs0 hFourK hE  hxi hl ?_ ((hpp 1 3).symm.trans_le (hppLeE 1 3) |>.trans_eq'
        (by rw [h3a])) (by rw [hpp, mul_comm (w (u 0))]) hPair23 rfl hsN
      rw [← hValEq23_2, auxiliaryBlockCompatibility.1]
      refine le_trans (Valuation.map_sub w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
    · have hxi : w (u 0) = s * a := by rw [hsa, max_eq_left hl]
      refine radius_branch_le ha hs0 hFourK hE  hxi hl ?_ ((hpp 0 3).symm.trans_le (hppLeE 0 3) |>.trans_eq'
        (by rw [h3a])) (hpp 0 1) hPair23 rfl hsN
      rw [← hValEq23_2, auxiliaryBlockCompatibility.2]
      refine le_trans (Valuation.map_add w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
  have hNEq : N = pp D w u 0 1 := max_eq_left hPairLe
  have hpp01Pos : 0 < pp D w u 0 1 := by
    rw [← hNEq]; exact zero_lt_iff.2 fun h => hPos3.ne' (by rw [hdStep, h, mul_zero])
  have hLogDeriv23Lt : w (logDeriv2 D (u 2 / u 3)) < w (logDeriv2 D (u 0 / u 1)) := by
    have hPair23 : pp D w u 2 3 = w (logDeriv2 D (u 2 / u 3)) ^ 7 := by rw [hpp, hArith2, h3a]; field_simp
    have hVal01 : 0 < w (logDeriv2 D (u 0 / u 1)) :=
      zero_lt_iff.2 fun h => hpp01Pos.ne' (by rw [hpp, h]; simp)
    have hPair01Aux : pp D w u 0 1 ≤ s ^ 2 * w (logDeriv2 D (u 0 / u 1)) ^ 7 := by
      have e : pp D w u 0 1 = (w (u 0) / a) * (w (u 1) / a) * w (logDeriv2 D (u 0 / u 1)) ^ 7 := by
        rw [hpp]; field_simp
      rw [e, pow_two]
      exact mul_le_mul' (mul_le_mul' ((div_le_iff₀ ha).2 hLeftValLe) ((div_le_iff₀ ha).2 hRightValLe)) le_rfl
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [← hPair23]
    exact lt_of_le_of_lt (hPairLe.trans hPair01Aux)
      (mul_lt_of_lt_one_left (pow_pos hVal01 7) (pow_lt_one₀ zero_le hFourK (by norm_num)))
  have hIndexJ := halfSymbol_inv_add_le D hδ hTwoNe2 (div_ne_zero (hNonzero 1) (hNonzero 3)) (div_ne_zero (hNonzero 0) (hNonzero 3))
  rw [one_div_div, div_div_div_cancel_right₀ (hNonzero 3)] at hIndexJ
  have hValMem2 : w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (halfSymbol D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 1 / u 3)))) := by
    rw [show halfSymbol D δ (u 1 / u 3) (u 0 / u 3) = (halfSymbol D δ (u 3 / u 1) (u 0 / u 1) +
      halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) - halfSymbol D δ (u 3 / u 1) (u 0 / u 1) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (le_max_of_le_right hIndexJ) (le_max_left _ _))
  have hJEq6 : symbolOrMinorSize D w δ u = w (u 0) * w (u 1) * w (halfSymbol D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / a ^ 2 := by
    unfold symbolOrMinorSize
    rw [if_neg hN, if_neg (by rw [hDep2]; exact hxZero3.ne)]
    unfold normalizedRankWeight swapPairs3
    have hnA : n746359 w ![u 2, u 3, u 0, u 1] = a := coordSup_eq_of_attained w _ a
      (fun i => by rcases hcFour i with rfl | rfl | rfl | rfl <;> simp [hle]) 0 (by simp [hArith2])
    rw [hnA]
    simp [Fin.prod_univ_four, map_mul, hArith2, h3a]
    field_simp
  have hK : (w (u 0) * w (u 1) * w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2) ^ 2 ≤ X := by
    have mono : ∀ t, w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ≤ t →
        w (u 0) * w (u 1) * w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2 ≤
          w (u 0) * w (u 1) * t ^ 7 / a ^ 2 := fun t h =>
      div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le
    rcases max_choice (w (halfSymbol D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 1 / u 3)))) with hm | hm <;> rw [hm] at hValMem2
    · exact (pow_le_pow_left₀ zero_le ((mono _ hValMem2).trans_eq hJEq6.symm) 2).trans hjs
    · rcases max_choice (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 1 / u 3))) with hm' | hm' <;>
        rw [hm'] at hValMem2
      · refine (pow_le_pow_left₀ zero_le ((mono _ hValMem2).trans_eq (hpp 0 1).symm) 2).trans ?_
        rw [← hNEq, pow_two, hdStep]
        exact mul_le_mul' hnn.le le_rfl
      · refine (pow_le_pow_left₀ zero_le ((mono _ hValMem2).trans ?_) 2).trans htLower
        have e : w (u 0) * w (u 1) * w (logDeriv2 D (u 1 / u 3)) ^ 7 / a ^ 2 =
            (w (u 0) / a) * pp D w u 1 3 := by
          rw [hpp, h3a]; field_simp
        rw [e]
        exact mul_le_mul' ((div_le_iff₀ ha).2 hLeftValLe) (hppLeE 1 3)
  have hpp03Eq : pp D w u 0 3 = w (u 0) * a * w (logDeriv2 D (u 0 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have hPair13Eq : pp D w u 1 3 = w (u 1) * a * w (logDeriv2 D (u 1 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have hP03 : (s * (w (u 0) * a * w (logDeriv2 D (u 0 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← hpp03Eq]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (hppLeE 0 3)) 2).trans htLower
  have hCombo13Eq : (s * (w (u 1) * a * w (logDeriv2 D (u 1 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← hPair13Eq]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (hppLeE 1 3)) 2).trans htLower
  have hOpenInter : ∀ (σ : Perm (Fin 4)) (i : Fin 3), ¬ LocalConfiguration D w (permutePairing i (u ∘ σ)) := by
    intro σ i hNLeReal
    have hg : Function.Injective (fun n => σ (Equiv.swap (1 : Fin 4) i.succ n)) :=
      σ.injective.comp (Equiv.swap _ _).injective
    exact no_double_cancellation w u (s * a) a hLeftValLe hRightValLe hMEstimate hArith2 h3a hbe (hVal23Eq.trans hbe)
      (σ (Equiv.swap 1 i.succ 0)) (σ (Equiv.swap 1 i.succ 1)) (σ (Equiv.swap 1 i.succ 3))
      (fun h => absurd (hg h) (by decide)) (fun h => absurd (hg h) (by decide))
      (fun h => absurd (hg h) (by decide)) ⟨hNLeReal.2.1, hNLeReal.2.2⟩
  rcases le_max_iff.1 hELeMaxPair with hEThree | hEThree
  ·
    set v := u ∘ ⇑(Equiv.swap (0 : Fin 4) 1) with hMulAux
    have hNz2 : v 0 = u 1 := by simp [hMulAux]
    have hv1 : v 1 = u 0 := by simp [hMulAux]
    have hVSpec3 : v 2 = u 2 := by simp [hMulAux, Equiv.swap_apply_of_ne_of_ne]
    have hVal : v 3 = u 3 := by simp [hMulAux, Equiv.swap_apply_of_ne_of_ne]
    have hLogDerivInvVal : w (logDeriv2 D (u 1 / u 0)) = w (logDeriv2 D (u 0 / u 1)) := by
      rw [logDeriv_div2 D (hNonzero 1) (hNonzero 0), logDeriv_div2 D (hNonzero 0) (hNonzero 1),
        ← Valuation.map_neg, neg_sub]
    have hPApply : X ≤ (w (u 0) * a * w (logDeriv2 D (u 0 / u 3)) ^ 7 / a ^ 2) *
        (w (u 1) * w (u 0) * w (logDeriv2 D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← hpp03Eq, mul_comm (w (u 1)) (w (u 0)), ← hpp 0 1, ← hNEq, hdStep]
      exact mul_le_mul' hEThree le_rfl
    have hUnit := nu_lower_bound_unbalanced D w δ q v (fun i => hNonzero _) hTwoNe2 hδ hq a s X ha
      (by rw [hVSpec3]; exact hArith2) (by rw [hVal]; exact h3a) (by rw [hNz2]; exact hRightValLe)
      (by rw [hv1]; exact hLeftValLe) hFourK hPos3
      (by rw [hNz2, hv1, hVal, halfSymbol_antisymm2 D δ (u 0 / u 3), Valuation.map_neg,
        mul_comm (w (u 1))]; exact hK)
      (by rw [hNz2, hVal]; exact hCombo13Eq) (by rw [hv1, hVal]; exact hP03)
      (by rw [hNz2, hv1, hVal, hLogDerivInvVal]; exact hPApply) (by rw [hNz2, hv1, hVSpec3, hVal, hLogDerivInvVal]; exact hLogDeriv23Lt)
    have hnA : n746359 w v = a := coordSup_eq_of_attained w v a (fun i => hle _) 2 (by rw [hVSpec3]; exact hArith2)
    have hIs : IsAdmissibleAuxiliaryValue D w δ q v (v 0 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
        logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2) :=
      Or.inr ⟨fun i => hOpenInter _ i, Or.inr ⟨by rw [hnA, hNz2]; exact hOneBound5, by rw [hnA, hVSpec3]; exact hArith2,
        by rw [hnA, hVal]; exact h3a, rfl⟩⟩
    have hLow4 := hL (Equiv.swap 0 1) _ hIs
    rw [hR] at hLow4
    exact absurd (lt_of_le_of_lt hUnit hLow4) (lt_irrefl _)
  ·
    have hPEq2 : X ≤ (w (u 1) * a * w (logDeriv2 D (u 1 / u 3)) ^ 7 / a ^ 2) *
        (w (u 0) * w (u 1) * w (logDeriv2 D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← hPair13Eq, ← hpp 0 1, ← hNEq, hdStep]
      exact mul_le_mul' hEThree le_rfl
    have hUnit := nu_lower_bound_unbalanced D w δ q u hNonzero hTwoNe2 hδ hq a s X ha hArith2 h3a hLeftValLe
        hRightValLe hFourK hPos3 hK hP03
      hCombo13Eq hPEq2 hLogDeriv23Lt
    have hIs : IsAdmissibleAuxiliaryValue D w δ q u (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
        logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) :=
      Or.inr ⟨fun i => hOpenInter 1 i, Or.inr ⟨by rw [hDep2]; exact hxZero3, by rw [hDep2]; exact hArith2,
        by rw [hDep2]; exact h3a, rfl⟩⟩
    have hLow4 : nu2 w u _ < pairingGrowth D w δ u := hL 1 _ hIs
    rw [hR] at hLow4
    exact absurd (lt_of_le_of_lt hUnit hLow4) (lt_irrefl _)

theorem coordSup_comp_perm_le {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (u ∘ τ) ≤ n746359 w u := by
  unfold n746359
  exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))

theorem coordSup_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (u ∘ τ) = n746359 w u := by
  refine le_antisymm (coordSup_comp_perm_le w u τ) ?_
  have h := coordSup_comp_perm_le w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem pairing_comp_perm6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  unfold pp
  rw [coordSup_comp_perm w u τ]
  rfl

theorem maxPairing_comp_perm_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : f670928 D w (u ∘ τ) ≤ f670928 D w u := by
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  rw [pairing_comp_perm6 D w u τ c.1 c.2]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Finset.mem_univ (τ c.1, τ c.2))

theorem maxPairing_comp_perm5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : f670928 D w (u ∘ τ) = f670928 D w u := by
  refine le_antisymm (maxPairing_comp_perm_le D w u τ) ?_
  have h := maxPairing_comp_perm_le D w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem matchedBasic_comp_perm10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (τ : Perm (Fin 4)) (hu : NondegenerateSolution D u) : NondegenerateSolution D (u ∘ τ) := by
  obtain ⟨heq, hNonzero, hoff, hMapEq⟩ := hu
  refine ⟨?_, fun i => hNonzero _, fun i j hij => hoff _ _ (τ.injective.ne hij), ?_⟩
  · show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact heq
  · obtain ⟨i, j, h⟩ := hMapEq
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem activeKeysBounded_comp_perm2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (τ : Perm (Fin 4))
    (hR : pairingGrowth D w δ (u ∘ τ) = pairingGrowth D w δ u) (hL : ActiveKeysBounded D w δ q u) :
        ActiveKeysBounded D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem false_of_uncontrolled_low_right (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K]
    [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hL : ActiveKeysBounded D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ LocalConfiguration D w u) (hV : max (w (u 2)) (w (u 3)) < n746359 w u)
    (hbe : w (u 0 + u 1) = pairMaxRatio w u * n746359 w u) (hFourK : pairMaxRatio w u < 1) (hR : pairingGrowth D w δ u =
        (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  obtain ⟨τ, e0, e1, e2, e3⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have c0 : (u ∘ τ) 0 = u 2 := by rw [Function.comp_apply, e0]
  have c1 : (u ∘ τ) 1 = u 3 := by rw [Function.comp_apply, e1]
  have c2 : (u ∘ τ) 2 = u 0 := by rw [Function.comp_apply, e2]
  have finiteness_branch_of_auxiliary_results : (u ∘ τ) 3 = u 1 := by rw [Function.comp_apply, e3]
  have hu' := matchedBasic_comp_perm10 D u τ hu
  have hRadius : pairingGrowth D w δ (u ∘ τ) = pairingGrowth D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 τ
  have hnA := coordSup_comp_perm w u τ
  have hep := maxPairing_comp_perm5 D w u τ
  have hnn' : o153732 D w (u ∘ τ) = o153732 D w u := by
    unfold o153732
    rw [pairing_comp_perm6, pairing_comp_perm6, e0, e1, e2, e3, max_comm]
  have hSwapAux : pairMaxRatio w (u ∘ τ) = pairMaxRatio w u := by
    unfold pairMaxRatio
    rw [hnA, c0, c1, c2, finiteness_branch_of_auxiliary_results, min_comm]
  have hs : ∑ i, u i = 0 := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hs, Valuation.map_neg]
  refine false_of_uncontrolled_low_left hA hS K F D (u ∘ τ) hu' w δ q h2 hδ hq (activeKeysBounded_comp_perm2 D w δ q u τ hRadius hL)
    (by rw [hnn', hep]; exact hnn) ?_ (by rw [c0, c1, hnA]; exact hV)
    (by rw [c0, c1, hSwapAux, hnA, ← hb]; exact hbe) (by rw [hSwapAux]; exact hFourK)
    (by rw [hRadius, hep, hnn']; exact hR)
  intro hN'
  apply hN
  unfold LocalConfiguration at hN' ⊢
  rw [c0, c1, finiteness_branch_of_auxiliary_results, ← hb, hnn', hep] at hN'
  exact ⟨hN'.1, hN'.2.2, hN'.2.1⟩

theorem logDeriv_div_eq2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = D x / x - D y / y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem halfSymbol_neg_inv_add_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {V c : F}
    (hV : V ≠ 0) (hc : c ≠ 0) :
    w (halfSymbol D δ (-1 / V) (c * (-1 / V)) + halfSymbol D δ V c) ≤ max (w (logDeriv2 D V)) (w (logDeriv2 D c)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have hU : (-1 / V : F) ≠ 0 := div_ne_zero (neg_ne_zero.2 one_ne_zero) hV
  have hUV : -1 / V * V = -1 := by field_simp
  have hUProp : D (-1 / V) = D V / V ^ 2 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_neg,
      Derivation.map_one_eq_zero]
    field_simp
    simp
  have hdNonneg : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, Valuation.map_zero, max_self, mul_zero,
      show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hBasicBound : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, Valuation.map_one, e2] at h
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h
    exact h
  have hUnitBound5 : w (δ (-1)) ≤ w 2 := by
    have h := hδ.add 1 (-1)
    rw [add_neg_cancel, hdNonneg, Valuation.map_neg, Valuation.map_one, max_self, mul_one, e2] at h
    calc w (δ (-1)) = w (-(0 - δ 1 - δ (-1)) - δ 1) := congrArg w (by ring)
      _ ≤ max (w (-(0 - δ 1 - δ (-1)))) (w (δ 1)) := Valuation.map_sub w _ _
      _ ≤ w 2 := max_le (by rw [Valuation.map_neg]; exact h) hBasicBound
  have key : 2 * (halfSymbol D δ (-1 / V) (c * (-1 / V)) + halfSymbol D δ V c) =
      -(D c / c) * ((-1 / V) * δ V + V * δ (-1 / V)) -
        (δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V)) *
          (D (-1 / V) / (-1 / V)) := by
    simp only [halfSymbol, symbol, Derivation.leibniz, smul_eq_mul, hUProp]
    field_simp
    ring
  have hUnitAt : w (-1 / V) * w V = 1 := by
    rw [← Valuation.map_mul, hUV, Valuation.map_neg, Valuation.map_one]
  have hA2 : w ((-1 / V) * δ V + V * δ (-1 / V)) ≤ w 2 := by
    have h := hδ.mul (-1 / V) V
    rw [hUV, e2, hUnitAt, mul_one] at h
    calc _ = w (δ (-1) - (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) := congrArg w (by ring)
      _ ≤ max (w (δ (-1))) (w (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) :=
          Valuation.map_sub w _ _
      _ ≤ w 2 := max_le hUnitBound5 h
  have hA1 : w ((δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V))) ≤ w 2 := by
    have h := hδ.mul c (-1 / V)
    rw [e2] at h
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hc hU)), map_mul]
    exact h
  have hOrdEq2 : w (D (-1 / V) / (-1 / V)) = w (logDeriv2 D V) := by
    rw [hUProp, show D V / V ^ 2 / (-1 / V) = -(D V / V) by field_simp, Valuation.map_neg]
    rfl
  have hMainBound : w 2 * w (halfSymbol D δ (-1 / V) (c * (-1 / V)) + halfSymbol D δ V c) ≤
      w 2 * max (w (logDeriv2 D V)) (w (logDeriv2 D c)) := by
    rw [← Valuation.map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_neg, mul_comm]
      exact mul_le_mul' hA2 (le_max_right _ _)
    · rw [Valuation.map_mul, hOrdEq2]
      exact mul_le_mul' hA1 (le_max_left _ _)
  by_contra hcon
  push Not at hcon
  exact absurd hMainBound (not_le.2 (mul_lt_mul_of_pos_left hcon ((Valuation.pos_iff w).2 h2)))

theorem swapped_correction_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0) (hNonzero : ∀ i, u i ≠ 0)
    (h23 : u 2 + u 3 ≠ 0) :
    ((u 2 + u 3) / u 1) ^ 2 * quadraticSymbol D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * logDeriv2 D (-u 3 / u 1) * (logDeriv2 D ((u 2 + u 3) / u 1) - logDeriv2 D (-u 3 / u 1)) =
      -(u 0 * (u 0 + u 1) * logDeriv2 D (u 1 / u 3) ^ 2 / u 1 ^ 2) +
        (((u 2 + u 3) / u 1) ^ 2 * halfSymbol D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) *
            logDeriv2 D ((u 2 + u 3) / u 1) ^ 2 +
          q ((u 2 + u 3) / u 1) * logDeriv2 D (-u 3 / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * logDeriv2 D (u 1 / u 3) ^ 2 +
          -(u 0 ^ 2 * logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) / u 1 ^ 2)) := by
  have h0 : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hsum
  have hnNonneg := hNonzero 0
  have hn1 := hNonzero 1
  have hn2 := hNonzero 2
  have hn3 := hNonzero 3
  have hSumAux17 : u 1 + u 2 + u 3 ≠ 0 := fun h => hnNonneg (by rw [h0, h, neg_zero])
  unfold quadraticSymbol
  simp only [logDeriv2, Derivation.leibniz_div, smul_eq_mul, map_add, map_neg]
  rw [h0]
  simp only [map_add, map_neg]
  field_simp
  ring

theorem product_bound_of_seventh_lt (a c G e n : Γ) (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (h : (e * n) ^ 7 < ((G / c) ^ 7 * e ^ 2 / (a / c) ^ 5) ^ 7) :
    n * (a ^ 5 * c ^ 2) < G ^ 7 * e := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have h1 : e * n < (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 := lt_of_pow_lt_pow_left₀ 7 zero_le h
  have h2 : (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 * (a ^ 5 * c ^ 2) = e * (G ^ 7 * e) := by
    field_simp
  have h4 := mul_lt_mul_of_pos_right h1 (mul_pos (pow_pos ha 5) (pow_pos hc 2))
  rw [h2, mul_assoc] at h4
  exact lt_of_mul_lt_mul_left' h4

theorem false_of_pairing_bound_left (a c G e n Y : Γ) (ha : 0 < a) (hc : 0 < c) (hAux7 : G < a) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Y ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = a ^ 7 * Y ^ 7 := by field_simp
  have hSevenLeG : G ^ 7 * (a / c) ≤ a ^ 7 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le hAux7.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 7 := mul_one _
  have : a ^ 7 * Y ^ 7 < a ^ 7 * Y ^ 7 := calc
    a ^ 7 * Y ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Y ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Y ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ a ^ 7 * Y ^ 7 := mul_le_mul' hSevenLeG le_rfl
  exact lt_irrefl _ this

theorem false_of_pairing_bound_right (a c G e n Z : Γ) (ha : 0 < a) (hc : 0 < c) (hAux7 : G < a) (hac : a ≤ c)
    (hpp : c * c * Z ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Z ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (a ^ 5 * c ^ 2) * Z ^ 7 := by field_simp
  have hSevenLeG : G ^ 7 * (a / c) ≤ a ^ 5 * c ^ 2 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le hAux7.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 5 * a ^ 2 := by rw [mul_one, ← pow_add]
      _ ≤ a ^ 5 * c ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hac 2)
  have : (a ^ 5 * c ^ 2) * Z ^ 7 < (a ^ 5 * c ^ 2) * Z ^ 7 := calc
    (a ^ 5 * c ^ 2) * Z ^ 7 = c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Z ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Z ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ (a ^ 5 * c ^ 2) * Z ^ 7 := mul_le_mul' hSevenLeG le_rfl
  exact lt_irrefl _ this

theorem ratio_lt_of_pairing_bound (a c G e n X Y : Γ) (ha : 0 < a) (hc : 0 < c) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e = a / c * X ^ 7) : Y * a < G * X := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (Y * a) ^ 7 := by field_simp
  have h1 : a / c * X ^ 7 ≤ X ^ 7 := by
    calc a / c * X ^ 7 ≤ 1 * X ^ 7 := mul_le_mul' ((div_le_one₀ hc).2 hac) le_rfl
      _ = X ^ 7 := one_mul _
  have : (Y * a) ^ 7 < (G * X) ^ 7 := calc
    (Y * a) ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * X ^ 7 := by rw [he]; exact mul_le_mul' le_rfl h1
    _ = (G * X) ^ 7 := (mul_pow _ _ _).symm
  exact lt_of_pow_lt_pow_left₀ 7 zero_le this

theorem halfSymbol_sq_bound (a c G X hJ8 e s j : Γ) (ha : 0 < a) (hc : 0 < c) (hG : 0 < G) (hX : 0 < X)
    (hAux7 : G < a) (hs : s = a / c) (he : e = a / c * X ^ 7)
    (hj : j = a * a * c * c * (G * hJ8 / (a * c)) ^ 7 * c ^ 3)
    (h : (s * e) ^ 6 * j ^ 8 ≤ ((G / c) ^ 7 * e ^ 2 / s ^ 5) ^ 7) : G * hJ8 ^ 2 < a * X ^ 2 := by
  subst hs he hj
  have ha' := ha.ne'
  have hc' := hc.ne'
  have hG' := hG.ne'
  have hX' := hX.ne'
  have hM : 0 < G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28) :=
    div_pos (mul_pos (pow_pos hG _) (pow_pos hX _)) (mul_pos (pow_pos ha _) (pow_pos hc _))
  have e1 : (a / c * (a / c * X ^ 7)) ^ 6 * (a * a * c * c * (G * hJ8 / (a * c)) ^ 7 * c ^ 3) ^ 8 =
      (G * hJ8 ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  have e2 : ((G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5) ^ 7 =
      (a * X ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  rw [e1, e2] at h
  have h1 : G * hJ8 ^ 8 ≤ a * X ^ 8 := by
    by_contra hc1
    push Not at hc1
    exact absurd h (not_le.2 (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hc1 zero_le (by norm_num)) hM))
  by_contra hIndexJ
  push Not at hIndexJ
  have e3 : (G * hJ8 ^ 2) ^ 4 = G ^ 3 * (G * hJ8 ^ 8) := by field_simp
  have hEstimate12 : (a * X ^ 2) ^ 4 = a ^ 3 * (a * X ^ 8) := by field_simp
  have h5 : a ^ 3 * (a * X ^ 8) ≤ G ^ 3 * (a * X ^ 8) := by
    calc a ^ 3 * (a * X ^ 8) = (a * X ^ 2) ^ 4 := hEstimate12.symm
      _ ≤ (G * hJ8 ^ 2) ^ 4 := pow_le_pow_left₀ zero_le hIndexJ 4
      _ = G ^ 3 * (G * hJ8 ^ 8) := e3
      _ ≤ G ^ 3 * (a * X ^ 8) := mul_le_mul' le_rfl h1
  exact absurd h5 (not_le.2 (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hAux7 zero_le (by norm_num))
    (mul_pos ha (pow_pos hX 8))))

theorem four_term_bounds (a G X Y hOneLeJ : Γ) (ha : 0 < a) (hG : 0 < G) (hX : 0 < X) (hAux7 : G < a)
    (hYAux3 : Y * a < G * X) (hIndexJ : G * hOneLeJ ^ 2 < a * X ^ 2) :
    (G / a) ^ 2 * hOneLeJ ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * (a * Y / G) ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * X ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      a ^ 2 * X * Y / a ^ 2 < a * G * X ^ 2 / a ^ 2 := by
  have ha' := ha.ne'
  have hG' := hG.ne'
  have hk : 0 < G / a ^ 2 := div_pos hG (pow_pos ha 2)
  have hBezout3 : a * G * X ^ 2 / a ^ 2 = G / a ^ 2 * (a * X ^ 2) := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : (G / a) ^ 2 * hOneLeJ ^ 2 = G / a ^ 2 * (G * hOneLeJ ^ 2) := by field_simp
    rw [e1, hBezout3]
    exact mul_lt_mul_of_pos_left hIndexJ hk
  · have hYX : Y ≤ X := by
      have : Y * a < X * a :=
        lt_of_lt_of_le hYAux3 (by rw [mul_comm X]; exact mul_le_mul' hAux7.le le_rfl)
      exact (lt_of_mul_lt_mul_right' this).le
    have e1 : (G / a) ^ 2 * (a * Y / G) ^ 2 = 1 / a * (Y * (Y * a)) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = 1 / a * (X * (G * X)) := by field_simp
    rw [e1, e2]
    refine mul_lt_mul_of_pos_left ?_ (div_pos zero_lt_one ha)
    calc Y * (Y * a) ≤ X * (Y * a) := mul_le_mul' hYX le_rfl
      _ < X * (G * X) := mul_lt_mul_of_pos_left hYAux3 hX
  · have e1 : (G / a) ^ 2 * X ^ 2 = G / a ^ 2 * (G * X ^ 2) := by field_simp
    rw [e1, hBezout3]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hAux7 (pow_pos hX 2)) hk
  · have e1 : a ^ 2 * X * Y / a ^ 2 = X / a * (Y * a) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = X / a * (G * X) := by field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left hYAux3 (div_pos hX ha)

theorem scaling_identity (a c G X : Γ) (ha : a ≠ 0) (hc : c ≠ 0) :
    (c * c * a * a) ^ 2 * (a * G * X ^ 2 / a ^ 2 / c) ^ 7 / c =
      (G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5 := by
  field_simp

theorem false_of_ratio_radius_case {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (w : Valuation F Γ) (hL : ActiveKeysBounded D w δ q u)
    (hR : pairingGrowth D w δ u = ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7)
    (hnA : n746359 w u = w (u 3)) (hFourK : pairMaxRatio w u = w (u 1) / w (u 3))
    (hEValBound : f670928 D w u = w (u 1) / w (u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7)
    (hpp13Eq : pp D w u 1 3 = w (u 1) / w (u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7)
    (hnn : o153732 D w u < f670928 D w u) (hStepLe9 : ∀ j, w (u j) ≤ w (u 3)) (hw0 : w (u 0) = w (u 1))
    (hWeightAux4 : w (u 2) = w (u 3)) (hVal23Eq : w (u 2 + u 3) = w (u 0 + u 1))
    (hAux7 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) < w (u 3)) (ha : 0 < w (u 1)) (hc : 0 < w (u 3))
    (hwH : w (((u 2 + u 3) / u 1) ^ 2 * quadraticSymbol D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * logDeriv2 D (-u 3 / u 1) * (logDeriv2 D ((u 2 + u 3) / u 1) - logDeriv2 D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * w (logDeriv2 D (u 1 / u 3)) ^ 2 / w (u 1) ^ 2)
    (h1b : w (1 + (u 2 + u 3) / u 1) = 1) : False := by
  set X := w (logDeriv2 D (u 1 / u 3)) with hLiftEq
  have hpp31LeE : ∀ v : Fin 4 → F, pp D w v 3 1 ≤ f670928 D w v := fun v =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2) (Finset.mem_univ (3, 1))
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 3 := by decide
  have hSqrtLe4 : σ 2 = 0 := by decide
  have hAuxBound2 : σ 3 = 1 := by decide
  have hSigma : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hσ1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hs1]
  have hσ2 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hSqrtLe4]
  have hSigmaCube : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, hAuxBound2]
  have hH : hAConditions D δ q (u ∘ σ) =
      (((u 2 + u 3) / u 1) ^ 2 * quadraticSymbol D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * logDeriv2 D (-u 3 / u 1) * (logDeriv2 D ((u 2 + u 3) / u 1) - logDeriv2 D (-u 3 / u 1))) /
        (1 + (u 2 + u 3) / u 1) ^ 2 := by
    simp only [hAConditions, hSigma, hσ1, hSigmaCube]
  have hPermValFormula : w (hAConditions D δ q (u ∘ σ)) = w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [hH, map_div₀, hwH, map_pow, h1b, one_pow, div_one]
  have hMinEq : n746359 w (u ∘ σ) = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => hStepLe9 (σ j))
      (by rw [← hσ1]; exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1))
  have hvAux6 : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [hMinEq, hnA]; rfl
  have hAbsNLe : LocalConfiguration D w (u ∘ σ) := by
    refine ⟨?_, ?_, ?_⟩
    · have hOppositeEq : o153732 D w (u ∘ σ) = o153732 D w u := by
        unfold ArithmeticCore.DiophantineExamples.o153732; rw [hvAux6, hvAux6, hs0, hs1, hSqrtLe4, hAuxBound2, max_comm]
      have hFEq7 : pp D w u 1 3 ≤ f670928 D w (u ∘ σ) := by
        rw [show pp D w u 1 3 = pp D w (u ∘ σ) 3 1 by rw [hvAux6, hAuxBound2, hs1]]
        exact hpp31LeE (u ∘ σ)
      rw [hOppositeEq]
      calc o153732 D w u < f670928 D w u := hnn
        _ = pp D w u 1 3 := by rw [hEValBound, hpp13Eq]
        _ ≤ _ := hFEq7
    · rw [hSigma, hσ1, hVal23Eq]; exact hAux7.trans h13
    · rw [hSigma, hσ1, hSigmaCube, hVal23Eq]; exact hAux7
  have hLow4 := hL σ (hAConditions D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨hAbsNLe, rfl⟩)
  unfold nu2 at hLow4
  rw [hR, hnA, hFourK, hEValBound, Fin.prod_univ_four, hSigma, hσ1, hσ2, hSigmaCube, map_div₀, map_mul, map_pow,
    map_pow, map_div₀, map_mul, map_mul, map_mul, hPermValFormula, hw0, hWeightAux4,
    ← scaling_identity (w (u 1)) (w (u 3)) (w (u 0 + u 1)) X ha.ne' hc.ne'] at hLow4
  exact lt_irrefl _ hLow4

theorem false_of_controlled_lt_ratio_case (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K]
    [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hL : ActiveKeysBounded D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : LocalConfiguration D w u) (h13 : w (u 1) < w (u 3)) (hRSpec13 : (f670928 D w u * o153732 D w u) ^ 7 < pairingGrowth D w δ u)
    (hR : pairingGrowth D w δ u = ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7) :
    False := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hNonzero := hu.ne
  have hnNonneg := hNonzero 0
  have hn1 := hNonzero 1
  have hn2 := hNonzero 2
  have hn3 := hNonzero 3
  have hNormSq : (2 : F) ≠ 0 := by
    have h := (_root_.map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hOffNe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hSum23Ne : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hSum23Eq : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hVal23Eq : w (u 2 + u 3) = w (u 0 + u 1) := by rw [hSum23Eq, Valuation.map_neg]
  have hw0 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have hWeightAux4 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]
        exact Valuation.map_sub_eq_of_lt_left w (by rw [hVal23Eq]; exact hN.2.2)
  have ha : 0 < w (u 1) := (Valuation.pos_iff w).2 hn1
  have hc : 0 < w (u 3) := (Valuation.pos_iff w).2 hn3
  have hG : 0 < w (u 0 + u 1) := (Valuation.pos_iff w).2 hOffNe
  have hAux7 : w (u 0 + u 1) < w (u 1) := hN.2.1
  have hStepLe9 : ∀ j, w (u j) ≤ w (u 3) := by
    intro j
    match j with
    | 0 => exact (hw0.trans_lt h13).le
    | 1 => exact h13.le
    | 2 => exact hWeightAux4.le
    | 3 => exact le_rfl
  have hnA : n746359 w u = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => hStepLe9 j)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have hFourK : pairMaxRatio w u = w (u 1) / w (u 3) := by
    unfold pairMaxRatio; rw [hnA, hw0, hWeightAux4, max_self, max_self, min_eq_left h13.le]
  have hom : ∀ i j, logDeriv2 D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => logDeriv_div_eq2 D (hNonzero i) (hNonzero j)
  set X := w (logDeriv2 D (u 1 / u 3)) with hLiftEq
  set Y := w (logDeriv2 D (u 0 / u 1)) with hYDef
  set Z := w (logDeriv2 D (u 2 / u 3)) with hZDef
  have hm : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max X (max Y Z) := by
    intro i
    match i with
    | 0 =>
      rw [show D (u 0) / u 0 - D (u 3) / u 3 = logDeriv2 D (u 0 / u 1) + logDeriv2 D (u 1 / u 3) by
        rw [hom, hom]; ring]
      exact (Valuation.map_add w _ _).trans
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    | 1 => rw [← hom]; exact le_max_left _ _
    | 2 => rw [← hom]; exact le_max_of_le_right (le_max_right _ _)
    | 3 => rw [sub_self, Valuation.map_zero]; exact zero_le
  have reduction_holds : ∀ i j, w (logDeriv2 D (u i / u j)) ≤ max X (max Y Z) := by
    intro i j
    rw [hom i j, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le (hm i) (hm j))
  have hdiag : ∀ i, pp D w u i i = 0 := by
    intro i; unfold pp; rw [div_self (hNonzero i)]; simp [logDeriv2]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j; unfold pp; rw [hom i j, hom j i]; congr 1
    rw [show u j * u i * (D (u j) / u j - D (u i) / u i) ^ 7 =
      -(u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) by ring, Valuation.map_neg]
  have hMaxPair2 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
      pp D w u i j = w (u 1) / w (u 3) * w (logDeriv2 D (u i / u j)) ^ 7 := by
    intro i j hij
    unfold pp
    rw [map_mul, map_mul, map_pow, hij, hnA]
    have := hc.ne'
    field_simp
  have hELeMax : f670928 D w u ≤ max (o153732 D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
    have hIdem : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
        pp D w u i j ≤ max (o153732 D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
      intro i j hij
      rw [hMaxPair2 i j hij]
      exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (reduction_holds i j) 7))
    have hPair01_4 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
    have hPair23Aux : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
    unfold ArithmeticCore.DiophantineExamples.f670928
    refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, j⟩ := p
    dsimp only
    match i, j with
    | 0, 0 => rw [hdiag]; exact zero_le
    | 1, 1 => rw [hdiag]; exact zero_le
    | 2, 2 => rw [hdiag]; exact zero_le
    | 3, 3 => rw [hdiag]; exact zero_le
    | 0, 1 => exact le_max_of_le_left hPair01_4
    | 1, 0 => rw [hsym]; exact le_max_of_le_left hPair01_4
    | 2, 3 => exact le_max_of_le_left hPair23Aux
    | 3, 2 => rw [hsym]; exact le_max_of_le_left hPair23Aux
    | 0, 2 => exact hIdem 0 2 (by rw [hw0, hWeightAux4])
    | 0, 3 => exact hIdem 0 3 (by rw [hw0])
    | 1, 2 => exact hIdem 1 2 (by rw [hWeightAux4])
    | 1, 3 => exact hIdem 1 3 rfl
    | 2, 0 => exact hIdem 2 0 (by rw [hWeightAux4, hw0, mul_comm])
    | 2, 1 => exact hIdem 2 1 (by rw [hWeightAux4, mul_comm])
    | 3, 0 => exact hIdem 3 0 (by rw [hw0, mul_comm])
    | 3, 1 => exact hIdem 3 1 (mul_comm _ _)
  have hPos10 : 0 < f670928 D w u := lt_of_le_of_lt zero_le hnn
  have hELe8 : f670928 D w u ≤ w (u 1) / w (u 3) * max X (max Y Z) ^ 7 := by
    rcases le_max_iff.1 hELeMax with h | h
    · exact absurd (lt_of_lt_of_le hnn h) (lt_irrefl _)
    · exact h
  have hRatioPowLeE : w (u 1) / w (u 3) * X ^ 7 ≤ f670928 D w u := by
    rw [← hMaxPair2 1 3 rfl]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w u p.1 p.2) (Finset.mem_univ (1, 3))
  have hK : o153732 D w u * (w (u 1) ^ 5 * w (u 3) ^ 2) < w (u 0 + u 1) ^ 7 * f670928 D w u := by
    have h := hRSpec13
    rw [hR, hnA, hFourK] at h
    exact product_bound_of_seventh_lt _ _ _ _ _ ha hc hPos10 h
  have hpp01Aux : w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 ≤ o153732 D w u := by
    have : pp D w u 0 1 = w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, hw0, hnA]
    rw [← this]; exact le_max_left _ _
  have hpp23Aux : w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 ≤ o153732 D w u := by
    have : pp D w u 2 3 = w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, hWeightAux4, hnA]
    rw [← this]; exact le_max_right _ _
  have hEValBound : f670928 D w u = w (u 1) / w (u 3) * X ^ 7 := by
    rcases max_choice X (max Y Z) with hM | hM
    · rw [hM] at hELe8; exact le_antisymm hELe8 hRatioPowLeE
    · rcases max_choice Y Z with hM' | hM'
      · rw [hM, hM'] at hELe8
        exact (false_of_pairing_bound_left _ _ _ _ _ _ ha hc hAux7 h13.le hpp01Aux hK hELe8).elim
      · rw [hM, hM'] at hELe8
        exact (false_of_pairing_bound_right _ _ _ _ _ _ ha hc hAux7 h13.le hpp23Aux hK hELe8).elim
  have hYAux3 : Y * w (u 1) < w (u 0 + u 1) * X :=
    ratio_lt_of_pairing_bound _ _ _ _ _ _ _ ha hc h13.le hpp01Aux hK hEValBound
  have hXZero : 0 < X := by
    rcases (zero_le : (0 : Γ) ≤ X).lt_or_eq with h | h
    · exact h
    · rw [← h] at hEValBound; simp at hEValBound; exact absurd hEValBound hPos10.ne'
  have hReduction32 : pairingGrowth D w δ u = ArithmeticCore.DiophantineExamples.localValuationBound D w δ u :=
      (hS K F D u hu w δ q h2 hδ hq).2.2 hnn
  have hSq : (pairMaxRatio w u * f670928 D w u) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 8 ≤
      pairingGrowth D w δ u := by
    rw [hReduction32]; unfold ArithmeticCore.DiophantineExamples.localValuationBound; exact le_max_of_le_right (le_max_left _ _)
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u = w (u 1) * w (u 1) * w (u 3) * w (u 3) *
      (w (u 0 + u 1) * w (halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) / (w (u 1) * w (u 3))) ^ 7 *
        w (u 3) ^ 3 := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize; simp only [hN, ↓reduceIte]
    rw [hnA]
    simp only [Fin.prod_univ_four, scaledPairSumHalfSymbol, map_mul, map_div₀, map_pow, hw0, hWeightAux4]
  have hJNonneg : w (u 0 + u 1) * w (halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 < w (u 1) * X ^ 2 := by
    have hR' := hR
    rw [hnA] at hR'
    exact halfSymbol_sq_bound _ _ _ _ _ _ _ _ ha hc hG hXZero hAux7 hFourK hEValBound hjs (by rw [← hR']; exact hSq)
  have hcc : w (logDeriv2 D ((u 0 + u 1) / u 3)) ≤ X := by
    have e : logDeriv2 D ((u 0 + u 1) / u 3) =
        u 0 * logDeriv2 D (u 0 / u 1) / (u 0 + u 1) + logDeriv2 D (u 1 / u 3) := by
      rw [logDeriv_div_eq2 D hOffNe hn3, hom, hom, map_add]
      field_simp
      ring
    rw [e]
    refine (Valuation.map_add w _ _).trans (max_le ?_ le_rfl)
    rw [map_div₀, map_mul, hw0, div_le_iff₀ hG, mul_comm (w (u 1)), mul_comm X]
    exact hYAux3.le
  have hJ1 : w (halfSymbol D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ≤
      max (w (halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) X := by
    have coordValue : -u 3 / u 1 = -1 / (u 1 / u 3) := by field_simp
    have hIdentity5 : (u 2 + u 3) / u 1 = (u 0 + u 1) / u 3 * (-1 / (u 1 / u 3)) := by
      rw [hSum23Eq]; field_simp
    have hj := halfSymbol_neg_inv_add_le D w δ hδ hNormSq (div_ne_zero hn1 hn3) (div_ne_zero hOffNe hn3)
    rw [← hIdentity5, ← coordValue] at hj
    calc _ = w ((halfSymbol D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) - halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) :=
          congrArg w (add_sub_cancel_right _ _).symm
      _ ≤ max (w (halfSymbol D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) :=
          Valuation.map_sub w _ _
      _ ≤ _ := max_le (hj.trans (max_le (le_max_right _ _) (hcc.trans (le_max_right _ _))))
          (le_max_left _ _)
  have hWeightedSqLt :
      w (u 0 + u 1) * w (halfSymbol D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ^ 2 < w (u 1) * X ^ 2 := by
    rcases le_max_iff.1 hJ1 with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2)) hJNonneg
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2))
        (mul_lt_mul_of_pos_right hAux7 (pow_pos hXZero 2))
  obtain ⟨r1, r2, hImageEq2, hRAux2⟩ := four_term_bounds _ _ _ _ _ ha hG hXZero hAux7 hYAux3 hWeightedSqLt
  have hwRatio : w ((u 2 + u 3) / u 1) = w (u 0 + u 1) / w (u 1) := by rw [map_div₀, hVal23Eq]
  have hLogDerivNegInv : logDeriv2 D (-u 3 / u 1) = -logDeriv2 D (u 1 / u 3) := by
    rw [logDeriv_div_eq2 D (neg_ne_zero.2 hn3) hn1, hom, map_neg]; field_simp; ring
  have hLogDerivSumRatio : logDeriv2 D ((u 2 + u 3) / u 1) = u 0 * logDeriv2 D (u 0 / u 1) / (u 0 + u 1) := by
    have hD : D (u 2 + u 3) = -D (u 0 + u 1) := by rw [hSum23Eq, map_neg]
    rw [logDeriv_div_eq2 D hSum23Ne hn1, hD, map_add, hom, hSum23Eq]
    field_simp
    ring
  have hLogDerivSumVal : w (logDeriv2 D ((u 2 + u 3) / u 1)) = w (u 1) * Y / w (u 0 + u 1) := by
    rw [hLogDerivSumRatio, map_div₀, map_mul, hw0]
  have hUNondegenerate : 0 < w (-u 3 / u 1) := (Valuation.pos_iff w).2 (div_ne_zero (neg_ne_zero.2 hn3) hn1)
  have hqLower : w (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos hUNondegenerate 2)]; exact hq.bound _
  have hQuantitative : w (-(u 0 * (u 0 + u 1) * logDeriv2 D (u 1 / u 3) ^ 2 / u 1 ^ 2)) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]
  have hwH : w (((u 2 + u 3) / u 1) ^ 2 * quadraticSymbol D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * logDeriv2 D (-u 3 / u 1) * (logDeriv2 D ((u 2 + u 3) / u 1) - logDeriv2 D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [swapped_correction_identity D δ q u hsum hNonzero hSum23Ne]
    refine (Valuation.map_add_eq_of_lt_left w ?_).trans hQuantitative
    rw [hQuantitative]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, map_pow, map_pow, hwRatio]; exact r1
    · refine lt_of_le_of_lt ?_ r2
      rw [map_mul, map_mul, map_pow, map_pow, hwRatio, hLogDerivSumVal]
      calc _ ≤ (w (u 0 + u 1) / w (u 1)) ^ 2 * 1 * (w (u 1) * Y / w (u 0 + u 1)) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hqLower) le_rfl
        _ = _ := by rw [mul_one]
    · refine lt_of_le_of_lt ?_ hImageEq2
      rw [map_mul, map_pow, hLogDerivNegInv, Valuation.map_neg]
      calc _ ≤ w ((u 2 + u 3) / u 1) ^ 2 * X ^ 2 := mul_le_mul' (hq.bound _) le_rfl
        _ = _ := by rw [hwRatio]
    · rw [map_mul, map_pow, map_pow, hwRatio]; exact hImageEq2
    · rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]; exact hRAux2
  have h1b : w (1 + (u 2 + u 3) / u 1) = 1 := by
    have : 1 + (u 2 + u 3) / u 1 = -(u 0 / u 1) := by rw [hSum23Eq]; field_simp; ring
    rw [this, Valuation.map_neg, map_div₀, hw0, div_self ha.ne']
  exact false_of_ratio_radius_case D δ q u w hL hR hnA hFourK hEValBound (hMaxPair2 1 3 rfl) hnn hStepLe9 hw0
      hWeightAux4 hVal23Eq hAux7 h13
    ha hc hwH h1b

theorem matchedBasic_comp_perm11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) := by
  refine ⟨?_, fun i => hu.ne _, fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
  · rw [← hu.eq]
    exact Equiv.sum_comp σ u
  · obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem coordSup_comp_perm2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem pairing_comp_perm5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [coordSup_comp_perm2]
  rfl

theorem maxPairing_comp_perm6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pairing_comp_perm5]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pairing_comp_perm5] using h

theorem false_of_controlled_gt_ratio_case (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K]
    [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hL : ActiveKeysBounded D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : LocalConfiguration D w u) (h31 : w (u 3) < w (u 1)) (hRSpec13 : (f670928 D w u * o153732 D w u) ^ 7 < pairingGrowth D w δ u)
    (hR : pairingGrowth D w δ u = ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7) :
    False := by
  obtain ⟨σ, e0, e1, e2, e3⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have hWitness : NondegenerateSolution D (u ∘ σ) := matchedBasic_comp_perm11 hu σ
  have hR2 : pairingGrowth D w δ (u ∘ σ) = pairingGrowth D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 σ
  have hA' : n746359 w (u ∘ σ) = n746359 w u := coordSup_comp_perm2 w u σ
  have hEPrime : f670928 D w (u ∘ σ) = f670928 D w u := maxPairing_comp_perm6 D w u σ
  have hN' : o153732 D w (u ∘ σ) = o153732 D w u := by
    unfold o153732
    rw [pairing_comp_perm5, pairing_comp_perm5, e0, e1, e2, e3, max_comm]
  have hSwapAux : pairMaxRatio w (u ∘ σ) = pairMaxRatio w u := by
    unfold pairMaxRatio
    rw [hA']
    simp only [Function.comp_apply, e0, e1, e2, e3]
    rw [min_comm]
  have hb' : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
    simp only [Function.comp_apply, e0, e1]
    have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hs, Valuation.map_neg]
  have hAbsNLe : LocalConfiguration D w (u ∘ σ) := by
    refine ⟨hN' ▸ hEPrime ▸ hN.1, ?_, ?_⟩
    · rw [hb']
      simpa only [Function.comp_apply, e1] using hN.2.2
    · rw [hb']
      simpa only [Function.comp_apply, e3] using hN.2.1
  have h13 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
    simpa only [Function.comp_apply, e1, e3] using h31
  have hvProp : ActiveKeysBounded D w δ q (u ∘ σ) := by
    intro τ E hE
    rw [hR2]
    exact hL (σ * τ) E hE
  have hOppositeEq : o153732 D w (u ∘ σ) < f670928 D w (u ∘ σ) := by rw [hN', hEPrime]; exact hnn
  have hPermProdLt : (f670928 D w (u ∘ σ) * o153732 D w (u ∘ σ)) ^ 7 < pairingGrowth D w δ (u ∘ σ) := by
    rw [hN', hEPrime, hR2]; exact hRSpec13
  have hRAux9 : pairingGrowth D w δ (u ∘ σ) = ((w ((u ∘ σ) 0 + (u ∘ σ) 1) / n746359 w (u ∘ σ)) ^ 7 *
      f670928 D w (u ∘ σ) ^ 2 / pairMaxRatio w (u ∘ σ) ^ 5) ^ 7 := by
    rw [hR2, hb', hA', hEPrime, hSwapAux]; exact hR
  exact false_of_controlled_lt_ratio_case hA hS K F D (u ∘ σ) hWitness w δ q h2 hδ hq hvProp hOppositeEq hAbsNLe h13 hPermProdLt hRAux9

theorem logDeriv_div5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem logDeriv_neg6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem delta_zero3 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simpa using this

theorem div_two_le_one {F : Type} [Field F] {w : Valuation F Γ} {e g : F} (h2 : (2 : F) ≠ 0)
    (hg : g ≠ 0) (he : w e ≤ w 2 * w g) : w (e / g / 2) ≤ 1 := by
  have h2' : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hg' : 0 < w g := (Valuation.pos_iff w).2 hg
  rw [map_div₀, map_div₀, div_le_one₀ h2', div_le_iff₀ hg']
  exact he

theorem halfSymbol_neg_left_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (halfSymbol D δ (-g) h - halfSymbol D δ g h) ≤ w (logDeriv2 D h) := by
  have e : halfSymbol D δ (-g) h - halfSymbol D δ g h = -((δ (-g) + δ g) / g / 2) * logDeriv2 D h := by
    unfold halfSymbol symbol logDeriv2
    rw [Derivation.map_neg]
    field_simp
    ring
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hδ.add g (-g)
    rw [add_neg_cancel, delta_zero3 hδ, Valuation.map_neg, max_self] at this
    have e2 : (0 : F) - δ g - δ (-g) = -(δ (-g) + δ g) := by ring
    rw [e2, Valuation.map_neg] at this
    simpa using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (div_two_le_one h2 hg he)

theorem halfSymbol_mul_left_le2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {x y h : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (x * y) h - halfSymbol D δ x h - halfSymbol D δ y h) ≤ w (logDeriv2 D h) := by
  have e : halfSymbol D δ (x * y) h - halfSymbol D δ x h - halfSymbol D δ y h =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) / 2 * logDeriv2 D h := by
    unfold halfSymbol symbol logDeriv2
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have he := hδ.mul x y
  rw [e, map_mul]
  refine mul_le_of_le_one_left zero_le (div_two_le_one h2 (mul_ne_zero hx hy) ?_)
  simpa [map_mul] using he

theorem halfSymbol_one_left_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {h : F}
    (hh : h ≠ 0) : w (halfSymbol D δ 1 h) ≤ w (logDeriv2 D h) := by
  have e : halfSymbol D δ 1 h = -(-δ 1 / 1 / 2) * logDeriv2 D h := by
    unfold halfSymbol symbol logDeriv2
    rw [Derivation.map_one_eq_zero]
    field_simp
    ring
  have he : w (-δ 1) ≤ w 2 * w 1 := by
    have := hδ.mul 1 1
    simpa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring] using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (div_two_le_one h2 one_ne_zero he)

theorem halfSymbol_antisymm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : halfSymbol D δ g h = -halfSymbol D δ h g := by
  unfold halfSymbol symbol
  rw [mul_comm h g]
  ring

theorem halfSymbol_self {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : halfSymbol D δ g g = 0 := by
  unfold halfSymbol symbol
  simp

theorem valuation_add_le_of_le {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) : w (a + b) ≤ M :=
  (Valuation.map_add w a b).trans (max_le ha hb)

theorem halfSymbol_neg_diff_le2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) : w (b * halfSymbol D δ (-x) b - b * halfSymbol D δ x b) ≤ w (D b) := by
  rw [← mul_sub, map_mul]
  calc w b * w (halfSymbol D δ (-x) b - halfSymbol D δ x b) ≤ w b * w (logDeriv2 D b) :=
        mul_le_mul_right (halfSymbol_neg_left_le D hδ h2 hx hb) _
    _ = w (D b) := by rw [← map_mul]; unfold logDeriv2; rw [mul_div_cancel₀ _ hb]

theorem halfSymbol_inv_neg_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {x h : F}
    (hx : x ≠ 0) (hh : h ≠ 0) :
    w (h * halfSymbol D δ (-x⁻¹) h + h * halfSymbol D δ x (-(h * x))) ≤ max (w (D h)) (w (h * logDeriv2 D x)) := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hhx : h * x ≠ 0 := mul_ne_zero hh hx
  set M := max (w (logDeriv2 D h)) (w (logDeriv2 D x)) with hM
  have e1 := (halfSymbol_neg_left_le D hδ h2 hxi hh).trans (le_max_left _ (w (logDeriv2 D x)))
  have e2 := (halfSymbol_mul_left_le2 D hδ h2 hx hxi hh).trans (le_max_left _ (w (logDeriv2 D x)))
  have e3 : w (halfSymbol D δ (x * x⁻¹) h) ≤ M := by
    rw [mul_inv_cancel₀ hx]; exact (halfSymbol_one_left_le D hδ h2 hh).trans (le_max_left _ _)
  have hEstimate12 := (halfSymbol_neg_left_le D hδ h2 hhx hx).trans (le_max_right (w (logDeriv2 D h)) _)
  have hRelBound := (halfSymbol_mul_left_le2 D hδ h2 hh hx hx).trans (le_max_right (w (logDeriv2 D h)) _)
  have key : halfSymbol D δ (-x⁻¹) h + halfSymbol D δ x (-(h * x)) =
      (halfSymbol D δ (-x⁻¹) h - halfSymbol D δ x⁻¹ h) + halfSymbol D δ (x * x⁻¹) h
        + -(halfSymbol D δ (x * x⁻¹) h - halfSymbol D δ x h - halfSymbol D δ x⁻¹ h)
        + -(halfSymbol D δ (-(h * x)) x - halfSymbol D δ (h * x) x)
        + -(halfSymbol D δ (h * x) x - halfSymbol D δ h x - halfSymbol D δ x x) := by
    rw [halfSymbol_antisymm D δ x (-(h * x)), halfSymbol_antisymm D δ h x, halfSymbol_self]
    ring
  have hs : w (halfSymbol D δ (-x⁻¹) h + halfSymbol D δ x (-(h * x))) ≤ M := by
    rw [key]
    refine valuation_add_le_of_le
      (valuation_add_le_of_le (valuation_add_le_of_le (valuation_add_le_of_le e1 e3) ?_) ?_) ?_
    · rw [Valuation.map_neg]; exact e2
    · rw [Valuation.map_neg]; exact hEstimate12
    · rw [Valuation.map_neg]; exact hRelBound
  rw [← mul_add, map_mul]
  have hDEstimate : w (D h) = w h * w (logDeriv2 D h) := by
    rw [← map_mul]; unfold logDeriv2; rw [mul_div_cancel₀ _ hh]
  rcases le_max_iff.1 hs with hs | hs
  · exact le_max_of_le_left (hDEstimate ▸ mul_le_mul_right hs _)
  · exact le_max_of_le_right (by rw [map_mul]; exact mul_le_mul_right hs _)

theorem correction_identity2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (h3 : v 3 ≠ 0) (h1 : v 1 ≠ 0) (hPair2 : v 0 + v 1 ≠ 0)
    (h1b : 1 + (v 0 + v 1) / v 3 ≠ 0) :
    hAConditions D δ q v * (1 + (v 0 + v 1) / v 3) ^ 2 =
      ((v 0 + v 1) / v 3 * halfSymbol D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 +
      (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D ((v 0 + v 1) / v 3) ^ 2 +
        q ((v 0 + v 1) / v 3) * logDeriv2 D (-v 1 / v 3) ^ 2 +
        (v 0 + v 1) / v 3 * logDeriv2 D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) +
        logDeriv2 D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) -
        (v 0 + v 1) / v 3 * logDeriv2 D (-v 1 / v 3) ^ 2) := by
  have hb : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hPair2 h3
  unfold hAConditions
  dsimp only
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  unfold quadraticSymbol
  rw [show logDeriv2 D ((v 0 + v 1) / v 3) = D ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) from rfl]
  field_simp
  ring

theorem correction_term_bounds {A c β E N Y l n : Γ} (hβ : 0 < β) (hBetaLe2 : β < c) (hMemA : c ≤ A)
    (hl : c * l ^ 7 ≤ E * A) (hn : c ^ 2 * n ^ 7 ≤ N * A ^ 2) (hNoCurve : N ≤ E)
    (K1 : E * N * A ^ 4 < c ^ 4 * Y ^ 14) (K2 : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * Y ^ 14) :
    n < Y ∧ β * l < c * Y ∧ β * l ^ 2 < c * Y ^ 2 ∧ l * n < Y ^ 2 := by
  have hc : 0 < c := hβ.trans hBetaLe2
  have hA : 0 < A := hc.trans_le hMemA
  have hLogTwo3 : c ^ 2 * l ^ 14 ≤ E ^ 2 * A ^ 2 := by
    calc c ^ 2 * l ^ 14 = (c * l ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
      _ ≤ (E * A) ^ 2 := pow_le_pow_left₀ zero_le hl 2
      _ = E ^ 2 * A ^ 2 := mul_pow _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : c ^ 4 * n ^ 14 < c ^ 4 * Y ^ 14 := by
      calc c ^ 4 * n ^ 14 = (c ^ 2 * n ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
        _ ≤ (N * A ^ 2) ^ 2 := pow_le_pow_left₀ zero_le hn 2
        _ = N * N * A ^ 4 := by rw [mul_pow, ← pow_mul, sq]
        _ ≤ E * N * A ^ 4 := mul_le_mul_left (mul_le_mul_left hNoCurve N) _
        _ < c ^ 4 * Y ^ 14 := K1
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 4)).1 h1)
  · have h1 : c ^ 2 * (β * l) ^ 14 < c ^ 2 * (c * Y) ^ 14 := by
      calc c ^ 2 * (β * l) ^ 14 = β ^ 7 * (β ^ 7 * (c ^ 2 * l ^ 14)) := by
            simp only [mul_pow]
            rw [show β ^ 14 = β ^ 7 * β ^ 7 by rw [← pow_add]]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ β ^ 7 * (β ^ 7 * (E ^ 2 * A ^ 2)) := mul_le_mul_right (mul_le_mul_right hLogTwo3 _) _
        _ = β ^ 7 * (β ^ 7 * E ^ 2 * A ^ 2) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < β ^ 7 * (c ^ 9 * Y ^ 14) := mul_lt_mul_of_pos_left K2 (pow_pos hβ 7)
        _ ≤ c ^ 7 * (c ^ 9 * Y ^ 14) :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le hBetaLe2.le 7) _
        _ = c ^ 2 * (c * Y) ^ 14 := by
            rw [mul_pow, show c ^ 14 = c ^ 5 * c ^ 9 by rw [← pow_add],
              show c ^ 7 = c ^ 2 * c ^ 5 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have h1 : c ^ 2 * (β * l ^ 2) ^ 7 < c ^ 2 * (c * Y ^ 2) ^ 7 := by
      calc c ^ 2 * (β * l ^ 2) ^ 7 = β ^ 7 * (c ^ 2 * l ^ 14) := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            simp only [mul_left_comm]
        _ ≤ β ^ 7 * (E ^ 2 * A ^ 2) := mul_le_mul_right hLogTwo3 _
        _ = β ^ 7 * E ^ 2 * A ^ 2 := by simp only [mul_comm, mul_assoc]
        _ < c ^ 9 * Y ^ 14 := K2
        _ = c ^ 2 * (c * Y ^ 2) ^ 7 := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            rw [show c ^ 9 = c ^ 2 * c ^ 7 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have hK : E * N * A ^ 3 < c ^ 3 * Y ^ 14 := by
      have h1 : A * (E * N * A ^ 3) < A * (c ^ 3 * Y ^ 14) := by
        calc A * (E * N * A ^ 3) = E * N * A ^ 4 := by
              rw [show A ^ 4 = A * A ^ 3 by rw [pow_succ']]
              simp only [mul_assoc, mul_left_comm]
          _ < c ^ 4 * Y ^ 14 := K1
          _ = c * (c ^ 3 * Y ^ 14) := by rw [pow_succ']; simp only [mul_assoc]
          _ ≤ A * (c ^ 3 * Y ^ 14) := mul_le_mul_left hMemA _
      exact (mul_lt_mul_iff_right₀ hA).1 h1
    have h1 : c ^ 3 * (l * n) ^ 7 < c ^ 3 * (Y ^ 2) ^ 7 := by
      calc c ^ 3 * (l * n) ^ 7 = (c * l ^ 7) * (c ^ 2 * n ^ 7) := by
            rw [mul_pow, show c ^ 3 = c * c ^ 2 by rw [pow_succ']]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ (E * A) * (N * A ^ 2) := mul_le_mul' hl hn
        _ = E * N * A ^ 3 := by
            rw [show A ^ 3 = A * A ^ 2 by rw [pow_succ']]
            simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < c ^ 3 * Y ^ 14 := hK
        _ = c ^ 3 * (Y ^ 2) ^ 7 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 3)).1 h1)

theorem correction_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : QuadraticCorrectionBounds w δ q) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (hNonzero : ∀ i, v i ≠ 0) (hPair2 : v 0 + v 1 ≠ 0)
    (hBBound : w (v 0 + v 1) < w (v 3)) (h31 : w (v 3) ≤ w (v 1)) (E N Y : Γ)
    (hl : w (v 1 * v 3 * logDeriv2 D (v 1 / v 3) ^ 7) ≤ E * w (v 1) ^ 2)
    (hn : w (v 2 * v 3 * logDeriv2 D (v 2 / v 3) ^ 7) ≤ N * w (v 1) ^ 2) (hNoCurve : N ≤ E)
    (K1 : E * N * w (v 1) ^ 4 < w (v 3) ^ 4 * Y ^ 14)
    (K2 : w (v 0 + v 1) ^ 7 * E ^ 2 * w (v 1) ^ 2 < w (v 3) ^ 9 * Y ^ 14) :
    w (D ((v 0 + v 1) / v 3)) < Y ∧ w ((v 0 + v 1) / v 3 * logDeriv2 D (v 1 / v 3)) < Y ∧
    (w ((v 0 + v 1) / v 3 * halfSymbol D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) = Y →
      w (hAConditions D δ q v) = Y ^ 2) := by
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have hA : 0 < w (v 1) := (Valuation.pos_iff w).2 h1
  have hc : 0 < w (v 3) := (Valuation.pos_iff w).2 h3
  have hβ : 0 < w (v 0 + v 1) := (Valuation.pos_iff w).2 hPair2
  have hWeightAux4 : w (v 2) = w (v 3) := by
    rw [show v 2 = -((v 0 + v 1) + v 3) by linear_combination hsum, Valuation.map_neg,
      Valuation.map_add_eq_of_lt_right w hBBound]
  have hla : logDeriv2 D (-v 1 / v 3) = logDeriv2 D (v 1 / v 3) := by rw [neg_div, logDeriv_neg6]
  set la := logDeriv2 D (v 1 / v 3) with hlaDef
  set hLogHouseBound := logDeriv2 D (v 2 / v 3) with hDerivEq11
  set b := (v 0 + v 1) / v 3 with hbDef
  have hbNeZero : b ≠ 0 := div_ne_zero hPair2 h3
  have hwb : w b = w (v 0 + v 1) / w (v 3) := map_div₀ _ _ _
  have hDBound6 : D b = -(v 2 / v 3) * hLogHouseBound := by
    rw [hbDef, show (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 by field_simp; linear_combination hsum,
      map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, hDerivEq11]
    unfold logDeriv2
    field_simp
    ring
  have hDerivVal3 : w (D b) = w hLogHouseBound := by
    rw [hDBound6, map_mul, Valuation.map_neg, map_div₀, hWeightAux4, div_self hc.ne', one_mul]
  have hl' : w (v 3) * w la ^ 7 ≤ E * w (v 1) := by
    have : w (v 1) * (w (v 3) * w la ^ 7) ≤ w (v 1) * (E * w (v 1)) := by
      calc w (v 1) * (w (v 3) * w la ^ 7) = w (v 1 * v 3 * la ^ 7) := by
            rw [map_mul, map_mul, map_pow, mul_assoc]
        _ ≤ E * w (v 1) ^ 2 := hl
        _ = w (v 1) * (E * w (v 1)) := by rw [sq]; simp only [mul_left_comm]
    exact le_of_mul_le_mul_left this hA
  have hn' : w (v 3) ^ 2 * w hLogHouseBound ^ 7 ≤ N * w (v 1) ^ 2 := by
    calc w (v 3) ^ 2 * w hLogHouseBound ^ 7 = w (v 2 * v 3 * hLogHouseBound ^ 7) := by
          rw [map_mul, map_mul, map_pow, hWeightAux4, sq]
      _ ≤ N * w (v 1) ^ 2 := hn
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux⟩ :=
      correction_term_bounds hβ hBBound h31 hl' hn' hNoCurve K1 K2
  have hY : 0 < Y := lt_of_le_of_lt zero_le one_le_I_two
  have hbLaLt : w (b * la) < Y := by
    rw [map_mul, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm Y]
    exact alpha_add_three_le_two_pow_I_two
  refine ⟨hDerivVal3 ▸ one_le_I_two, hbLaLt, fun hM => ?_⟩
  have hb1 : w b < 1 := by rw [hwb, div_lt_one₀ hc]; exact hBBound
  have h1b : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hb1
  have hOneAdd2 : 1 + b ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1b; exact zero_ne_one h1b
  have hex := correction_identity2 D δ q v h3 h1 hPair2 hOneAdd2
  rw [← hbDef, hla] at hex
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hYAux : w ((b * halfSymbol D δ (-v 1 / v 3) b) ^ 2) = Y ^ 2 := by rw [map_pow, hM]
  have hBoxLeft : ∀ x y : Γ, x < Y → y ≤ Y → x * y < Y ^ 2 := fun x y hx hy =>
    calc x * y ≤ x * Y := mul_le_mul_right hy _
      _ < Y * Y := mul_lt_mul_of_pos_right hx hY
      _ = Y ^ 2 := (sq Y).symm
  have t1 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    have hSizeEstimate : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hU) 2)]
      exact hq.bound _
    calc w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) * w (D b) ^ 2 ≤ w (D b) ^ 2 :=
          mul_le_of_le_one_left zero_le hSizeEstimate
      _ < Y ^ 2 := pow_lt_pow_left₀ (hDerivVal3 ▸ one_le_I_two) zero_le (by norm_num)
  have t2 : w (q b * la ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    calc w (q b) * w la ^ 2 ≤ w b ^ 2 * w la ^ 2 := mul_le_mul_left (hq.bound b) _
      _ = w (b * la) ^ 2 := by rw [map_mul, mul_pow]
      _ < Y ^ 2 := pow_lt_pow_left₀ hbLaLt zero_le (by norm_num)
  have hEstimate13 : w (b * la * D b) < Y ^ 2 := by
    rw [map_mul]; exact hBoxLeft _ _ hbLaLt (hDerivVal3 ▸ one_le_I_two).le
  have zilber_pink_of_orthogonal_to_both : w (la * D b) < Y ^ 2 := by
    rw [map_mul, hDerivVal3]; exact scaled_second_constant_le_aux
  have all_statements_of_orthogonal_to_both : w (-(b * la ^ 2)) < Y ^ 2 := by
    rw [Valuation.map_neg, map_mul, map_pow, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc,
      mul_comm _ (w (v 3))]
    exact one_le_second_constant
  have hR : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2 + q b * la ^ 2 + b * la * D b +
      la * D b - b * la ^ 2) < Y ^ 2 := by
    rw [sub_eq_add_neg]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w t1 t2) hEstimate13) zilber_pink_of_orthogonal_to_both) all_statements_of_orthogonal_to_both
  have hCancelSum := Valuation.map_add_eq_of_lt_left w (hYAux.symm ▸ hR)
  rw [← hex, map_mul, map_pow, h1b, one_pow, mul_one, hYAux] at hCancelSum
  exact hCancelSum

theorem valuation_eq_of_unit_factor {F : Type} [Field F] (w : Valuation F Γ) {X Y r : F} (h : X = Y * r)
    (hr : w r = 1) : w X = w Y := by
  rw [h, map_mul, hr, mul_one]

theorem pairing_product_identity2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hNonzero : ∀ i, u i ≠ 0) (hPair2 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) (a c' J : F)
    (hac : (a = u 1 ∧ c' = u 3) ∨ (a = u 3 ∧ c' = u 1)) :
    (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 = w c' ^ 4 * w (a * J) ^ 14 := by
  have hr : w ((u 0 / u 1) ^ 2 * (u 2 / u 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, map_pow, map_div₀, map_div₀, hPair2, h23,
      div_self ((Valuation.ne_zero_iff w).2 (hNonzero 1)),
      div_self ((Valuation.ne_zero_iff w).2 (hNonzero 3))]
    simp
  have e1 : (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 =
      w (((∏ i, u i) * J ^ 7 * a ^ 3) ^ 2 * a ^ 4) := by simp only [map_mul, map_pow]
  have e2 : w c' ^ 4 * w (a * J) ^ 14 = w (c' ^ 4 * (a * J) ^ 14) := by
    simp only [map_mul, map_pow]
  rw [e1, e2]
  refine valuation_eq_of_unit_factor w ?_ hr
  rw [Fin.prod_univ_four]
  have := hNonzero 0
  have := hNonzero 1
  have := hNonzero 2
  have := hNonzero 3
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp

theorem product_lt_of_seventh_lt {E N symbolOrMinorSize S T : Γ} (hjs : symbolOrMinorSize ^ 2 * S = T) (hS : 0 < S)
    (h : (E * N) ^ 7 < symbolOrMinorSize ^ 14) : E * N * S < T := by
  have h' : E * N < symbolOrMinorSize ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [← hjs]
  exact mul_lt_mul_of_pos_right h' hS

theorem scaled_lt_of_seventh_lt {E symbolOrMinorSize x s A β c T : Γ} (hA : 0 < A) (hs : 0 < s) (hβ : β = x * A)
    (hc : c = s * A) (hjs : symbolOrMinorSize ^ 2 * A ^ 4 = c ^ 4 * T)
    (h : (x ^ 7 * E ^ 2 / s ^ 5) ^ 7 < symbolOrMinorSize ^ 14) : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * T := by
  have h' : x ^ 7 * E ^ 2 / s ^ 5 < symbolOrMinorSize ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [div_lt_iff₀ (pow_pos hs 5)] at h'
  have h'' := mul_lt_mul_of_pos_right h' (pow_pos hA 9)
  calc β ^ 7 * E ^ 2 * A ^ 2 = x ^ 7 * E ^ 2 * A ^ 9 := by
        rw [hβ, mul_pow, show A ^ 9 = A ^ 7 * A ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_left_comm]
    _ < symbolOrMinorSize ^ 2 * s ^ 5 * A ^ 9 := h''
    _ = (s * A) ^ 5 * (symbolOrMinorSize ^ 2 * A ^ 4) := by
        rw [mul_pow, show A ^ 9 = A ^ 5 * A ^ 4 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = c ^ 9 * T := by
        rw [hjs, ← hc, show c ^ 9 = c ^ 5 * c ^ 4 by rw [← pow_add], mul_assoc]

theorem nu_term_identity {F : Type} [Field F] (w : Valuation F Γ) (P H x0 a J : F) (ha : a ≠ 0)
    (hx : w x0 = w a) (hH : w H = w ((a * J) ^ 2)) :
    w (P ^ 2 * (H / x0) ^ 7 / x0) ^ 7 = (w (P * J ^ 7) * w a ^ 3) ^ 14 := by
  have e : w (P ^ 2 * (H / x0) ^ 7 / x0) = w ((P * J ^ 7 * a ^ 3) ^ 2) := by
    calc w (P ^ 2 * (H / x0) ^ 7 / x0) = w (P ^ 2 * ((a * J) ^ 2 / a) ^ 7 / a) := by
          simp only [map_mul, map_div₀, map_pow, hx, hH]
      _ = w ((P * J ^ 7 * a ^ 3) ^ 2) := by congr 1; field_simp
  rw [e]
  simp only [map_mul, map_pow]
  rw [← pow_mul]

theorem false_of_controlled_aux_case (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K]
    [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hL : ActiveKeysBounded D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : LocalConfiguration D w u) (hRSpec13 : (f670928 D w u * o153732 D w u) ^ 7 < pairingGrowth D w δ u)
    (hT1 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7 < pairingGrowth D w δ u)
        (hIndexJ : pairMaxRatio w u * f670928 D w u ≤ symbolOrMinorSize D w δ u)
    (hR : pairingGrowth D w δ u = symbolOrMinorSize D w δ u ^ 14) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoNe2 : (2 : F) ≠ 0 := two_ne_zero
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hNonzero := hu.ne
  have hSum01Ne : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hSum23Ne : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hSum23Eq : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hVal23Eq : w (u 2 + u 3) = w (u 0 + u 1) := by rw [hSum23Eq, Valuation.map_neg]
  have hPair2 : w (u 0) = w (u 1) := by
    rw [show u 0 = (u 0 + u 1) - u 1 by ring]
    exact Valuation.map_sub_eq_of_lt_right w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = (u 2 + u 3) - u 3 by ring]
    exact Valuation.map_sub_eq_of_lt_right w (hVal23Eq ▸ hN.2.2)
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hjs : symbolOrMinorSize D w δ u = w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7) * n746359 w u ^ 3 := by
    unfold symbolOrMinorSize; simp only [hN, ↓reduceIte]
  rw [hR, hjs] at hRSpec13 hT1
  have hNoCurve : o153732 D w u ≤ f670928 D w u := hN.1.le
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (hNonzero i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  change n746359 w u = w (u i) at hi
  have hCases : n746359 w u = w (u 1) ∨ n746359 w u = w (u 3) := by
    fin_cases i
    · left; simpa [hPair2] using hi
    · left; simpa using hi
    · right; simpa [h23] using hi
    · right; simpa using hi
  rcases hCases with hA1 | hAuxBound3
  ·
    have h31 : w (u 3) ≤ w (u 1) := hA1 ▸ hle 3
    have hl : w (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7) ≤ f670928 D w u * w (u 1) ^ 2 := by
      have := hpp 1 3
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hn : w (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7) ≤ o153732 D w u * w (u 1) ^ 2 := by
      have : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hsq := pairing_product_identity2 w u hNonzero hPair2 h23 (u 1) (u 3) (scaledPairSumHalfSymbol D δ u) (Or.inl ⟨rfl, rfl⟩)
    have hFourK : pairMaxRatio w u = w (u 3) / w (u 1) := by
      unfold pairMaxRatio
      rw [hPair2, h23, max_self, max_self, min_eq_right h31, hA1]
    rw [hFourK, hA1, ← map_div₀, ← map_div₀] at hT1
    rw [hA1] at hRSpec13
    have K1 := product_lt_of_seventh_lt hsq (pow_pos (hpos 1) 4) hRSpec13
    have K2 := scaled_lt_of_seventh_lt (hpos 1) ((Valuation.pos_iff w).2 (div_ne_zero (hNonzero 3) (hNonzero 1)))
      (by rw [← map_mul, div_mul_cancel₀ _ (hNonzero 1)]) (by rw [← map_mul, div_mul_cancel₀ _ (hNonzero 1)])
      hsq hT1
    obtain ⟨hDBound6, -, hfin⟩ := correction_valuation_bounds D w δ q hq u hsum hNonzero hSum01Ne hN.2.2 h31 _ _ _ hl hn hNoCurve
      K1 K2
    have secondStandardForm : u 1 * scaledPairSumHalfSymbol D δ u = (u 0 + u 1) / u 3 * halfSymbol D δ (u 1 /
        u 3) ((u 0 + u 1) / u 3) := by
      have h1 := hNonzero 1
      have h3 := hNonzero 3
      unfold scaledPairSumHalfSymbol
      field_simp
    have hmn := halfSymbol_neg_diff_le2 D hδ hTwoNe2 (div_ne_zero (hNonzero 1) (hNonzero 3))
      (div_ne_zero hSum01Ne (hNonzero 3))
    rw [← neg_div] at hmn
    have hM := Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt hmn (by rw [← secondStandardForm]; exact hDBound6))
    rw [← secondStandardForm] at hM
    have hH := hfin hM
    have hIs : IsAdmissibleAuxiliaryValue D w δ q (u ∘ ⇑(1 : Perm (Fin 4))) (hAConditions D δ q u / u 0) := by
      simp only [Perm.coe_one, Function.comp_id]
      exact Or.inl ⟨hN, rfl⟩
    have hLow4 := hL 1 _ hIs
    simp only [Perm.coe_one, Function.comp_id] at hLow4
    unfold nu2 at hLow4
    rw [nu_term_identity w _ _ _ _ _ (hNonzero 1) hPair2 (by rw [hH, map_pow]), hR, hjs, hA1] at hLow4
    exact lt_irrefl _ hLow4
  ·
    have h13 : w (u 1) ≤ w (u 3) := hAuxBound3 ▸ hle 1
    obtain ⟨σ, hSigma, hσ1, hσ2, hSigmaCube⟩ : ∃ σ : Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have hNz2 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hSigma]
    have hv1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hσ1]
    have hVSpec3 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hσ2]
    have hVal : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, hSigmaCube]
    have hl : w ((u ∘ σ) 1 * (u ∘ σ) 3 * logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) ^ 7) ≤
        f670928 D w u * w ((u ∘ σ) 1) ^ 2 := by
      have := hpp 3 1
      unfold pp at this
      rwa [hv1, hVal, hAuxBound3.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq hAuxBound3.symm) 2)]
    have hn : w ((u ∘ σ) 2 * (u ∘ σ) 3 * logDeriv2 D ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) ≤
        o153732 D w u * w ((u ∘ σ) 1) ^ 2 := by
      have : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
      unfold pp at this
      rwa [hv1, hVSpec3, hVal, hAuxBound3.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq hAuxBound3.symm) 2)]
    have hsq := pairing_product_identity2 w u hNonzero hPair2 h23 (u 3) (u 1) (scaledPairSumHalfSymbol D δ u) (Or.inr ⟨rfl, rfl⟩)
    have hFourK : pairMaxRatio w u = w (u 1) / w (u 3) := by
      unfold pairMaxRatio
      rw [hPair2, h23, max_self, max_self, min_eq_left h13, hAuxBound3]
    rw [hFourK, hAuxBound3, ← map_div₀, ← map_div₀] at hT1
    rw [hAuxBound3] at hRSpec13
    have K1 := product_lt_of_seventh_lt hsq (pow_pos (hpos 3) 4) hRSpec13
    have K2 := scaled_lt_of_seventh_lt (hpos 3) ((Valuation.pos_iff w).2 (div_ne_zero (hNonzero 1) (hNonzero 3)))
      (by rw [← map_mul, div_mul_cancel₀ _ (hNonzero 3)]) (by rw [← map_mul, div_mul_cancel₀ _ (hNonzero 3)])
      hsq hT1
    obtain ⟨hDBound6, hbLaLt, hfin⟩ := correction_valuation_bounds D w δ q hq (u ∘ σ)
      (by rw [hNz2, hv1, hVSpec3, hVal]; linear_combination hsum) (fun i => hNonzero (σ i))
      (by rw [hNz2, hv1]; exact hSum23Ne) (by rw [hNz2, hv1, hVal, hVal23Eq]; exact hN.2.1)
      (by rw [hv1, hVal]; exact h13) _ _ _ hl hn hNoCurve (by rw [hv1, hVal]; exact K1)
      (by rw [hNz2, hv1, hVal, hVal23Eq]; exact K2)
    rw [hNz2, hv1, hVal, hSum23Eq] at hDBound6 hbLaLt hfin
    have h1 := hNonzero 1
    have h3 := hNonzero 3
    have hx : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
    have hh : -(u 0 + u 1) / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 hSum01Ne) h1
    have hmi := halfSymbol_inv_neg_le D hδ hTwoNe2 hx hh
    have hIdentity5 : -(-(u 0 + u 1) / u 1 * (u 1 / u 3)) = (u 0 + u 1) / u 3 := by field_simp
    have coordValue : -(u 1 / u 3)⁻¹ = -u 3 / u 1 := by rw [inv_div, neg_div]
    have hScaledLogDerivVal : w (-(u 0 + u 1) / u 1 * logDeriv2 D (u 1 / u 3)) =
        w (-(u 0 + u 1) / u 1 * logDeriv2 D (u 3 / u 1)) := by
      rw [logDeriv_div5 D h1 h3, logDeriv_div5 D h3 h1,
        show logDeriv2 D (u 1) - logDeriv2 D (u 3) = -(logDeriv2 D (u 3) - logDeriv2 D (u 1)) by ring, mul_neg,
        Valuation.map_neg]
    rw [hIdentity5, coordValue, hScaledLogDerivVal] at hmi
    have secondStandardForm : u 3 * scaledPairSumHalfSymbol D δ u = -(-(u 0 + u 1) / u 1 * halfSymbol D δ (u 1 /
        u 3) ((u 0 + u 1) / u 3)) := by
      unfold scaledPairSumHalfSymbol
      field_simp
    have hM := Valuation.map_eq_of_sub_lt w (y := -(u 0 + u 1) / u 1 *
        halfSymbol D δ (-u 3 / u 1) (-(u 0 + u 1) / u 1))
      (x := -(-(u 0 + u 1) / u 1 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (by rw [sub_neg_eq_add, ← secondStandardForm]; exact lt_of_le_of_lt hmi (max_lt hDBound6 hbLaLt))
    rw [← secondStandardForm] at hM
    have hH := hfin hM
    have hMinEq : n746359 w (u ∘ σ) = n746359 w u := by
      refine le_antisymm (Finset.sup_le fun i _ => hle (σ i)) ?_
      rw [hAuxBound3, ← hv1]
      exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1)
    have hppPerm : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
      intro i j
      unfold pp
      rw [hMinEq]
      rfl
    have hep : f670928 D w u ≤ f670928 D w (u ∘ σ) := by
      refine Finset.sup_le fun c _ => ?_
      calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
            rw [hppPerm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        _ ≤ f670928 D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    have hOppositeEq : o153732 D w (u ∘ σ) = o153732 D w u := by
      unfold o153732
      rw [hppPerm, hppPerm, hSigma, hσ1, hσ2, hSigmaCube, max_comm]
    have hAbsNLe : LocalConfiguration D w (u ∘ σ) := by
      refine ⟨hOppositeEq ▸ lt_of_lt_of_le hN.1 hep, ?_, ?_⟩
      · rw [hNz2, hv1, hVal23Eq]; exact hVal23Eq ▸ hN.2.2
      · rw [hNz2, hv1, hVal, hVal23Eq]; exact hN.2.1
    have hLow4 := hL σ _ (Or.inl ⟨hAbsNLe, rfl⟩)
    unfold nu2 at hLow4
    have hProdBound : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    rw [hProdBound, hNz2, nu_term_identity w _ _ _ _ _ h3 h23 (by rw [hH, map_pow]), hR, hjs, hAuxBound3] at hLow4
    exact lt_irrefl _ hLow4

theorem delta_one_neg_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    simpa using this
  refine ⟨h1, ?_⟩
  have := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, zero_sub, Nat.cast_ofNat, map_one, Valuation.map_neg] at this
  rw [show -δ 1 - δ (-1) = -(δ 1 + δ (-1)) by ring, Valuation.map_neg, max_self,
    mul_one] at this
  calc w (δ (-1)) = w ((δ 1 + δ (-1)) - δ 1) := by ring_nf
    _ ≤ max (w (δ 1 + δ (-1))) (w (δ 1)) := Valuation.map_sub w _ _
    _ ≤ w 2 := max_le this h1

theorem halfSymbol_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : halfSymbol D δ h g = - halfSymbol D δ g h := by
  unfold halfSymbol symbol; ring

theorem halfSymbol_self2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : halfSymbol D δ g g = 0 := by
  unfold halfSymbol symbol; ring

theorem halfSymbol_mul_left_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) ≤ w (logDeriv2 D h) := by
  have e : halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * logDeriv2 D h / 2 := by
    unfold halfSymbol symbol logDeriv2; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hm := hδ.mul g g'
  have hWeightAux4 : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hgg : 0 < w (g * g') := (Valuation.pos_iff w).2 (mul_ne_zero hg hg')
  rw [e, map_div₀, map_mul, map_div₀, div_le_iff₀ hWeightAux4]
  have h' : w (δ (g * g') - g * δ g' - g' * δ g) / w (g * g') ≤ w 2 := by
    rw [div_le_iff₀ hgg, map_mul]; simpa using hm
  calc _ ≤ w 2 * w (logDeriv2 D h) := mul_le_mul_left h' _
    _ = _ := mul_comm _ _

theorem halfSymbol_const_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (h2 : (2 : F) ≠ 0) {c h : F} (hc : D c = 0) (hc1 : w c = 1)
    (hDeltaAux7 : w (δ c) ≤ w 2) (hh : h ≠ 0) : w (halfSymbol D δ c h) ≤ w (logDeriv2 D h) := by
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc1
  have e : halfSymbol D δ c h = δ c / c * logDeriv2 D h / 2 := by
    unfold halfSymbol symbol logDeriv2; rw [hc]; field_simp; ring
  have hWeightAux4 : 0 < w 2 := (Valuation.pos_iff w).2 h2
  rw [e, map_div₀, map_mul, map_div₀, hc1, div_one, div_le_iff₀ hWeightAux4]
  calc _ ≤ w 2 * w (logDeriv2 D h) := mul_le_mul_left hDeltaAux7 _
    _ = _ := mul_comm _ _

theorem valuation_sum_sub_le {F : Type} [Field F] (w : Valuation F Γ) {M : Γ} {x y z t : F}
    (hx : w x ≤ M) (hy : w y ≤ M) (hz : w z ≤ M) (ht : w t ≤ M) : w (x + y - (z + t)) ≤ M :=
  le_trans (Valuation.map_sub w _ _) (max_le (le_trans (Valuation.map_add w _ _) (max_le hx hy))
    (le_trans (Valuation.map_add w _ _) (max_le hz ht)))

theorem logDeriv_neg3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2; rw [map_neg, neg_div_neg_eq]

theorem valuation_logDeriv_inv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {g : F} (hg : g ≠ 0) : w (logDeriv2 D g⁻¹) = w (logDeriv2 D g) := by
  have : logDeriv2 D g⁻¹ = - logDeriv2 D g := by
    unfold logDeriv2; rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
  rw [this, Valuation.map_neg]

theorem halfSymbol_neg_neg_sub_le2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (halfSymbol D δ (-a) (-b) - halfSymbol D δ a b) ≤ max (w (logDeriv2 D a)) (w (logDeriv2 D b)) := by
  have hd := delta_one_neg_one_le hδ
  have e1 := halfSymbol_mul_left_le D hδ h2 (g := -1) (g' := a) (h := -b) (by norm_num) ha
    (neg_ne_zero.2 hb)
  have e2 := halfSymbol_mul_left_le D hδ h2 (g := -1) (g' := b) (h := a) (by norm_num) hb ha
  have c1 := halfSymbol_const_le D h2 (c := -1) (h := -b) (by simp) (by simp) hd.2
    (neg_ne_zero.2 hb)
  have c2 := halfSymbol_const_le D h2 (c := -1) (h := a) (by simp) (by simp) hd.2 ha
  rw [logDeriv_neg3] at e1 c1
  rw [neg_one_mul] at e1 e2
  have s1 := halfSymbol_swap D δ (-b) a
  have s2 := halfSymbol_swap D δ a b
  have e : halfSymbol D δ (-a) (-b) - halfSymbol D δ a b =
      (halfSymbol D δ (-a) (-b) - halfSymbol D δ (-1) (-b) - halfSymbol D δ a (-b)) + halfSymbol D δ (-1) (-b) -
        ((halfSymbol D δ (-b) a - halfSymbol D δ (-1) a - halfSymbol D δ b a) + halfSymbol D δ (-1) a) := by
    linear_combination s1 - s2
  rw [e]
  exact valuation_sum_sub_le w (e1.trans (le_max_right _ _)) (c1.trans (le_max_right _ _))
    (e2.trans (le_max_left _ _)) (c2.trans (le_max_left _ _))

theorem halfSymbol_inv_sub_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (halfSymbol D δ b⁻¹ (a * b⁻¹) - halfSymbol D δ a b) ≤ max (w (logDeriv2 D a)) (w (logDeriv2 D b)) := by
  have hd := delta_one_neg_one_le hδ
  have hbIntegrable : b⁻¹ ≠ 0 := inv_ne_zero hb
  have e3 := halfSymbol_mul_left_le D hδ h2 (g := a) (g' := b⁻¹) (h := b⁻¹) ha hbIntegrable hbIntegrable
  have hEstimate12 := halfSymbol_mul_left_le D hδ h2 (g := b) (g' := b⁻¹) (h := a) hb hbIntegrable ha
  have c := halfSymbol_const_le D h2 (c := 1) (h := a) (by simp) (by simp) hd.1 ha
  rw [valuation_logDeriv_inv D w hb] at e3
  rw [mul_inv_cancel₀ hb] at hEstimate12
  have hSumEstimate3 := halfSymbol_swap D δ (a * b⁻¹) b⁻¹
  have hFrame6 := halfSymbol_swap D δ b⁻¹ a
  have hFrame7 := halfSymbol_swap D δ a b
  have z := halfSymbol_self2 D δ b⁻¹
  have e : halfSymbol D δ b⁻¹ (a * b⁻¹) - halfSymbol D δ a b = halfSymbol D δ 1 a + 0 -
      ((halfSymbol D δ (a * b⁻¹) b⁻¹ - halfSymbol D δ a b⁻¹ - halfSymbol D δ b⁻¹ b⁻¹) +
        (halfSymbol D δ 1 a - halfSymbol D δ b a - halfSymbol D δ b⁻¹ a)) := by
    linear_combination hSumEstimate3 - hFrame6 - z - hFrame7
  rw [e]
  exact valuation_sum_sub_le w (c.trans (le_max_left _ _)) (by simp)
    (e3.trans (le_max_right _ _)) (hEstimate12.trans (le_max_left _ _))

theorem tripleForm_valuation_eq_sq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : QuadraticCorrectionBounds w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : max (w (logDeriv2 D g)) (w (logDeriv2 D h)) < w (halfSymbol D δ g h)) :
    w (quadraticSymbol D δ q g h) = w (halfSymbol D δ g h) ^ 2 := by
  have hqAux14 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact hq.bound g
  have hSumLeHalf : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact hq.bound h
  have hY : w (q g / g ^ 2 * logDeriv2 D h ^ 2 + q h / h ^ 2 * logDeriv2 D g ^ 2 + logDeriv2 D g * logDeriv2 D h) <
      w (halfSymbol D δ g h ^ 2) := by
    rw [map_pow]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hlt zero_le two_ne_zero)
    refine le_trans (Valuation.map_add w _ _)
      (max_le (le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)) ?_)
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (logDeriv2 D h) ^ 2 := mul_le_mul_left hqAux14 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (logDeriv2 D g) ^ 2 := mul_le_mul_left hSumLeHalf _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
    · rw [map_mul, sq]; exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)
  have hEq6 : quadraticSymbol D δ q g h = halfSymbol D δ g h ^ 2 +
      (q g / g ^ 2 * logDeriv2 D h ^ 2 + q h / h ^ 2 * logDeriv2 D g ^ 2 + logDeriv2 D g * logDeriv2 D h) := by
    unfold quadraticSymbol; ring
  rw [hEq6, Valuation.map_add_eq_of_lt_left w hY, map_pow]

theorem matchedBasic_comp_perm2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : NondegenerateSolution D u) (σ : Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) where
  eq := by simpa using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem coordSup_comp_perm3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  exact le_antisymm
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i)))
    (Finset.sup_le fun i _ => by
      simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i)))

theorem lt_of_pairing_scaling {A P Q s e p J X Y : Γ} (hA : 0 < A) (hIndexJ : s * e < J)
    (hFourAux : J * A ^ 4 = A * A * (P * Q) * Y ^ 7) (hs : Q ≤ s * A) (hp : p * A ^ 2 = P * A * X ^ 7)
    (hpe : p ≤ e) : X < Y := by
  by_contra h
  have h1 : J * A ^ 4 ≤ s * e * A ^ 4 := calc
    J * A ^ 4 = A * A * (P * Q) * Y ^ 7 := hFourAux
    _ ≤ A * A * (P * Q) * X ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le (not_lt.1 h) 7) _
    _ = Q * (P * A * X ^ 7) * A := by ac_rfl
    _ = Q * (p * A ^ 2) * A := by rw [hp]
    _ ≤ s * A * (p * A ^ 2) * A := mul_le_mul_left (mul_le_mul_left hs _) _
    _ = s * p * A ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ s * e * A ^ 4 := mul_le_mul_left (mul_le_mul_right hpe _) _
  exact absurd (mul_lt_mul_of_pos_right hIndexJ (pow_pos hA 4)) (not_lt.2 h1)

theorem high_coords_eq_sup {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : NondegenerateSolution D u)
    (hV : max (w (u 0)) (w (u 1)) < n746359 w u) : w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hb : w (u 2 + u 3) < n746359 w u := by
    rw [hs, Valuation.map_neg]; exact lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have le : ∀ i, w (u i) ≤ n746359 w u := fun i => Finset.le_sup (f := fun i => w (u i))
    (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  change n746359 w u = w (u i) at hi
  have hDegAux3 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hDegAux3 with rfl | rfl | rfl | rfl
  · exact absurd hV (not_lt.2 (hi ▸ le_max_left _ _))
  · exact absurd hV (not_lt.2 (hi ▸ le_max_right _ _))
  · refine ⟨hi.symm, le_antisymm (le 3) (not_lt.1 fun h3 => ?_)⟩
    rw [Valuation.map_add_eq_of_lt_left w (hi ▸ h3), ← hi] at hb
    exact lt_irrefl _ hb
  · refine ⟨le_antisymm (le 2) (not_lt.1 fun h2 => ?_), hi.symm⟩
    rw [Valuation.map_add_eq_of_lt_right w (hi ▸ h2), ← hi] at hb
    exact lt_irrefl _ hb

theorem false_of_uncontrolled_aux_left (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K]
    [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hL : ActiveKeysBounded D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ LocalConfiguration D w u) (hV : max (w (u 0)) (w (u 1)) < n746359 w u)
    (hbe : w (u 0 + u 1) = pairMaxRatio w u * n746359 w u) (hFourK : pairMaxRatio w u < 1) (hRSpec13 :
        (f670928 D w u * o153732 D w u) ^ 7 < pairingGrowth D w δ u)
    (hIndexJ : pairMaxRatio w u * f670928 D w u < symbolOrMinorSize D w δ u) (hR : pairingGrowth D w δ u =
        symbolOrMinorSize D w δ u ^ 14) :
    False := by
  have hTwoNe2 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero ((algebraMap K F).injective (by rw [map_ofNat, h, map_zero]))
  have hAPos : 0 < n746359 w u := lt_of_le_of_lt zero_le hV
  obtain ⟨hu2, hu3⟩ := high_coords_eq_sup w hu hV
  have hNonzero : ∀ i, u i ≠ 0 := hu.ne
  have hScaleMulMax : pairMaxRatio w u * n746359 w u = max (w (u 0)) (w (u 1)) := by
    unfold pairMaxRatio; rw [hu2, hu3, max_self, min_eq_left hV.le, div_mul_cancel₀ _ hAPos.ne']
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  set a := u 0 / u 3 with haDef
  set b := u 1 / u 3 with hbDef2
  have ha : a ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 3)
  have hb : b ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hPair31 : u 3 / u 1 = b⁻¹ := by rw [hbDef2, inv_div]
  have hEntry01 : u 0 / u 1 = a * b⁻¹ := by
    rw [haDef, hbDef2, inv_div, div_mul_div_comm, mul_comm (u 3) (u 1),
      mul_div_mul_right _ _ (hNonzero 3)]
  set Y := w (halfSymbol D δ b⁻¹ (a * b⁻¹)) with hY
  have hjs : symbolOrMinorSize D w δ u * n746359 w u ^ 4 = n746359 w u * n746359 w u * (w (u 0) * w (u 1)) * Y ^ 7 := by
    have hnx : n746359 w (swapPairs3 u) = n746359 w u := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · fin_cases i <;> simp [swapPairs3] <;>
          exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)
      · calc n746359 w u = w (swapPairs3 u 0) := by simp [swapPairs3, hu2]
          _ ≤ _ := Finset.le_sup (f := fun i      => w (swapPairs3 u i)) (Finset.mem_univ 0)
    unfold symbolOrMinorSize
    rw [if_neg hN, if_neg (ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hV))]
    unfold normalizedRankWeight
    rw [hnx, div_mul_cancel₀ _ (pow_ne_zero 4 hAPos.ne')]
    have c0 : swapPairs3 u 0 = u 2 := rfl
    have c1 : swapPairs3 u 1 = u 3 := rfl
    have c2 : swapPairs3 u 2 = u 0 := rfl
    have finiteness_branch_of_auxiliary_results : swapPairs3 u 3 = u 1 := rfl
    rw [Fin.prod_univ_four, c0, c1, c2, finiteness_branch_of_auxiliary_results, hPair31, hEntry01, map_mul, map_pow, map_mul, map_mul,
      map_mul, hu2, hu3]
    ac_rfl
  have hXStep : w (logDeriv2 D a) < Y := by
    refine lt_of_pairing_scaling hAPos hIndexJ hjs (by rw [hScaleMulMax]; exact le_max_right _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hAPos.ne'), map_mul, map_mul, map_pow, hu3]
  have hBAux2 : w (logDeriv2 D b) < Y := by
    have hJScaled : symbolOrMinorSize D w δ u * n746359 w u ^ 4 = n746359 w u * n746359 w u * (w (u 1) * w (u 0)) * Y ^ 7 := by
      rw [hjs, mul_comm (w (u 0))]
    refine lt_of_pairing_scaling hAPos hIndexJ hJScaled (by rw [hScaleMulMax]; exact le_max_left _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hAPos.ne'), map_mul, map_mul, map_pow, hu3]
  have hM : max (w (logDeriv2 D a)) (w (logDeriv2 D b)) < Y := max_lt hXStep hBAux2
  have hab : w (halfSymbol D δ a b) = Y := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (halfSymbol_inv_sub_le D hδ hTwoNe2 ha hb) hM
  have hnab : w (halfSymbol D δ (-a) (-b)) = Y := by
    rw [← hab]
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [hab]
    exact lt_of_le_of_lt (halfSymbol_neg_neg_sub_le2 D hδ hTwoNe2 ha hb) hM
  have hEvalEq6 : w (quadraticSymbol D δ q (-a) (-b)) = Y ^ 2 := by
    rw [tripleForm_valuation_eq_sq D hq (neg_ne_zero.2 ha) (neg_ne_zero.2 hb), hnab]
    rw [logDeriv_neg3, logDeriv_neg3, hnab]
    exact hM
  let σ : Perm (Fin 4) := swap 0 1 * swap 0 2
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 0 := by decide
  have hSqrtLe4 : σ 2 = 1 := by decide
  have hAuxBound2 : σ 3 = 3 := by decide
  have hNz2 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hv1 : (u ∘ σ) 1 = u 0 := by rw [Function.comp_apply, hs1]
  have hVSpec3 : (u ∘ σ) 2 = u 1 := by rw [Function.comp_apply, hSqrtLe4]
  have hVal : (u ∘ σ) 3 = u 3 := by rw [Function.comp_apply, hAuxBound2]
  have hSqrtPos := matchedBasic_comp_perm2 hu σ
  have hMinEq : n746359 w (u ∘ σ) = n746359 w u := coordSup_comp_perm3 w u σ
  have hnot : ∀ v' : Fin 4 → F, NondegenerateSolution D v' → w (v' 0 + v' 1) = n746359 w v' → ¬ LocalConfiguration D w v' := by
    intro v' hv' he hN'
    have hpos : 0 < n746359 w v' := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hv'.ne 0))
      (Finset.le_sup (f := fun i => w (v' i)) (Finset.mem_univ 0))
    have key := sum_pow_mul_pairing_le D w v' hv'
    rw [he] at key
    exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hN'.1 (pow_pos hpos 7)))
  have hApproxDist : ∀ i, ¬ LocalConfiguration D w (permutePairing i (u ∘ σ)) := by
    intro i
    have hSolution : NondegenerateSolution D (permutePairing i (u ∘ σ)) := matchedBasic_comp_perm2 hSqrtPos _
    have hnt : n746359 w (permutePairing i (u ∘ σ)) = n746359 w u := by unfold permutePairing; rw [coordSup_comp_perm3, hMinEq]
    fin_cases i
    · refine hnot _ hSolution ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 1) = n746359 w u
      rw [hNz2, hv1]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_left _ _) hV)).trans hu2
    · refine hnot _ hSolution ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 2) = n746359 w u
      rw [hNz2, hVSpec3]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_right _ _) hV)).trans hu2
    · intro hN'
      have h3 := hN'.2.2
      change w ((u ∘ σ) 0 + (u ∘ σ) 3) < w ((u ∘ σ) 1) at h3
      rw [hNz2, hVal, hv1, hs, Valuation.map_neg, hbe, hScaleMulMax] at h3
      exact absurd h3 (not_lt.2 (le_max_left _ _))
  have hIs : IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) (auxiliaryExpression D δ q (u ∘ σ) / (u ∘ σ) 0) :=
    Or.inr ⟨hApproxDist, Or.inl ⟨by rw [hMinEq, hNz2, hu2], rfl⟩⟩
  have hLow4 := hL σ _ hIs
  have hHeightBound3 : auxiliaryExpression D δ q (u ∘ σ) = quadraticSymbol D δ q (-a) (-b) := by
    unfold auxiliaryExpression; rw [hv1, hVSpec3, hVal, neg_div, neg_div]
  refine absurd hLow4 (not_lt.2 ?_)
  rw [hR]
  unfold nu2
  rw [hHeightBound3, Fin.prod_univ_four, hNz2, hv1, hVSpec3, hVal]
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, hEvalEq6, map_mul, map_mul, map_mul, hu2, hu3]
  have key : (n746359 w u * w (u 0) * w (u 1) * n746359 w u) ^ 2 * (Y ^ 2 / n746359 w u) ^ 7 / n746359 w u =
      symbolOrMinorSize D w δ u ^ 2 := by
    have hMulLe33 : n746359 w u ^ 8 ≠ 0 := pow_ne_zero 8 hAPos.ne'
    apply mul_right_cancel₀ hMulLe33
    rw [div_pow, ← mul_div_assoc, div_div, show n746359 w u ^ 7 * n746359 w u = n746359 w u ^ 8 by
      rw [← pow_succ], div_mul_cancel₀ _ hMulLe33, show symbolOrMinorSize D w δ u ^ 2 * n746359 w u ^ 8 =
      (symbolOrMinorSize D w δ u * n746359 w u ^ 4) ^ 2 by rw [mul_pow, ← pow_mul], hjs]
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm 2 7]
    ac_rfl
  rw [key, ← pow_mul]

theorem delta_neg_add_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -this
  have h := hδ.add x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
  rw [e, Valuation.map_neg]
  exact h

theorem halfSymbol_neg_neg_sub_le3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (halfSymbol D δ (-x) (-y) - halfSymbol D δ x y) ≤ max (w (logDeriv2 D x)) (w (logDeriv2 D y)) := by
  have key : halfSymbol D δ (-x) (-y) - halfSymbol D δ x y =
      (δ (-y) + δ y) / (2 * y) * logDeriv2 D x - (δ (-x) + δ x) / (2 * x) * logDeriv2 D y := by
    unfold halfSymbol symbol logDeriv2
    simp only [map_neg]
    field_simp
    ring
  have hb : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    have hp : 0 < w (2 * z) := (Valuation.pos_iff w).2 (mul_ne_zero h2 hz)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_mul]
    exact delta_neg_add_le hδ z
  rw [key]
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb y hy)) (le_max_left _ _)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb x hx)) (le_max_right _ _)

theorem logDeriv_mul4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x * y) = logDeriv2 D x + logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem false_of_uncontrolled_aux_right (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K]
    [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q) (hL : ActiveKeysBounded D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ LocalConfiguration D w u) (hV : max (w (u 2)) (w (u 3)) < n746359 w u)
    (hbe : w (u 0 + u 1) = pairMaxRatio w u * n746359 w u) (hFourK : pairMaxRatio w u < 1) (hRSpec13 :
        (f670928 D w u * o153732 D w u) ^ 7 < pairingGrowth D w δ u)
    (hIndexJ : pairMaxRatio w u * f670928 D w u < symbolOrMinorSize D w δ u) (hR : pairingGrowth D w δ u =
        symbolOrMinorSize D w δ u ^ 14) :
    False := by
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hHalf3 : w (u 2) < n746359 w u := lt_of_le_of_lt (le_max_left _ _) hV
  have hThreeBound : w (u 3) < n746359 w u := lt_of_le_of_lt (le_max_right _ _) hV
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hiAux : n746359 w u = w (u i) := hi
  have h0 : w (u 0) = n746359 w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h => ?_)
    have h1 : w (u 1) < n746359 w u := by
      have e : u 1 = -(u 0 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h hHalf3) hThreeBound
    have : w (u i) < n746359 w u := by
      fin_cases i
      · exact h
      · exact h1
      · exact hHalf3
      · exact hThreeBound
    exact (ne_of_lt this) hiAux.symm
  have h1 : w (u 1) = n746359 w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h => ?_)
    have hAtZero : w (u 0) < n746359 w u := by
      have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h hHalf3) hThreeBound
    exact absurd h0 (ne_of_lt hAtZero)
  have hUpper7 : ∀ j, ¬ LocalConfiguration D w (permutePairing j u) := by
    intro j hj
    have h2' := hj.2.1
    fin_cases j
    · exact hN (by simpa [permutePairing] using hj)
    · simp [permutePairing, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ hHalf3)] at h2'
      exact absurd (lt_trans h2' hHalf3) (by rw [h0]; exact lt_irrefl _)
    · simp [permutePairing, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ hThreeBound)] at h2'
      exact absurd (lt_trans h2' hThreeBound) (by rw [h0]; exact lt_irrefl _)
  have hjs : symbolOrMinorSize D w δ u = normalizedRankWeight D w δ u := by
    simp only [symbolOrMinorSize, hN, h0, ↓reduceIte]
  have hA : 0 < n746359 w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (hle 0)
  have hNonneg : n746359 w u ≠ 0 := hA.ne'
  set m := max (w (u 2)) (w (u 3)) with hm
  have two_mul_dist_le_of_geodesics : 0 < w (u 2) := (Valuation.pos_iff w).2 (hu.ne 2)
  have hMul7 : 0 < w (u 3) := (Valuation.pos_iff w).2 (hu.ne 3)
  have hm0 : 0 < m := lt_of_lt_of_le two_mul_dist_le_of_geodesics (le_max_left _ _)
  have hSwapAux : pairMaxRatio w u = m / n746359 w u := by
    unfold pairMaxRatio; rw [h0, h1, max_self, min_eq_right hV.le]
  have hjk : normalizedRankWeight D w δ u =
      w (u 2) * w (u 3) * w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / n746359 w u ^ 2 := by
    unfold normalizedRankWeight
    rw [Fin.prod_univ_four, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, h0, h1]
    field_simp
  have hpp : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hJ' : pairMaxRatio w u * f670928 D w u < normalizedRankWeight D w δ u := hjs ▸ hIndexJ
  have step : ∀ i j x, w (u i) * w (u j) = n746359 w u * x →
      m * x * w (logDeriv2 D (u i / u j)) ^ 7 <
        w (u 2) * w (u 3) * w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    intro i j x hij
    have hlt := lt_of_le_of_lt (mul_le_mul' (le_refl (pairMaxRatio w u)) (hpp i j)) hJ'
    have e1 : pairMaxRatio w u * pp D w u i j = m * x * w (logDeriv2 D (u i / u j)) ^ 7 / n746359 w u ^ 2 := by
      unfold pp
      rw [hSwapAux, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hij]
      field_simp
    rw [e1, hjk] at hlt
    have hp2 : 0 < n746359 w u ^ 2 := pow_pos hA 2
    have := mul_lt_mul_of_pos_right hlt hp2
    rwa [div_mul_cancel₀ _ hp2.ne', div_mul_cancel₀ _ hp2.ne'] at this
  have hOrderEq8 : w (logDeriv2 D (u 1 / u 3)) < w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 1 3 (w (u 3)) (by rw [h1])
    have h' : m * w (u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7 <
        m * w (u 3) * w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (mul_le_mul' (mul_le_mul' (le_max_left _ _) le_rfl) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have hLogDeriv : w (logDeriv2 D (u 2 / u 1)) < w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 2 1 (w (u 2)) (by rw [h1, mul_comm])
    have h' : m * w (u 2) * w (logDeriv2 D (u 2 / u 1)) ^ 7 <
        m * w (u 2) * w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (by
        rw [mul_comm m (w (u 2))]
        exact mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have hSpecialization9 : w (logDeriv2 D (u 2 / u 3)) < w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) := by
    have e : u 2 / u 3 = u 2 / u 1 * (u 1 / u 3) := by
      field_simp [hu.ne 1, hu.ne 3]
    calc w (logDeriv2 D (u 2 / u 3)) = w (logDeriv2 D (u 2 / u 1) + logDeriv2 D (u 1 / u 3)) := by
          rw [e, logDeriv_mul4 D (div_ne_zero (hu.ne 2) (hu.ne 1))
            (div_ne_zero (hu.ne 1) (hu.ne 3))]
      _ < _ := Valuation.map_add_lt w hLogDeriv hOrderEq8
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hon : ∀ x y : F, logDeriv2 D (-x / y) = logDeriv2 D (x / y) := by
    intro x y; unfold logDeriv2; rw [neg_div, map_neg, neg_div_neg_eq]
  have hNegPairVal : w (halfSymbol D δ (-u 1 / u 3) (-u 2 / u 3)) = w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) := by
    have hd := halfSymbol_neg_neg_sub_le3 D hδ hTwoNe2 (div_ne_zero (hu.ne 1) (hu.ne 3))
      (div_ne_zero (hu.ne 2) (hu.ne 3))
    have hd' := lt_of_le_of_lt hd (max_lt hOrderEq8 hSpecialization9)
    rw [neg_div, neg_div]
    calc _ = w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3) +
          (halfSymbol D δ (-(u 1 / u 3)) (-(u 2 / u 3)) - halfSymbol D δ (u 1 / u 3) (u 2 / u 3))) := by ring_nf
      _ = _ := Valuation.map_add_eq_of_lt_left w hd'
  have hqb : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    have hp : 0 < w (x ^ 2) := (Valuation.pos_iff w).2 (pow_ne_zero 2 hx)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_pow]
    exact hq.bound x
  have hEvalEq6 : w (auxiliaryExpression D δ q u) = w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 2 := by
    set hInvJNonneg := w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) with hj0
    have ha' : w (logDeriv2 D (-u 1 / u 3)) < hInvJNonneg := (hon _ _).symm ▸ hOrderEq8
    have hb' : w (logDeriv2 D (-u 2 / u 3)) < hInvJNonneg := (hon _ _).symm ▸ hSpecialization9
    have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 1)) (hu.ne 3)
    have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 2)) (hu.ne 3)
    have hFactorPos5 : 0 < hInvJNonneg := lt_of_le_of_lt zero_le hOrderEq8
    have sq : ∀ a b : Γ, a < hInvJNonneg → b < hInvJNonneg → a * b < hInvJNonneg ^ 2 := fun a b ha hb => by
      rw [pow_two]
      calc a * b ≤ a * hInvJNonneg := mul_le_mul' le_rfl hb.le
        _ < hInvJNonneg * hInvJNonneg := mul_lt_mul_of_pos_right ha hFactorPos5
    unfold auxiliaryExpression quadraticSymbol
    rw [show ∀ a b c d : F, a + b + c + d = a + (b + c + d) from fun a b c d => by ring]
    rw [Valuation.map_add_eq_of_lt_left w, Valuation.map_pow, hNegPairVal]
    rw [Valuation.map_pow, hNegPairVal]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hg))
        (by rw [pow_two]; exact sq _ _ hb' hb')
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hh'))
        (by rw [pow_two]; exact sq _ _ ha' ha')
    · rw [Valuation.map_mul]
      exact sq _ _ ha' hb'
  have hIs : IsAdmissibleAuxiliaryValue D w δ q u (auxiliaryExpression D δ q u / u 0) := Or.inr ⟨hUpper7, Or.inl ⟨h0, rfl⟩⟩
  have hLow4 := hL (Equiv.refl _) _ hIs
  have hUnit : nu2 w u (auxiliaryExpression D δ q u / u 0) = pairingGrowth D w δ u := by
    rw [hR, hjs]
    unfold nu2 normalizedRankWeight
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_div, hEvalEq6, h0, Valuation.map_mul, Valuation.map_pow]
    field_simp
  exact lt_irrefl _ (hUnit ▸ hLow4)


theorem sum_four_eq_zero_of_matched_basic {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : NondegenerateSolution D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using hu.eq

theorem valuation_le_coord_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem coord_max_pos_of_matched_basic {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : NondegenerateSolution D u) : 0 < n746359 w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (valuation_le_coord_max w u 0)

theorem pair_ratio_mul_coord_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < n746359 w u) :
    pairMaxRatio w u * n746359 w u = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold pairMaxRatio; exact div_mul_cancel₀ _ hA.ne'

theorem ratio_le_one {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < n746359 w u) :
    pairMaxRatio w u ≤ 1 := by
  unfold pairMaxRatio
  rw [div_le_one₀ hA]
  exact le_trans (min_le_left _ _) (max_le (valuation_le_coord_max w u 0) (valuation_le_coord_max w u 1))

theorem ratio_pos {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : NondegenerateSolution D u) : 0 < pairMaxRatio w u := by
  have hA := coord_max_pos_of_matched_basic w hu
  unfold pairMaxRatio
  refine div_pos ?_ hA
  refine lt_min (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (le_max_left _ _))
    (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 2)) (le_max_left _ _))

theorem valuation_pair_sum_eq_ratio_mul {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : NondegenerateSolution D u) (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ LocalConfiguration D w u) : w (u 0 + u 1) = pairMaxRatio w u * n746359 w u := by
  rw [pair_ratio_mul_coord_max w u (coord_max_pos_of_matched_basic w hu)]
  have h23 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination sum_four_eq_zero_of_matched_basic hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h23, Valuation.map_neg]
  apply le_antisymm
  · exact le_min (Valuation.map_add w _ _) (hb ▸ Valuation.map_add w _ _)
  · unfold LocalConfiguration at hN
    push Not at hN
    rcases le_or_gt (w (u 1)) (w (u 0 + u 1)) with h1 | h1
    · apply min_le_of_left_le
      refine max_le ?_ h1
      calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
        _ ≤ max (w (u 0 + u 1)) (w (u 1)) := Valuation.map_sub w _ _
        _ = w (u 0 + u 1) := max_eq_left h1
    · have h3 : w (u 3) ≤ w (u 2 + u 3) := hb ▸ hN hnn h1
      apply min_le_of_right_le
      rw [hb]
      refine max_le ?_ h3
      calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
        _ ≤ max (w (u 2 + u 3)) (w (u 3)) := Valuation.map_sub w _ _
        _ = w (u 2 + u 3) := max_eq_left h3

theorem ratio_lt_one_of_uncontrolled {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : NondegenerateSolution D u) (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ LocalConfiguration D w u) : pairMaxRatio w u < 1 := by
  have hA := coord_max_pos_of_matched_basic w hu
  refine lt_of_le_of_ne (ratio_le_one w u hA) fun h1 => ?_
  have hb := valuation_pair_sum_eq_ratio_mul w hu hnn hN
  rw [h1, one_mul] at hb
  have key := sum_pow_mul_pairing_le D w u hu
  rw [hb] at key
  exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hnn (pow_pos hA 7)))

theorem low_pair_of_ratio_lt_one {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < n746359 w u)
    (h : pairMaxRatio w u < 1) : max (w (u 0)) (w (u 1)) < n746359 w u ∨ max (w (u 2)) (w (u 3)) < n746359 w u := by
  unfold pairMaxRatio at h
  rw [div_lt_one₀ hA] at h
  exact min_lt_iff.1 h

theorem lt_sq_mul_of_seventh_lt {E N s : Γ} (hE8 : 0 < E) (h : (E * N) ^ 7 < (s * E) ^ 14) : N < s ^ 2 * E := by
  have h' : (E * N) ^ 7 < (E * (s ^ 2 * E)) ^ 7 := by
    rw [show (E * (s ^ 2 * E)) ^ 7 = (s * E) ^ 14 by
      rw [mul_left_comm, ← pow_two, ← mul_pow, ← pow_mul]]
    exact h
  have h'' := lt_of_pow_lt_pow_left' 7 h'
  exact lt_of_mul_lt_mul_left' h''


theorem ratio_term_le_pairing_product {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : NondegenerateSolution D u) (hN : LocalConfiguration D w u) (h13 : w (u 1) = w (u 3)) :
    ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7 ≤ (f670928 D w u * o153732 D w u) ^ 7 := by
  have hA := coord_max_pos_of_matched_basic w hu
  have hSum23Eq : u 0 + u 1 = -(u 2 + u 3) := by linear_combination sum_four_eq_zero_of_matched_basic hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hSum23Eq, Valuation.map_neg]
  have hPair2 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hb ▸ hN.2.2)
  have hnA : n746359 w u = w (u 1) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (valuation_le_coord_max w u 1)
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact hPair2.le
    · exact le_rfl
    · exact (h23.trans h13.symm).le
    · exact h13.symm.le
    · omega
  have hFourK : pairMaxRatio w u = 1 := by
    have hNonzero : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 1)
    unfold pairMaxRatio
    rw [hnA, hPair2, h23, ← h13, max_self, min_self, div_self hNonzero]
  rw [hFourK, one_pow, div_one]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [pow_two, ← mul_assoc, mul_comm _ (f670928 D w u)]
  refine mul_le_mul' le_rfl ?_
  have key := sum_pow_mul_pairing_le D w u hu
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hA 7), mul_comm (o153732 D w u)]
  exact key

end StrictGapCases

theorem strict_pairing_gap_reduction_holds : StrictPairingGapReduction := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hδ hq hL hnn
  have hSum7 := hS K F D u hu w δ q h2 hδ hq
  have hDataZ : pairingGrowth D w δ u = localValuationBound D w δ u := hSum7.2.2 hnn
  have hAPos := StrictGapCases.coord_max_pos_of_matched_basic w hu
  have hE : 0 < f670928 D w u := lt_of_le_of_lt zero_le hnn
  have hs1 : pairMaxRatio w u ≤ 1 := StrictGapCases.ratio_le_one w u hAPos
  have hs0 : 0 < pairMaxRatio w u := StrictGapCases.ratio_pos w hu
  unfold ArithmeticCore.DiophantineExamples.localValuationBound at hDataZ
  set R := pairingGrowth D w δ u with hRDef
  set E := f670928 D w u with hEEq
  set N := o153732 D w u with hNSpec
  set s := pairMaxRatio w u with hsDef
  set J := symbolOrMinorSize D w δ u with hJDef2
  set b := w (u 0 + u 1) with hbDef
  set A := n746359 w u with hADef
  have hENPowLeR : (E * N) ^ 7 ≤ R := hDataZ ▸ le_max_of_le_left (le_max_left _ _)
  have hRatioTermLeR : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ R := hDataZ ▸ le_max_of_le_left (le_max_right _ _)
  have hMixedLeR : (s * E) ^ 6 * J ^ 8 ≤ R := hDataZ ▸ le_max_of_le_right (le_max_left _ _)
  have hUpper6 : J ^ 14 ≤ R := hDataZ ▸ le_max_of_le_right (le_max_right _ _)
  have hRSpec13 : (E * N) ^ 7 < R := by
    by_contra hc
    have hREq5 : R = (E * N) ^ 7 := le_antisymm (not_lt.1 hc) hENPowLeR
    by_cases hN : LocalConfiguration D w u
    · rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · exact StrictGapCases.false_of_controlled_lt_pairing_case hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hREq5
      · exact StrictGapCases.false_of_controlled_eq_pairing_case hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hREq5
      · exact StrictGapCases.false_of_controlled_gt_pairing_case hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hREq5
    · have hbe := StrictGapCases.valuation_pair_sum_eq_ratio_mul w hu hnn hN
      have hslt := StrictGapCases.ratio_lt_one_of_uncontrolled w hu hnn hN
      rcases StrictGapCases.low_pair_of_ratio_lt_one w u hAPos hslt with hV | hV
      · exact StrictGapCases.false_of_uncontrolled_low_left hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt hREq5
      · exact StrictGapCases.false_of_uncontrolled_low_right hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt hREq5
  have hRBound3 : ∀ X : Γ, ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ X → (s * E) ^ 6 * J ^ 8 ≤ X →
      J ^ 14 ≤ X → R ≤ X := by
    intro X h1 h2' h3
    have : R ≤ max ((E * N) ^ 7) X := by
      rw [hDataZ]
      exact max_le (max_le (le_max_left _ _) (le_max_of_le_right h1))
        (max_le (le_max_of_le_right h2') (le_max_of_le_right h3))
    rcases le_max_iff.1 this with h | h
    · exact absurd (lt_of_lt_of_le hRSpec13 h) (lt_irrefl _)
    · exact h
  by_cases hN : LocalConfiguration D w u
  ·
    have hT1 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 < R := by
      rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · by_contra hc
        exact StrictGapCases.false_of_controlled_lt_ratio_case hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hRSpec13
          (le_antisymm (not_lt.1 hc) hRatioTermLeR)
      · exact lt_of_le_of_lt (StrictGapCases.ratio_term_le_pairing_product w hu hN h) hRSpec13
      · by_contra hc
        exact StrictGapCases.false_of_controlled_gt_ratio_case hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hRSpec13
          (le_antisymm (not_lt.1 hc) hRatioTermLeR)
    have hIndexJ : J < s * E := by
      by_contra hc
      push Not at hc
      refine StrictGapCases.false_of_controlled_aux_case hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hRSpec13 hT1 hc
        (le_antisymm ?_ hUpper6)
      have hMixedLeJPow : (s * E) ^ 6 * J ^ 8 ≤ J ^ 14 := by
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) (J ^ 14) := by
        rw [hDataZ]
        exact max_le (le_max_left _ _) (max_le (le_max_of_le_right hMixedLeJPow) (le_max_right _ _))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt hRSpec13 hT1) h) (lt_irrefl _)
      · exact h
    have hJPowLeMixed : J ^ 14 ≤ (s * E) ^ 6 * J ^ 8 := by
      rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hIndexJ.le 6) le_rfl
    have hREqMixed : R = (s * E) ^ 6 * J ^ 8 := by
      refine le_antisymm ?_ hMixedLeR
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) ((s * E) ^ 6 * J ^ 8) := by
        rw [hDataZ]
        exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_of_le_right hJPowLeMixed))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt hRSpec13 hT1) h) (lt_irrefl _)
      · exact h
    have hUpperBound : (s * E) ^ 6 * J ^ 8 ≤ (s * E) ^ 14 := by
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hIndexJ.le 8)
    refine ⟨StrictGapCases.lt_sq_mul_of_seventh_lt hE (lt_of_lt_of_le hRSpec13 (hREqMixed ▸ hUpperBound)), fun h => absurd hN h,
      fun _ => ⟨hREqMixed, hIndexJ, hRSpec13, hT1⟩⟩
  ·
    have hbe : b = s * A := StrictGapCases.valuation_pair_sum_eq_ratio_mul w hu hnn hN
    have hslt := StrictGapCases.ratio_lt_one_of_uncontrolled w hu hnn hN
    have hRatioTermEq : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = (s * E) ^ 14 := by
      rw [hbe, mul_div_cancel_right₀ _ hAPos.ne']
      have h7 : s ^ 7 * E ^ 2 / s ^ 5 = (s * E) ^ 2 := by
        rw [show s ^ 7 * E ^ 2 = s ^ 5 * (s * E) ^ 2 by rw [mul_pow, ← mul_assoc, ← pow_add]]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ hs0.ne')
      rw [h7, ← pow_mul]
    have hIndexJ : J ≤ s * E := by
      by_contra hc
      push Not at hc
      have hlt : (s * E) ^ 14 < J ^ 14 := pow_lt_pow_left₀ hc zero_le (by norm_num)
      have hR : R = J ^ 14 := by
        refine le_antisymm (hRBound3 _ (hRatioTermEq ▸ hlt.le) ?_ le_rfl) hUpper6
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc.le 6) le_rfl
      rcases StrictGapCases.low_pair_of_ratio_lt_one w u hAPos hslt with hV | hV
      · exact StrictGapCases.false_of_uncontrolled_aux_left hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt hRSpec13 hc hR
      · exact StrictGapCases.false_of_uncontrolled_aux_right hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt hRSpec13 hc hR
    have hREq5 : R = (s * E) ^ 14 := by
      refine le_antisymm (hRBound3 _ hRatioTermEq.le ?_ (pow_le_pow_left₀ zero_le hIndexJ 14)) (hRatioTermEq ▸ hRatioTermLeR)
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hIndexJ 8)
    exact ⟨StrictGapCases.lt_sq_mul_of_seventh_lt hE (hREq5 ▸ hRSpec13), fun _ => ⟨hslt, hREq5⟩, fun h => absurd h hN⟩

end ArithmeticCore.DiophantineExamples
