/- Reading edition
Combines bounds for auxiliary values before and after swapping the first two coordinates
to transfer radius attainment from index zero to index one under a strict comparison.
-/

import P.Arithmetic.C.CrossPairCoordinateBoundStatements

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes
open Classical ArithmeticCore.PadicCubicGrowth Equiv

namespace radius_attainment_zero_to_one

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem matched_basic_comp_perm4 {u : Fin 4 → F} (h : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (σ : Equiv.Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  exists_nondegenerate_index := by
    obtain ⟨i, j, hij⟩ := h.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem nu_perm (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    nu2 w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold nu2
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u]

theorem hNuComm (w : Valuation F Γ) (v : Fin 4 → F) (E E' : F)
    (h : nu2 w v (E - E') < nu2 w v E) : nu2 w v E' = nu2 w v E := by
  have key : ∀ X, nu2 w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold nu2
    simp only [map_pow, map_mul, div_eq_mul_inv, mul_pow]
    ac_rfl
  have hlt : w (E - E') < w E := by
    by_contra hc
    push Not at hc
    rw [key, key] at h
    exact absurd h (not_lt.2 (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hc 7)) 7))
  have hE : w E' = w E := by
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [sub_sub_cancel] at this
  rw [key, key, hE]

theorem nu_eq_radius_of_attaining_index {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q)
        (hN : AdmissibleValueEstimates) (hS : RadiusProperties)
    (k : Fin 4) (hr : IsActiveIndex D w δ q u k) (σ : Equiv.Perm (Fin 4)) (E : F) (hσ : σ 0 = k)
    (hE : IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E) : nu2 w (u ∘ σ) E = pairingGrowth D w δ u := by
  obtain ⟨τ, hCastNonneg2, hτ, hENonneg, hUnit⟩ := hr
  have hWitness := matched_basic_comp_perm4 hu τ
  obtain ⟨-, hN2⟩ := hN K F D (u ∘ τ) hWitness w δ q h2 hA hF
  obtain ⟨hRBound, hSigmaScale, -⟩ := hS K F D u hu w δ q h2 hA hF
  have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have h0 : (τ⁻¹ * σ) 0 = 0 := by
    simp [Equiv.Perm.mul_apply, hσ, ← hτ]
  have hle := (hN2 hCastNonneg2 hENonneg).2 (τ⁻¹ * σ) E h0 (by rwa [hcomp])
  rw [hSigmaScale τ] at hle
  have hPos2 : 0 < pairingGrowth D w δ u := zero_lt_iff.2 hRBound
  have hOff2 : w 2 ^ 49 * pairingGrowth D w δ u < pairingGrowth D w δ u :=
    mul_lt_of_lt_one_left hPos2 (pow_lt_one₀ zero_le h2 (by norm_num))
  have heq := hNuComm w (u ∘ τ) hCastNonneg2 E (lt_of_le_of_lt hle (by rw [hUnit]; exact hOff2))
  calc nu2 w (u ∘ σ) E = nu2 w (u ∘ τ) E := by rw [nu_perm, nu_perm, hσ, hτ]
    _ = pairingGrowth D w δ u := heq.trans hUnit

theorem block_vector_div4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : logDeriv2 D (a / b) = D a / a - D b / b := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem weighted_seventh_pow_le {N X Y m c m' : Γ} (hN : N ≠ 0) (h : N * X ≤ c * Y)
    (hm : m * c ^ 7 ≤ m' * N ^ 7) : m * X ^ 7 ≤ m' * Y ^ 7 := by
  have h7 : (N * X) ^ 7 ≤ (c * Y) ^ 7 := pow_le_pow_left' h 7
  have key : m * X ^ 7 * N ^ 7 ≤ m' * Y ^ 7 * N ^ 7 := by
    calc m * X ^ 7 * N ^ 7 = m * (N * X) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ m * (c * Y) ^ 7 := mul_le_mul_right h7 m
      _ = m * c ^ 7 * Y ^ 7 := by rw [mul_pow, mul_assoc]
      _ ≤ m' * N ^ 7 * Y ^ 7 := mul_le_mul_left hm _
      _ = m' * Y ^ 7 * N ^ 7 := by rw [mul_right_comm]
  have hPowAux : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have := mul_le_mul_left key (N ^ 7)⁻¹
  rwa [mul_inv_cancel_right₀ hPowAux, mul_inv_cancel_right₀ hPowAux] at this

theorem weighted_seventh_pow_le_max {N X hOneLeY6 HomogenizationAndValuations m c1 c2 m1 rho_inv_mul_rho : Γ} (hN : N ≠ 0)
    (h : N * X ≤ max (c1 * hOneLeY6) (c2 * HomogenizationAndValuations)) (hm1 : m * c1 ^ 7 ≤ m1 * N ^ 7)
    (hHalfBound : m * c2 ^ 7 ≤ rho_inv_mul_rho * N ^ 7) : m * X ^ 7 ≤ max (m1 * hOneLeY6 ^ 7) (rho_inv_mul_rho *
        HomogenizationAndValuations ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (weighted_seventh_pow_le hN h hm1)
  · exact le_max_of_le_right (weighted_seventh_pow_le hN h hHalfBound)

theorem mul_seventh_pow_le_of_common_bound {p a c N : Γ} (ha : a ≤ N) (hc : c ≤ N) :
    p * a * c ^ 7 ≤ p * c * N ^ 7 := by
  calc p * a * c ^ 7 = p * c * (a * c ^ 6) := by
        rw [show (7 : ℕ) = 6 + 1 from rfl, pow_succ]; ac_rfl
    _ ≤ p * c * (N * N ^ 6) := mul_le_mul_right (mul_le_mul' ha (pow_le_pow_left' hc 6)) _
    _ = p * c * N ^ 7 := by rw [← pow_succ']

theorem weighted_pair_le_max_of_linear_eq {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {s uniformly_approximable_translates generalPosition_apply ua ub X P Q : F} (e : s * X = -(ua * P + ub * Q)) (hs : N ≤ w s)
    (hi : w uniformly_approximable_translates ≤ N) (hj : w generalPosition_apply ≤ N) (ha : w ua ≤ N) (hb : w ub ≤ N) :
    w uniformly_approximable_translates * w generalPosition_apply * w X ^ 7 ≤ max (w uniformly_approximable_translates *
        w ua * w P ^ 7) (w generalPosition_apply * w ub * w Q ^ 7) := by
  have h1 : N * w X ≤ max (w ua * w P) (w ub * w Q) := by
    calc N * w X ≤ w s * w X := mul_le_mul_left hs _
      _ = w (ua * P + ub * Q) := by rw [← map_mul, e, Valuation.map_neg]
      _ ≤ max (w (ua * P)) (w (ub * Q)) := Valuation.map_add _ _ _
      _ = max (w ua * w P) (w ub * w Q) := by rw [map_mul, map_mul]
  exact weighted_seventh_pow_le_max hN h1 (mul_seventh_pow_le_of_common_bound hj ha)
    (by rw [mul_comm (w uniformly_approximable_translates) (w generalPosition_apply)]; exact mul_seventh_pow_le_of_common_bound hi hb)

theorem first_pair_sum_lt_max_of_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ)
    (hn : ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u)
        (h0 : w (u 0) = n746359 w u) :
    w (u 0 + u 1) < n746359 w u := by
  by_contra hc
  rw [not_lt] at hc
  have hW : ∀ k, w (u k) ≤ n746359 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have hN : n746359 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → F, ∀ i, x i = D (u i) / u i := ⟨_, fun _ => rfl⟩
  have hom : ∀ i j, logDeriv2 D (u i / u j) = x i - x j := fun i j => by
    rw [hx, hx]
    exact block_vector_div4 D (hu.ne i) (hu.ne j)
  have huSpec : ∀ i, u i * x i = D (u i) := fun i => by
    rw [hx]
    exact mul_div_cancel₀ _ (hu.ne i)
  have hSumZero8 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hsum : u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 = 0 := by
    rw [huSpec 0, huSpec 1, huSpec 2, huSpec 3]
    simpa using congrArg D hSumZero8
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → Fin 4 → Γ,
      ∀ i j, T i j = w (u i) * w (u j) * w (x i - x j) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have hTs : ∀ i j, T j i = T i j := fun i j => by
    rw [hT, hT, mul_comm (w (u j)), Valuation.map_sub_swap]
  have hpp : ∀ i j, ArithmeticCore.DiophantineExamples.pp D w u i j = T i j / n746359 w u ^ 2 := fun i j => by
    rw [ArithmeticCore.DiophantineExamples.pp, hom, map_mul, map_mul, map_pow, hT]
  have hBlockUpperRight : (u 0 + u 1) * (x 1 - x 2) = -(u 0 * (x 0 - x 1) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * hSumZero8
  have hThirteenTenths : (u 0 + u 1) * (x 1 - x 3) = -(u 0 * (x 0 - x 1) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * hSumZero8
  have hIndexAux3 : (u 0 + u 1) * (x 0 - x 2) = -(u 1 * (x 1 - x 0) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * hSumZero8
  have hCrossEq2 : (u 0 + u 1) * (x 0 - x 3) = -(u 1 * (x 1 - x 0) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * hSumZero8
  have h12 : T 1 2 ≤ max (T 0 1) (T 2 3) := by
    have := weighted_pair_le_max_of_linear_eq w hN hBlockUpperRight hc (hW 1) (hW 2) (hW 0) (hW 3)
    rw [mul_comm (w (u 1)) (w (u 0)), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have h13 : T 1 3 ≤ max (T 0 1) (T 2 3) := by
    have := weighted_pair_le_max_of_linear_eq w hN hThirteenTenths hc (hW 1) (hW 3) (hW 0) (hW 2)
    rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have hNondeg9 : T 0 2 ≤ max (T 0 1) (T 2 3) := by
    have := weighted_pair_le_max_of_linear_eq w hN hIndexAux3 hc (hW 0) (hW 2) (hW 1) (hW 3)
    rw [Valuation.map_sub_swap w (x 1) (x 0), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have hLt03 : T 0 3 ≤ max (T 0 1) (T 2 3) := by
    have := weighted_pair_le_max_of_linear_eq w hN hCrossEq2 hc (hW 0) (hW 3) (hW 1) (hW 2)
    rw [Valuation.map_sub_swap w (x 1) (x 0), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have hd : ∀ i, T i i ≤ max (T 0 1) (T 2 3) := fun i => by simp [hT]
  have key : ∀ i j, T i j ≤ max (T 0 1) (T 2 3) := by
    intro i j
    have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact hd _
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact h12 | exact h13 | exact hNondeg9 | exact hLt03
      | (rw [hTs 0 1]; exact le_max_left _ _)
      | (rw [hTs 2 3]; exact le_max_right _ _)
      | (rw [hTs 1 2]; exact h12) | (rw [hTs 1 3]; exact h13)
      | (rw [hTs 0 2]; exact hNondeg9) | (rw [hTs 0 3]; exact hLt03)
  have hDivEq2 : ∀ a b : Γ, a ≤ b → a / n746359 w u ^ 2 ≤ b / n746359 w u ^ 2 := fun a b h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left h _
  have hle : ArithmeticCore.DiophantineExamples.f670928 D w u ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
    refine Finset.sup_le fun c _ => ?_
    simp only [ArithmeticCore.DiophantineExamples.o153732, hpp]
    rcases le_max_iff.1 (key c.1 c.2) with h | h
    · exact le_max_of_le_left (hDivEq2 _ _ h)
    · exact le_max_of_le_right (hDivEq2 _ _ h)
  exact absurd hn (not_lt.2 hle)

theorem coordinate_max_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem block_vector_inv2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) (hx : x ≠ 0) : logDeriv2 D x⁻¹ = -logDeriv2 D x := by
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pp_symm_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    ArithmeticCore.DiophantineExamples.pp D w u j i = ArithmeticCore.DiophantineExamples.pp D w u i j := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [show u j / u i = (u i / u j)⁻¹ from (inv_div _ _).symm,
    block_vector_inv2 D _ (div_ne_zero hi hj), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem pp_perm2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    ArithmeticCore.DiophantineExamples.pp D w (u ∘ σ) i j = ArithmeticCore.DiophantineExamples.pp D w u (σ i) (σ j) := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [coordinate_max_perm]
  rfl

theorem pair_max_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.f670928 D w u := by
  unfold ArithmeticCore.DiophantineExamples.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_perm2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pp_perm2] using this

theorem not_controlled_of_second_lt_first {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (h : w (v 1) < w (v 0)) : ¬ LocalConfiguration D w v := by
  intro hN
  have := hN.2.1
  rw [Valuation.map_add_eq_of_lt_left w h] at this
  exact absurd h (not_lt.2 this.le)

theorem not_controlled_fine_coordinates {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hN : ¬ LocalConfiguration D w v) (h2 : w (v 2) < w (v 0))
    (h3 : w (v 3) < w (v 0)) : ∀ i, ¬ LocalConfiguration D w (permutePairing i v) := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · have e : permutePairing 0 v = v := by
      funext k
      simp [permutePairing]
    rwa [e]
  · exact not_controlled_of_second_lt_first D w _ (by simpa [permutePairing, Equiv.swap_apply_of_ne_of_ne] using h2)
  · exact not_controlled_of_second_lt_first D w _ (by simpa [permutePairing, Equiv.swap_apply_of_ne_of_ne] using h3)

theorem first_pair_admissible_cases {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ)
    (hn : ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u)
        (h0 : w (u 0) = n746359 w u)
    (hPair2 : w (u 0 + u 1) < n746359 w u) (δ q : F → F) :
    w (u 1) = n746359 w u ∧
    ((LocalConfiguration D w u ∧ w (u 2) = w (u 3) ∧ IsAdmissibleAuxiliaryValue D w δ q u (hAConditions D δ q u / u 0) ∧
        IsAdmissibleAuxiliaryValue D w δ q (u ∘ swap 0 1) (hAConditions D δ q (u ∘ swap 0 1) / u 1)) ∨
      (¬ LocalConfiguration D w u ∧ w (u 2) < n746359 w u ∧ w (u 3) < n746359 w u ∧ w (u 0 + u 1) = pairMaxRatio w u * n746359 w u ∧
        IsAdmissibleAuxiliaryValue D w δ q u (auxiliaryExpression D δ q u / u 0) ∧
        IsAdmissibleAuxiliaryValue D w δ q (u ∘ swap 0 1) (auxiliaryExpression D δ q (u ∘ swap 0 1) / u 1))) := by
  have hNonzero := hu.ne
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hNonneg : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (hNonzero 0)
  have h1 : w (u 1) = n746359 w u := by
    refine le_antisymm (hle 1) ?_
    by_contra hc
    push Not at hc
    have e := Valuation.map_add_eq_of_lt_left w (show w (u 1) < w (u 0) by rwa [h0])
    rw [e, h0] at hPair2
    exact lt_irrefl _ hPair2
  have hsum : u 2 = -(u 0 + u 1) - u 3 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have hsum' : u 0 + u 1 = -(u 2 + u 3) := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have hNz2 : (u ∘ swap 0 1) 0 = u 1 := by simp
  have hv1 : (u ∘ swap 0 1) 1 = u 0 := by simp
  have hVSpec3 : (u ∘ swap 0 1) 2 = u 2 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hVal : (u ∘ swap 0 1) 3 = u 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hnA : n746359 w (u ∘ swap 0 1) = n746359 w u := coordinate_max_perm w u _
  have hep : ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ swap 0 1) =
      ArithmeticCore.DiophantineExamples.f670928 D w u := pair_max_perm D w u _
  have hnn : ArithmeticCore.DiophantineExamples.o153732 D w (u ∘ swap 0 1) = ArithmeticCore.DiophantineExamples.o153732 D w u := by
    unfold ArithmeticCore.DiophantineExamples.o153732
    have e2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
    have e3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
    rw [pp_perm2, pp_perm2, swap_apply_left, swap_apply_right, e2, e3,
      pp_symm_of_ne_zero D w u 0 1 (hNonzero 0) (hNonzero 1)]
  refine ⟨h1, ?_⟩
  rcases lt_or_ge (w (u 0 + u 1)) (w (u 3)) with h3 | h3
  · left
    have hN : LocalConfiguration D w u := ⟨hn, by rwa [h1], h3⟩
    have hAbsNLe : LocalConfiguration D w (u ∘ swap 0 1) := by
      refine ⟨by rw [hnn, hep]; exact hn, ?_, ?_⟩
      · rw [hNz2, hv1, add_comm, h0]; exact hPair2
      · rw [hNz2, hv1, hVal, add_comm]; exact h3
    refine ⟨hN, ?_, Or.inl ⟨hN, rfl⟩, Or.inl ⟨hAbsNLe, by rw [hNz2]⟩⟩
    rw [hsum, sub_eq_add_neg, Valuation.map_add_eq_of_lt_right w
      (by rwa [Valuation.map_neg, Valuation.map_neg]), Valuation.map_neg]
  · right
    have hN : ¬ LocalConfiguration D w u := fun h => absurd h.2.2 (not_lt.2 h3)
    have hTLe : w (u 3) < n746359 w u := lt_of_le_of_lt h3 hPair2
    have hTwoLe2 : w (u 2) ≤ w (u 0 + u 1) := by
      rw [hsum]
      refine (Valuation.map_sub w _ _).trans ?_
      rw [Valuation.map_neg]
      exact max_le le_rfl h3
    have h2' : w (u 2) < n746359 w u := lt_of_le_of_lt hTwoLe2 hPair2
    have hM : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
      refine le_antisymm ?_ (max_le hTwoLe2 h3)
      rw [hsum', Valuation.map_neg]
      exact Valuation.map_add w _ _
    have hFourK : pairMaxRatio w u * n746359 w u = max (w (u 2)) (w (u 3)) := by
      unfold pairMaxRatio
      rw [h0, h1, max_self, min_eq_right (max_le h2'.le hTLe.le), div_mul_cancel₀ _ hNonneg]
    have hAbsNLe : ¬ LocalConfiguration D w (u ∘ swap 0 1) := fun h => by
      have := h.2.2
      rw [hNz2, hv1, hVal, add_comm] at this
      exact absurd this (not_lt.2 h3)
    refine ⟨hN, h2', hTLe, by rw [hFourK, hM], Or.inr ⟨?_, Or.inl ⟨h0, rfl⟩⟩,
      Or.inr ⟨?_, Or.inl ⟨by rw [hNz2, hnA, h1], by rw [hNz2]⟩⟩⟩
    · exact not_controlled_fine_coordinates D w u hN (by rwa [h0]) (by rwa [h0])
    · exact not_controlled_fine_coordinates D w _ hAbsNLe (by rwa [hNz2, hVSpec3, h1]) (by rwa [hNz2, hVal, h1])

theorem valuation_div_two_le {F : Type} [Field F] (w : Valuation F Γ) (x : F) (y : Γ)
    (h : w x ≤ w 2 * y) : w (x / 2) ≤ y := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, map_zero]
    exact zero_le
  · have hw : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
    rw [map_div₀, div_le_iff₀ hw, mul_comm]
    exact h

theorem path_approx_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h := hA.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem valuation_path_approx_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hA.mul 1 1
  simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, Nat.cast_ofNat] at h
  exact h

theorem valuation_path_approx_neg_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, path_approx_zero hA, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (valuation_path_approx_one_le hA)

theorem symbol_eq_block_vector_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : symbol D δ g h = δ g / g * logDeriv2 D h - δ h / h * logDeriv2 D g := by
  simp only [symbol, logDeriv2]
  ring

theorem half_symbol_identities_and_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) :
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) ≤ w (logDeriv2 D h)) ∧
    (∀ g h : F, halfSymbol D δ g h = -halfSymbol D δ h g) ∧
    (∀ g : F, w (halfSymbol D δ g 1) ≤ w (logDeriv2 D g) ∧ w (halfSymbol D δ g (-1)) ≤ w (logDeriv2 D g)) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → 1 + h ≠ 0 →
      w ((1 + h) * halfSymbol D δ g (1 + h) - h * halfSymbol D δ g h) ≤ max 1 (w h) * w (logDeriv2 D g)) ∧
    (∀ g : F, g ≠ 0 → g ≠ 1 → w (g - 1) * w (halfSymbol D δ g (g - 1)) ≤ max (w g) 1 * w (logDeriv2 D g)) := by
  have hWeightAux4 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g g' h hg hg' hh
    have e : halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h =
        ((δ (g * g') - g * δ g' - g' * δ g) / (g * g') * logDeriv2 D h) / 2 := by
      simp only [halfSymbol, symbol_eq_block_vector_expression, logDeriv2, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    apply valuation_div_two_le
    have hm := hA.mul g g'
    rw [hWeightAux4] at hm
    have hpos : (0 : Γ) < w (g * g') :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    rw [map_mul]
    refine mul_le_mul_left ?_ _
    rw [map_div₀, div_le_iff₀ hpos, map_mul]
    exact hm
  · intro g h
    simp only [halfSymbol, symbol]
    ring
  · intro g
    constructor
    · have e : halfSymbol D δ g 1 = (-(δ 1) * logDeriv2 D g) / 2 := by
        simp only [halfSymbol, symbol, logDeriv2, Derivation.map_one_eq_zero, mul_zero, zero_sub, mul_one]
        ring
      rw [e]
      apply valuation_div_two_le
      rw [map_mul, Valuation.map_neg]
      exact mul_le_mul_left (valuation_path_approx_one_le hA) _
    · have e : halfSymbol D δ g (-1) = (δ (-1) * logDeriv2 D g) / 2 := by
        simp only [halfSymbol, symbol, logDeriv2, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
          zero_sub, mul_neg, mul_one]
        ring
      rw [e]
      apply valuation_div_two_le
      rw [map_mul]
      exact mul_le_mul_left (valuation_path_approx_neg_one_le hA) _
  · intro g h hg hh h1
    have e : (1 + h) * halfSymbol D δ g (1 + h) - h * halfSymbol D δ g h = (-(δ (1 + h) - δ h) * logDeriv2 D g) / 2 := by
      simp only [halfSymbol, symbol, logDeriv2, map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    apply valuation_div_two_le
    have ha := hA.add 1 h
    rw [hWeightAux4, map_one] at ha
    have hb : w (δ (1 + h) - δ h) ≤ w 2 * max 1 (w h) := by
      have e2 : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w ha
        ((valuation_path_approx_one_le hA).trans (le_mul_of_one_le_right zero_le (le_max_left _ _)))
    rw [map_mul, Valuation.map_neg, ← mul_assoc]
    exact mul_le_mul_left hb _
  · intro g hg hg1
    have hgAux16 : g - 1 ≠ 0 := sub_ne_zero.2 hg1
    have e : (g - 1) * halfSymbol D δ g (g - 1) = ((δ g - δ (g - 1)) * logDeriv2 D g) / 2 := by
      simp only [halfSymbol, symbol, logDeriv2, map_sub, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [← map_mul, e]
    apply valuation_div_two_le
    have ha := hA.add (g - 1) 1
    rw [hWeightAux4, map_one, sub_add_cancel] at ha
    have hm : max (w (g - 1)) 1 ≤ max (w g) 1 := by
      refine max_le ?_ (le_max_right _ _)
      have := Valuation.map_sub w g 1
      rwa [map_one] at this
    have hb : w (δ g - δ (g - 1)) ≤ w 2 * max (w g) 1 := by
      have e2 : δ g - δ (g - 1) = (δ g - δ (g - 1) - δ 1) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w (ha.trans (mul_le_mul_right hm _))
        ((valuation_path_approx_one_le hA).trans (le_mul_of_one_le_right zero_le (le_max_right _ _)))
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left hb _

theorem nu_block_vector_sq_le_fourteenth_pow {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (h0 : w (u 0) = n746359 w u) :
    nu2 w u (logDeriv2 D (u 2 / u 3) ^ 2 / u 0) ≤ ArithmeticCore.DiophantineExamples.o153732 D w u ^ 14 := by
  unfold nu2
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  apply pow_le_pow_left' _ 7
  by_cases hu0 : u 0 = 0
  · simp [hu0]
  have hX : (∏ i, u i) ^ 2 * (logDeriv2 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
      (u 1 / u 0) ^ 2 * ((u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7) ^ 2 / u 0 ^ 4) := by
    rw [Fin.prod_univ_four]
    field_simp
  have hb : w (u 1) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  have hA : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 hu0
  have h23 : ArithmeticCore.DiophantineExamples.pp D w u 2 3 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := le_max_right _ _
  rw [hX]
  simp only [map_mul, map_div₀, map_pow, h0]
  calc (w (u 1) / n746359 w u) ^ 2 * ((w (u 2) * w (u 3) * w (logDeriv2 D (u 2 / u 3)) ^ 7) ^ 2 / n746359 w u ^ 4)
      ≤ 1 * ((w (u 2) * w (u 3) * w (logDeriv2 D (u 2 / u 3)) ^ 7) ^ 2 / n746359 w u ^ 4) := by
        gcongr ?_ * _
        exact pow_le_one' ((div_le_one₀ (zero_lt_iff.2 hA)).2 hb) 2
    _ = ArithmeticCore.DiophantineExamples.pp D w u 2 3 ^ 2 := by
        unfold ArithmeticCore.DiophantineExamples.pp
        rw [one_mul, div_pow, ← pow_mul, map_mul, map_mul, map_pow]
    _ ≤ ArithmeticCore.DiophantineExamples.o153732 D w u ^ 2 := pow_le_pow_left' h23 2

theorem nu_block_vector_sq_lt_radius {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (hn : ArithmeticCore.DiophantineExamples.o153732 D w u < ArithmeticCore.DiophantineExamples.f670928 D w u)
        (h0 : w (u 0) = n746359 w u)
    (hDataZ : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u =
        ArithmeticCore.DiophantineExamples.localValuationBound D w δ u) (hR :
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≠ 0) :
    nu2 w u (logDeriv2 D (u 2 / u 3) ^ 2 / u 0) < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
  have hle := nu_block_vector_sq_le_fourteenth_pow D u w h0
  rw [hDataZ] at hR ⊢
  by_cases hnNonneg : ArithmeticCore.DiophantineExamples.o153732 D w u = 0
  · rw [hnNonneg, zero_pow (by norm_num)] at hle
    exact lt_of_le_of_lt hle (zero_lt_iff.2 hR)
  · refine lt_of_le_of_lt hle (lt_of_lt_of_le ?_ (le_max_of_le_left (le_max_left _ _)))
    rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul, sq]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hn (zero_lt_iff.2 hnNonneg)) zero_le
      (by norm_num)

theorem controlled_swap_error_decomposition {F : Type} [Field F]
    (b h fB fU hFixPair f1 shiftedForm baseForm2 j errorTerm16 hOpen hbMem vals hBlock23Val : F) (hb1 : 1 + b ≠ 0) (hLower : 1 + h ≠ 0)
    (ho : hBlock23Val ^ 2 = b ^ 2 * hbMem ^ 2 / (1 + b) ^ 2) :
    (b ^ 2 * fB + b * (errorTerm16 + hOpen) * (hbMem - (errorTerm16 + hOpen))) / (1 + b) ^ 2
        - (b ^ 2 * fU + b * errorTerm16 * (hbMem - errorTerm16)) / (1 + b) ^ 2 - hBlock23Val ^ 2
        - (b * hOpen * (hbMem - 2 * errorTerm16 - hOpen)
          + b ^ 2 * (h ^ 2 * (baseForm2 - j ^ 2) + h * hbMem * (vals - hbMem)) / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * j ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((fB - fU - hFixPair) + (hFixPair - f1 - shiftedForm) + (f1 - hbMem ^ 2)
        + ((1 + h) ^ 2 * shiftedForm - h ^ 2 * baseForm2 - h * hbMem * (vals - hbMem)) / (1 + h) ^ 2) := by
  rw [ho]
  field_simp
  ring

theorem triple_form_symm2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol halfSymbol symbol
  ring

theorem block_vector_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : logDeriv2 D (g * g') = logDeriv2 D g + logDeriv2 D g' := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem block_vector_neg3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem block_vector_sq_of_one_add_eq_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (hb : b ≠ 0) (hbx : 1 + b = -x) :
    logDeriv2 D x ^ 2 = b ^ 2 * logDeriv2 D b ^ 2 / (1 + b) ^ 2 := by
  have hb' : b = -x - 1 := by linear_combination hbx
  have hD : D b = -D x := by rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  unfold logDeriv2
  rw [hbx, hD]
  field_simp


theorem controlled_swap_error_le {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q) (hL : QuadraticSymbolBounds)
    (hN : LocalConfiguration D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (hAConditions D δ q (u ∘ swap 0 1) - hAConditions D δ q u - logDeriv2 D (u 2 / u 3) ^ 2
        - (b * logDeriv2 D (u 0 / u 1) * (logDeriv2 D b - 2 * logDeriv2 D U - logDeriv2 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (quadraticSymbol D δ q b h - halfSymbol D δ b h ^ 2) + h * logDeriv2 D b * (logDeriv2 D h - logDeriv2 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * halfSymbol D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
      w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (halfSymbol D δ b (1 + h))) (w (logDeriv2 D b)))) ^ 2 := by
  obtain ⟨-, hN1, hNCubeLe⟩ := hN
  have hNonzero := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hPair2 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := hNonzero 0
  have hu1 := hNonzero 1
  have hu2 := hNonzero 2
  have hu3 := hNonzero 3
  have hp : ∀ i, 0 < w (u i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNonzero i))
  set A := u 0 / u 1 with hADef
  have hNonneg : A ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 1)
  have hU3 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 (hNonzero 1)) (hNonzero 3)
  have hNonneg6 : b ≠ 0 := by rw [hb]; exact div_ne_zero hPair2 (hNonzero 3)
  have hhNonneg2 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hPair2) (hNonzero 1)
  have hA1 : 1 + h = -A := by rw [hH, hADef]; field_simp; ring
  have hwAux5 : w A = 1 := by
    rw [hADef, map_div₀, h0, h1]; exact div_self (by rw [← h1]; exact (hp 1).ne')
  have hValOneAddH : w (1 + h) = 1 := by rw [hA1, Valuation.map_neg, hwAux5]
  have hHtBound : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hp 1)]; exact hN1
  have hwb : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hp 3)]; exact hNCubeLe
  have hValOneAddB : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have hb1 : 1 + b ≠ 0 := fun e => by rw [e, map_zero] at hValOneAddB; exact zero_ne_one hValOneAddB
  have hLower : 1 + h ≠ 0 := fun e => by rw [e, map_zero] at hValOneAddH; exact zero_ne_one hValOneAddH
  have hbx : 1 + b = -(u 2 / u 3) := by
    have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hsum
    rw [hb, e]; field_simp; ring
  have hNondegAux : -u 0 / u 3 = U * A := by
    rw [hU, hADef]; field_simp
  have hAn : (-1) * (1 + h) = A := by rw [hA1]; ring
  have hOrdEq23 := block_vector_sq_of_one_add_eq_neg D (u 2 / u 3) b (div_ne_zero (hNonzero 2) (hNonzero 3)) hNonneg6 hbx
  have hom := block_vector_mul D U A hU3 hNonneg
  have hENonneg : hAConditions D δ q u =
      (b ^ 2 * quadraticSymbol D δ q U b + b * logDeriv2 D U * (logDeriv2 D b - logDeriv2 D U)) / (1 + b) ^ 2 := by
    rw [hb, hU]; rfl
  have hEBound : hAConditions D δ q (u ∘ swap 0 1) =
      (b ^ 2 * quadraticSymbol D δ q (U * A) b + b * logDeriv2 D (U * A) * (logDeriv2 D b - logDeriv2 D (U * A)))
        / (1 + b) ^ 2 := by
    rw [← hNondegAux, hb, add_comm (u 0)]; rfl
  obtain hLocal34 := hL K F D u hu w δ q h2 hA hF
  have L1 := (hLocal34 U b A hU3 hNonneg6 hNonneg).1
  have L2 := (hLocal34 (-1) b (1 + h) (by norm_num) hNonneg6 hLower).1
  rw [hAn] at L2
  have hCoordBounds := (hLocal34 U b U hU3 hNonneg6 hU3).2.1
  have LocalUniformization := (hLocal34 b h b hNonneg6 hhNonneg2 hNonneg6).2.2.2 hHtBound.le hValOneAddH
  have key : hAConditions D δ q (u ∘ swap 0 1) - hAConditions D δ q u - logDeriv2 D (u 2 / u 3) ^ 2
        - (b * logDeriv2 D (u 0 / u 1) * (logDeriv2 D b - 2 * logDeriv2 D U - logDeriv2 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (quadraticSymbol D δ q b h - halfSymbol D δ b h ^ 2) + h * logDeriv2 D b * (logDeriv2 D h - logDeriv2 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * halfSymbol D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((quadraticSymbol D δ q (U * A) b - quadraticSymbol D δ q U b - quadraticSymbol D δ q A b)
        + (quadraticSymbol D δ q A b - quadraticSymbol D δ q (-1) b - quadraticSymbol D δ q (1 + h) b)
        + (quadraticSymbol D δ q (-1) b - logDeriv2 D b ^ 2)
        + ((1 + h) ^ 2 * quadraticSymbol D δ q b (1 + h) - h ^ 2 * quadraticSymbol D δ q b h
          - h * logDeriv2 D b * (logDeriv2 D h - logDeriv2 D b)) / (1 + h) ^ 2) := by
    rw [hEBound, hENonneg, hom, triple_form_symm2 D δ q (1 + h) b]
    exact controlled_swap_error_decomposition _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb1 hLower hOrdEq23
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (halfSymbol D δ b (1 + h))) (w (logDeriv2 D b)))) with hM
  have sU : size D w δ U b ≤ M := le_max_of_le_left (le_max_left _ _)
  have hcLe3 : size D w δ A b ≤ M := le_max_of_le_left (le_max_right _ _)
  have s1 : size D w δ (-1) b ≤ M := le_max_of_le_right (le_max_left _ _)
  have sj : w (halfSymbol D δ b (1 + h)) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have outSlot : w (logDeriv2 D b) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hSizeOneAddHLe : size D w δ (1 + h) b ≤ M := by
    have hj : halfSymbol D δ (1 + h) b = -halfSymbol D δ b (1 + h) := by unfold halfSymbol symbol; ring
    have ho : logDeriv2 D (1 + h) = logDeriv2 D A := by rw [hA1, block_vector_neg3]
    unfold size
    rw [hj, Valuation.map_neg, ho]
    refine max_le sj (max_le ?_ outSlot)
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcLe3
  have hKPow : w (quadraticSymbol D δ q (U * A) b - quadraticSymbol D δ q U b - quadraticSymbol D δ q A b) ≤ w 2 * M ^ 2 :=
    L1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le sU hcLe3) 2))
  have E2 : w (quadraticSymbol D δ q A b - quadraticSymbol D δ q (-1) b - quadraticSymbol D δ q (1 + h) b) ≤ w 2 * M ^ 2 :=
    L2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le s1 hSizeOneAddHLe) 2))
  have GeometricPointStabilizers : w (quadraticSymbol D δ q (-1) b - logDeriv2 D b ^ 2) ≤ w 2 * M ^ 2 :=
    hCoordBounds.trans (mul_le_mul' le_rfl (pow_le_pow_left' outSlot 2))
  have hEAux7 : w (((1 + h) ^ 2 * quadraticSymbol D δ q b (1 + h) - h ^ 2 * quadraticSymbol D δ q b h
      - h * logDeriv2 D b * (logDeriv2 D h - logDeriv2 D b)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [map_div₀, map_pow, hValOneAddH, one_pow, div_one]
    refine LocalUniformization.trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl (max_le sj outSlot)) outSlot
  rw [key, map_mul, map_div₀, map_pow, map_pow, hValOneAddB, one_pow, div_one]
  have hS := Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w hKPow E2) GeometricPointStabilizers) hEAux7
  calc w b ^ 2 * _ ≤ w b ^ 2 * (w 2 * M ^ 2) := mul_le_mul' le_rfl hS
    _ = w 2 * w b ^ 2 * M ^ 2 := by rw [mul_left_comm, mul_assoc]

theorem nu_div_first_factor (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    nu2 w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold nu2
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem half_symbol_le_of_mul_eq_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (g b h : F) (hg : g ≠ 0) (hb : b ≠ 0)
    (hh : h ≠ 0) (e : g * h = -1 * b) :
    w (halfSymbol D δ b h) ≤ max (w (halfSymbol D δ g b)) (w (logDeriv2 D b)) := by
  obtain ⟨C1, hTwoLeC, FieldEmbeddingTransfer, -, -⟩ := half_symbol_identities_and_bounds D w δ hA
  have e1 := C1 g h b hg hh hb
  have e2 := C1 (-1) b b (neg_ne_zero.2 one_ne_zero) hb hb
  have e3 := (FieldEmbeddingTransfer b).2
  have hbSq : halfSymbol D δ b b = 0 := by
    unfold halfSymbol symbol
    simp
  rw [e] at e1
  have key : halfSymbol D δ b h = -(-halfSymbol D δ g b + (halfSymbol D δ (-1 * b) b - halfSymbol D δ (-1) b - halfSymbol D δ b b)
      + halfSymbol D δ (-1) b + halfSymbol D δ b b - (halfSymbol D δ (-1 * b) b - halfSymbol D δ g b - halfSymbol D δ h b)) := by
    rw [hTwoLeC b h]
    ring
  have hm : w (logDeriv2 D b) ≤ max (w (halfSymbol D δ g b)) (w (logDeriv2 D b)) := le_max_right _ _
  rw [key, Valuation.map_neg]
  refine w.map_sub_le (w.map_add_le (w.map_add_le
    (w.map_add_le ?_ (e2.trans hm)) ?_) ?_) (e1.trans hm)
  · rw [Valuation.map_neg]
    exact le_max_left _ _
  · rw [hTwoLeC (-1) b, Valuation.map_neg]
    exact e3.trans hm
  · rw [hbSq, Valuation.map_zero]
    exact zero_le

theorem controlled_nu_symbol_sq_lt_radius {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) (hN : LocalConfiguration D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (hDataZ : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u =
        ArithmeticCore.DiophantineExamples.localValuationBound D w δ u) (hR :
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    nu2 w u (b ^ 2 * h ^ 2 * halfSymbol D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) / u 0) <
      ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
  obtain ⟨hn, hLamBound2, hLogBound9⟩ := hN
  have hApprox4 : LocalConfiguration D w u := ⟨hn, hLamBound2, hLogBound9⟩
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hPair2 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 = -(u 2 + u 3) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hw0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have hPowBound : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have hNonneg6 : b ≠ 0 := by rw [hb]; exact div_ne_zero hPair2 hu3
  have hhNonneg2 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hPair2) hu1
  have he : u 1 / u 3 * h = -1 * b := by
    rw [hH, hb]
    field_simp
  have hIndexJ := half_symbol_le_of_mul_eq_neg D w δ hA (u 1 / u 3) b h (div_ne_zero hu1 hu3) hNonneg6 hhNonneg2 he
  have h23 : w (u 2) = w (u 3) := by
    have hlt : w (u 2 + u 3) < w (u 3) := by
      rw [← Valuation.map_neg, ← hsum]
      exact hLogBound9
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [show u 3 - (u 2 + u 3) = -u 2 by ring, Valuation.map_neg] at this
  have hValOneAddH : w (1 + h) = 1 := by
    rw [show 1 + h = -(u 0 / u 1) by rw [hH]; field_simp; ring, Valuation.map_neg, map_div₀,
      h0, h1, div_self (by rw [← h1]; exact hw1)]
  have hValOneAddB : w (1 + b) = 1 := by
    rw [show 1 + b = -(u 2 / u 3) by rw [hb, hsum]; field_simp; ring, Valuation.map_neg,
      map_div₀, h23, div_self hPowBound]
  have hwAux2 : w (b ^ 2 * h ^ 2 * halfSymbol D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) =
      w (b * h * halfSymbol D δ b h) ^ 2 := by
    rw [show b ^ 2 * h ^ 2 * halfSymbol D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      (b * h * halfSymbol D δ b h) ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) by ring, map_div₀, map_mul,
      map_pow, map_pow, map_pow, hValOneAddH, hValOneAddB, one_pow, one_mul, div_one]
  rw [nu_div_first_factor]
  rcases le_max_iff.1 hIndexJ with hIndexJ | hIndexJ
  ·
    have hRankProductEq : w (b * h * halfSymbol D δ (u 1 / u 3) b) = w ((u 0 + u 1) * scaledPairSumHalfSymbol D δ u) := by
      have e : ∀ J : F, (u 0 + u 1) / u 3 * (-(u 0 + u 1) / u 1) * J =
          -((u 0 + u 1) * ((u 0 + u 1) * J / (u 1 * u 3))) := by
        intro J
        field_simp
      unfold scaledPairSumHalfSymbol
      rw [hb, hH, e, Valuation.map_neg]
    have hX : w (b * h * halfSymbol D δ b h) ^ 2 ≤ w ((u 0 + u 1) * scaledPairSumHalfSymbol D δ u) ^ 2 := by
      refine pow_le_pow_left' ?_ 2
      rw [← hRankProductEq, map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl hIndexJ
    have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u = w ((∏ i,
        u i) * scaledPairSumHalfSymbol D δ u ^ 7) * n746359 w u ^ 3 := by
      unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
      rw [if_pos hApprox4]
    have hStep17 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w (b * h * halfSymbol D δ b h) ^ 2) ^ 7 ≤
        ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 2 * w ((u 0 + u 1) / u 0) ^ 14 := by
      calc _ ≤ w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w ((u 0 + u 1) * scaledPairSumHalfSymbol D δ u) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hX 7)
        _ = _ := by
          rw [hjs, ← h0]
          simp only [← map_pow, ← map_mul]
          congr 1
          field_simp
    have ht : w ((u 0 + u 1) / u 0) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hw0), h0, ← h1]
      exact hLamBound2
    have hPowFourteenLe2 : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 14 ≤
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
      rw [hDataZ]
      unfold ArithmeticCore.DiophantineExamples.localValuationBound
      exact le_max_of_le_right (le_max_right _ _)
    rw [hwAux2]
    refine lt_of_le_of_lt (pow_le_pow_left' hStep17 7) ?_
    by_cases hj : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u = 0
    · rw [hj, zero_pow two_ne_zero, zero_mul, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · rw [mul_pow, ← pow_mul, ← pow_mul]
      refine lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 hj) _)
        (pow_lt_one₀ zero_le ht (by norm_num))) ?_
      exact hPowFourteenLe2
  ·
    have hbe : b = -(u 2 / u 3) - 1 := by
      rw [hb, hsum]
      field_simp
      ring
    have hDBound6 : D b = -D (u 2 / u 3) := by
      rw [hbe, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    have hHtBound : w h ≤ 1 := by
      rw [hH, map_div₀, Valuation.map_neg, div_le_one₀ (zero_lt_iff.2 hw1)]
      exact hLamBound2.le
    have hValEq23_2 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self hPowBound]
    have hom : w (b * h * logDeriv2 D b) ≤ w (logDeriv2 D (u 2 / u 3)) := by
      have e : b * h * logDeriv2 D b = -(h * (u 2 / u 3) * logDeriv2 D (u 2 / u 3)) := by
        unfold logDeriv2
        rw [hDBound6]
        field_simp
      rw [e, Valuation.map_neg, map_mul, map_mul, hValEq23_2, mul_one]
      exact mul_le_of_le_one_left zero_le hHtBound
    have hX : w (b ^ 2 * h ^ 2 * halfSymbol D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
        w (logDeriv2 D (u 2 / u 3) ^ 2) := by
      rw [hwAux2, map_pow]
      refine pow_le_pow_left' (le_trans ?_ hom) 2
      rw [map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl hIndexJ
    refine lt_of_le_of_lt ?_ (nu_block_vector_sq_lt_radius D u w δ hn h0 hDataZ hR)
    rw [nu_div_first_factor]
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7

theorem nu_div_first_expand (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) :
    nu2 w u (Y / u 0) = w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ^ 7 := by
  unfold nu2
  rw [Fin.prod_univ_four]
  congr 2
  ring

theorem nu_add_div_first_lt (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : nu2 w u (X / u 0) < R) (hY : nu2 w u (Y / u 0) < R) : nu2 w u ((X + Y) / u 0) < R := by
  have key : ∀ Z, nu2 w u (Z / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Z ^ 7) ^ 7 := by
    intro Z
    unfold nu2
    congr 1
    rw [← map_pow, ← map_mul]
    congr 1
    ring
  rw [key] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem nu_lt_of_weighted_le_pow_lt (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ≤ c) (hc : c ^ 7 < R) :
    nu2 w u (Y / u 0) < R := by
  rw [nu_div_first_expand]
  exact lt_of_le_of_lt (pow_le_pow_left' hY 7) hc

theorem nu_lt_of_weighted_lt_pow_le (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) < c) (hc : c ^ 7 ≤ R) :
    nu2 w u (Y / u 0) < R := by
  rw [nu_div_first_expand]
  exact lt_of_lt_of_le (pow_lt_pow_left₀ hY zero_le (by norm_num)) hc

theorem valuation_mul_le_of_left_le_one (w : Valuation F Γ) (V W M : F) (c : Γ) (e : V = W * M) (hW : w W ≤ 1)
    (hM : w M ≤ c) : w V ≤ c := by
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' hW).trans hM

theorem valuation_triple_mul_lt (w : Valuation F Γ) (V W M K : F) (c : Γ) (e : V = W * M * K)
    (hW : w W ≤ 1) (hM : w M < c) (hK : 0 < w K) : w V < c * w K := by
  rw [e, map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (mul_le_of_le_one_left' hW) le_rfl)
    (mul_lt_mul_of_pos_right hM hK)

theorem valuation_correction_pow_seven_le (w : Valuation F Γ) (q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2) (V g N : F)
    (e : V = q g ^ 7 * N) : w V ≤ w (g ^ 14 * N) := by
  rw [e, map_mul, map_mul, map_pow, map_pow, show 14 = 2 * 7 from rfl, pow_mul]
  exact mul_le_mul' (pow_le_pow_left' (hq g) 7) le_rfl

theorem controlled_nu_correction_lt_radius {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : QuadraticCorrectionBounds w δ q) (hN : LocalConfiguration D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (hDataZ : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u =
        ArithmeticCore.DiophantineExamples.localValuationBound D w δ u) (hR :
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    nu2 w u ((b * logDeriv2 D (u 0 / u 1) * (logDeriv2 D b - 2 * logDeriv2 D U - logDeriv2 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (quadraticSymbol D δ q b h - halfSymbol D δ b h ^ 2) + h * logDeriv2 D b * (logDeriv2 D h - logDeriv2 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2 / u 0) < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have hFirstBound4 := hu.ne 2
  have sampleDegrees := hu.ne 3
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  obtain ⟨hComponentProductLe, hb1, hBBound⟩ := hN
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.2 (hw hx)
  have hValThree : w (u 3) ≤ w (u 0) :=
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)).trans_eq h0.symm
  have hValEq23_3 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination hsum
    have h' : w (-(u 0 + u 1)) < w (-u 3) := by
      rw [Valuation.map_neg, Valuation.map_neg]
      exact hBBound
    rw [e, Valuation.map_add_eq_of_lt_right w h', Valuation.map_neg]
  have hValRatio23 : w (u 2 / u 3) = 1 := by rw [map_div₀, hValEq23_3, div_self (hw sampleDegrees)]
  have hValRatio01 : w (u 0 / u 1) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have fixes_of_commute : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have hRatio30LeOne : w (u 3 / u 0) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_one₀ (hpos n0)).2 hValThree
  have hSumDivThreeLtOne : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos sampleDegrees)).2 hBBound
  have hSumDivZeroLtOne : w ((u 0 + u 1) / u 0) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos n0)).2 (hb1.trans_eq (h1.trans h0.symm))
  have slack : w b < 1 := hb ▸ hSumDivThreeLtOne
  have pointFiltration : w h < 1 := by
    rw [hH, neg_div, Valuation.map_neg, map_div₀]
    exact (div_lt_one₀ (hpos n1)).2 hb1
  have hValUnit : w ((1 + b)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w slack, inv_one]
  have hOneAddHUnit : w ((1 + h)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w pointFiltration, inv_one]
  have two_mul_dist_le_of_geodesics : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have hNonneg6 : b ≠ 0 := by
    rw [hb]
    exact div_ne_zero hs0 sampleDegrees
  have hU3 : U ≠ 0 := by
    rw [hU]
    exact div_ne_zero (neg_ne_zero.2 n1) sampleDegrees
  have hhNonneg2 : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 hs0) n1
  have h1b : 1 + b ≠ 0 := fun e => by
    have := hValUnit
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have hOneAddEq : 1 + h ≠ 0 := fun e => by
    have := hOneAddHUnit
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have hDBound6 : D b = -(u 2 / u 3) * logDeriv2 D (u 2 / u 3) := by
    have e : b = -(u 2 / u 3) - 1 := by
      rw [hb]
      field_simp
      linear_combination hsum
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold logDeriv2
    field_simp
  have hDEstimate : D h = -(u 0 / u 1) * logDeriv2 D (u 0 / u 1) := by
    have e : h = -(u 0 / u 1) - 1 := by
      rw [hH]
      field_simp
      ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold logDeriv2
    field_simp
  have hUo : logDeriv2 D U = logDeriv2 D (u 1 / u 3) := by
    simp only [logDeriv2, hU, neg_div, map_neg, div_neg, neg_neg]
  have hBlockDiv2 : ∀ g k : F, g ≠ 0 → k ≠ 0 → logDeriv2 D (g / k) = logDeriv2 D g - logDeriv2 D k := by
    intro g k hg hk
    simp only [logDeriv2, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hBoundAux5 : logDeriv2 D h - logDeriv2 D b = -logDeriv2 D (u 1 / u 3) := by
    have e : h = b / U := by
      rw [hH, hb, hU]
      field_simp
    rw [e, hBlockDiv2 b U hNonneg6 hU3, hUo]
    ring
  have hEvalEq6 : quadraticSymbol D δ q b h - halfSymbol D δ b h ^ 2 =
      q b / b ^ 2 * logDeriv2 D h ^ 2 + q h / h ^ 2 * logDeriv2 D b ^ 2 + logDeriv2 D b * logDeriv2 D h := by
    unfold quadraticSymbol
    ring
  have hLogDeriv : logDeriv2 D b = -(u 2 / u 3) * logDeriv2 D (u 2 / u 3) / b := by
    rw [show logDeriv2 D b = D b / b from rfl, hDBound6]
  have hBlockH : logDeriv2 D h = -(u 0 / u 1) * logDeriv2 D (u 0 / u 1) / h := by
    rw [show logDeriv2 D h = D h / h from rfl, hDEstimate]
  rw [hEvalEq6, hBoundAux5, hUo, hLogDeriv, hBlockH]
  have hRatio20LeOne : w (u 2 / u 0) ≤ 1 := by
    rw [map_div₀, hValEq23_3]
    exact (div_le_one₀ (hpos n0)).2 hValThree
  have hp : ∀ i j, ArithmeticCore.DiophantineExamples.pp D w u i j = w (u i * u j * logDeriv2 D (u i / u j) ^ 7 / u 0 ^ 2) := by
    intro i j
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [← h0, map_div₀, map_pow]
  have hProdAux5 : w (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
    rw [← hp]
    exact le_max_left _ _
  have hPair23Le : w (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := by
    rw [← hp]
    exact le_max_right _ _
  have hPair13Le : w (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ≤ ArithmeticCore.DiophantineExamples.f670928 D w u := by
    rw [← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have hProdLt2 := hProdAux5.trans_lt hComponentProductLe
  have hPair23Lt2 := hPair23Le.trans_lt hComponentProductLe
  have hPos10 : 0 < ArithmeticCore.DiophantineExamples.f670928 D w u := lt_of_le_of_lt zero_le hComponentProductLe
  have hLt : (ArithmeticCore.DiophantineExamples.o153732 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u) ^ 7 <
      ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
    have hle : (ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u) ^ 7 ≤
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
      rw [hDataZ]
      exact le_max_of_le_left (le_max_left _ _)
    rcases eq_or_ne (ArithmeticCore.DiophantineExamples.o153732 D w u) 0 with e | e
    · rw [e, mul_zero, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · exact lt_of_lt_of_le (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hComponentProductLe (zero_lt_iff.2 e))
        zero_le (by norm_num)) hle
  have hFourK : pairMaxRatio w u = w (u 3) / w (u 0) := by
    unfold pairMaxRatio
    rw [h1, ← h0, max_self, hValEq23_3, max_self, min_eq_right hValThree]
  obtain ⟨kappa43, hKAux5⟩ : ∃ kappa43 : F, kappa43 = ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 := ⟨_, rfl⟩
  have hz2 : (ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.f670928 D w u *
      w kappa43) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
    have hle : ((w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7 ≤
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
      rw [hDataZ]
      exact le_max_of_le_left (le_max_right _ _)
    have e : (w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 / pairMaxRatio w u ^ 5 =
        ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.f670928 D w u * w kappa43 := by
      rw [hFourK, ← h0, hKAux5, sq]
      simp only [div_eq_mul_inv, map_mul, map_pow, map_inv₀]
      ac_rfl
    rwa [e] at hle
  have hK1 : w kappa43 ≤ 1 := by
    rw [hKAux5, show ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 =
      ((u 0 + u 1) / u 3) ^ 5 * ((u 0 + u 1) / u 0) ^ 2 by field_simp, map_mul, map_pow,
      map_pow]
    exact mul_le_one' (pow_le_one₀ zero_le hSumDivThreeLtOne.le) (pow_le_one₀ zero_le hSumDivZeroLtOne.le)
  have hK0 : 0 < w kappa43 := by
    rw [hKAux5]
    exact hpos (div_ne_zero (pow_ne_zero _ (div_ne_zero hs0 n0))
      (pow_ne_zero _ (div_ne_zero sampleDegrees n0)))
  suffices hS : nu2 w u ((-(u 2 / u 3) * logDeriv2 D (u 2 / u 3) * logDeriv2 D (u 0 / u 1) * (1 + b)⁻¹ ^ 2
      + -(2 * b * logDeriv2 D (u 0 / u 1) * logDeriv2 D (u 1 / u 3)) * (1 + b)⁻¹ ^ 2
      + -(b * logDeriv2 D (u 0 / u 1) ^ 2) * (1 + b)⁻¹ ^ 2
      + q b * (u 0 / u 1) ^ 2 * logDeriv2 D (u 0 / u 1) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + q h * (u 2 / u 3) ^ 2 * logDeriv2 D (u 2 / u 3) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * (u 0 / u 1) * logDeriv2 D (u 2 / u 3) * logDeriv2 D (u 0 / u 1) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * logDeriv2 D (u 2 / u 3) * logDeriv2 D (u 1 / u 3) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2) / u 0) < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u by
    convert hS using 3
    field_simp
    ring
  generalize (1 + b)⁻¹ = finalCost at hValUnit ⊢
  generalize (1 + h)⁻¹ = ch at hOneAddHUnit ⊢
  generalize logDeriv2 D (u 0 / u 1) = hBlock01Val at hProdAux5 hProdLt2 ⊢
  generalize logDeriv2 D (u 2 / u 3) = hBlock23Val at hPair23Le hPair23Lt2 ⊢
  generalize logDeriv2 D (u 1 / u 3) = first_offset_add_width_le_q_one at hPair13Le ⊢
  subst hb hH
  refine nu_add_div_first_lt w u _ _ _ (nu_add_div_first_lt w u _ _ _ (nu_add_div_first_lt w u _ _ _
    (nu_add_div_first_lt w u _ _ _ (nu_add_div_first_lt w u _ _ _
      (nu_add_div_first_lt w u _ _ _ ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine nu_lt_of_weighted_le_pow_lt w u _ _ _ (valuation_mul_le_of_left_le_one w _
      (-((u 2 / u 3) ^ 7 * finalCost ^ 14 * (u 1 / u 0) * (u 2 / u 0) * (u 3 / u 0)))
      (u 0 * u 1 * hBlock01Val ^ 7 / u 0 ^ 2 * (u 2 * u 3 * hBlock23Val ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) hLt
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, hValRatio23, hValUnit, fixes_of_commute, one_pow, one_mul, mul_one]
      exact mul_le_one' hRatio20LeOne hRatio30LeOne
    · rw [map_mul]
      exact mul_le_mul' hProdAux5 hPair23Le
  · refine nu_lt_of_weighted_lt_pow_le w u _ _ _ (valuation_triple_mul_lt w _
      (-(2 ^ 7 * finalCost ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0)))
      (u 0 * u 1 * hBlock01Val ^ 7 / u 0 ^ 2 * (u 1 * u 3 * first_offset_add_width_le_q_one ^ 7 / u 0 ^ 2)) kappa43 _ ?_ ?_ ?_ hK0) hz2
    · rw [hKAux5]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, hValRatio23, hValUnit, one_pow, mul_one]
      exact mul_le_one' (pow_le_one₀ zero_le two_mul_dist_le_of_geodesics) hRatio30LeOne
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hPair13Le) (mul_lt_mul_of_pos_right hProdLt2 hPos10)
  · refine nu_lt_of_weighted_lt_pow_le w u _ _ _ (valuation_triple_mul_lt w _
      (-(finalCost ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0) ^ 2))
      (u 0 * u 1 * hBlock01Val ^ 7 / u 0 ^ 2 * (u 0 * u 1 * hBlock01Val ^ 7 / u 0 ^ 2)) kappa43 _ ?_ ?_ ?_ hK0) hz2
    · rw [hKAux5]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, hValRatio23, hValUnit, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le hRatio30LeOne
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hProdLt2.le) (mul_lt_mul_of_pos_right hProdLt2 hPos10)
  · refine nu_lt_of_weighted_lt_pow_le w u _ _ _ (lt_of_le_of_lt (valuation_correction_pow_seven_le w q hF.bound _ ((u 0 + u 1) / u 3)
      ((u 0 / u 1) ^ 14 * hBlock01Val ^ 14 * ch ^ 14 * finalCost ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (valuation_triple_mul_lt w _ ((u 0 / u 1) ^ 14 * ch ^ 14 * finalCost ^ 14 * (u 2 / u 3) ^ 2 * kappa43)
      (u 0 * u 1 * hBlock01Val ^ 7 / u 0 ^ 2 * (u 0 * u 1 * hBlock01Val ^ 7 / u 0 ^ 2)) kappa43 _ ?_ ?_ ?_ hK0)) hz2
    · ring
    · rw [hKAux5]
      field_simp
    · simp only [map_mul, map_pow, hValRatio01, hValRatio23, hValUnit, hOneAddHUnit, one_pow, one_mul]
      exact hK1
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hProdLt2.le) (mul_lt_mul_of_pos_right hProdLt2 hPos10)
  · refine nu_lt_of_weighted_le_pow_lt w u _ _ _ (le_trans (valuation_correction_pow_seven_le w q hF.bound _ (-(u 0 + u 1) / u 1)
      ((u 2 / u 3) ^ 14 * hBlock23Val ^ 14 * ch ^ 14 * finalCost ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (valuation_mul_le_of_left_le_one w _ ((u 2 / u 3) ^ 14 * ch ^ 14 * finalCost ^ 14 * ((u 0 + u 1) / u 0) ^ 14
        * (u 0 / u 1) ^ 12)
      (u 2 * u 3 * hBlock23Val ^ 7 / u 0 ^ 2 * (u 2 * u 3 * hBlock23Val ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_)) hLt
    · ring
    · field_simp
    · simp only [map_mul, map_pow, hValRatio01, hValRatio23, hValUnit, hOneAddHUnit, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le hSumDivZeroLtOne.le
    · rw [map_mul]
      exact mul_le_mul' hPair23Le hPair23Le
  · refine nu_lt_of_weighted_le_pow_lt w u _ _ _ (valuation_mul_le_of_left_le_one w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 13 * ch ^ 14 * finalCost ^ 14 * ((u 0 + u 1) / u 3) ^ 5
        * ((u 0 + u 1) / u 0) ^ 9))
      (u 0 * u 1 * hBlock01Val ^ 7 / u 0 ^ 2 * (u 2 * u 3 * hBlock23Val ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) hLt
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, hValRatio01, hValRatio23, hValUnit, hOneAddHUnit, one_pow, one_mul]
      exact mul_le_one' (pow_le_one₀ zero_le hSumDivThreeLtOne.le) (pow_le_one₀ zero_le hSumDivZeroLtOne.le)
    · rw [map_mul]
      exact mul_le_mul' hProdAux5 hPair23Le
  · refine nu_lt_of_weighted_lt_pow_le w u _ _ _ (valuation_triple_mul_lt w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 6 * ch ^ 14 * finalCost ^ 14 * ((u 0 + u 1) / u 3)
        * ((u 0 + u 1) / u 0) ^ 6))
      (u 2 * u 3 * hBlock23Val ^ 7 / u 0 ^ 2 * (u 1 * u 3 * first_offset_add_width_le_q_one ^ 7 / u 0 ^ 2)) kappa43 _ ?_ ?_ ?_ hK0) hz2
    · rw [hKAux5]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, hValRatio01, hValRatio23, hValUnit, hOneAddHUnit, one_pow, one_mul]
      exact mul_le_one' hSumDivThreeLtOne.le (pow_le_one₀ zero_le hSumDivZeroLtOne.le)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hPair13Le) (mul_lt_mul_of_pos_right hPair23Lt2 hPos10)

theorem scaled_sq_pow_lt_of_two_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c x R : Γ)
    (hR : R ≠ 0) (hx : (c * x ^ 14) ^ 7 ≤ R) : (c * (w 2 * x ^ 2) ^ 7) ^ 7 < R := by
  have e : (c * (w 2 * x ^ 2) ^ 7) ^ 7 = w 2 ^ 49 * (c * x ^ 14) ^ 7 := by
    rw [mul_pow (w 2), ← pow_mul, mul_left_comm, mul_pow (w 2 ^ 7), ← pow_mul]
  rw [e]
  by_cases hy : (c * x ^ 14) ^ 7 = 0
  · rw [hy, mul_zero]
    exact zero_lt_iff.2 hR
  · exact lt_of_lt_of_le
      (mul_lt_of_lt_one_left (zero_lt_iff.2 hy) (pow_lt_one₀ zero_le h2 (by norm_num))) hx

theorem valuation_three_sum_le {F : Type} [Field F] (w : Valuation F Γ) (a x y z : F) (m : Γ)
    (e : a = x + y + z) (hx : w x ≤ m) (hy : w y ≤ m) (hz : w z ≤ m) : w a ≤ m := by
  rw [e]
  exact w.map_add_le (w.map_add_le hx hy) hz

theorem valuation_mul_pow_eq_of_unit {F : Type} [Field F] (w : Valuation F Γ) (X Y Z : F) (n : ℕ)
    (hDataZ : w Z = 1) (e : X = Y * Z ^ n) : w X = w Y := by
  rw [e, map_mul, map_pow, hDataZ, one_pow, mul_one]

theorem controlled_error_bound_lt_radius {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hN : LocalConfiguration D w u) (h0 : w (u 0) = n746359 w u)
    (h1 : w (u 1) = n746359 w u)
    (hDataZ : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u =
        ArithmeticCore.DiophantineExamples.localValuationBound D w δ u) (hR :
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (halfSymbol D δ b (1 + h))) (w (logDeriv2 D b)))) ^ 2) ^ 7) ^ 7 <
      ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
  obtain ⟨hmul, hanti, hBase4, hshift, -⟩ := half_symbol_identities_and_bounds D w δ hA
  have hN' := hN
  obtain ⟨hnn, hNFirstBound, hNSecondBound⟩ := hN'
  have hu0 : u 0 ≠ 0 := hu.ne 0
  have hu1 : u 1 ≠ 0 := hu.ne 1
  have hu2 : u 2 ≠ 0 := hu.ne 2
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hpos : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hsum
    rw [e, Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i / u 0) ≤ 1 := by
    intro i
    rw [map_div₀, div_le_one₀ (hpos _ hu0), h0]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hAux2 : w (u 1 / u 0) = 1 := by
    rw [map_div₀, h0, h1, div_self (h0 ▸ (Valuation.ne_zero_iff w).2 hu0)]
  have h32 : w (u 2 / u 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 hu3)]
  have hb1 : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hpos _ hu3)]
    exact hNSecondBound
  have hLower : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hpos _ hu1)]
    exact hNFirstBound
  have hbNeZero : b ≠ 0 := by rw [hb]; exact div_ne_zero hs hu3
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have hNonzero15 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hs) hu1
  have hHIdentity : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; try ring
  have hOneAddEq : 1 + h ≠ 0 := by rw [hHIdentity]; exact neg_ne_zero.2 (div_ne_zero hu0 hu1)
  have hBasicOpenLe : b = h * U := by rw [hb, hH, hU]; field_simp; try ring
  set j := halfSymbol D δ (u 1 / u 3) b with hj
  set m := max (w j) (w (logDeriv2 D b)) with hm
  have hbSq : halfSymbol D δ b b = 0 := by simp [ArithmeticCore.DiophantineExamples.halfSymbol, ArithmeticCore.ValuationComplexes.symbol]
  have hm1 : w (halfSymbol D δ (-1) b) ≤ w (logDeriv2 D b) := by
    rw [hanti, Valuation.map_neg]
    exact (hBase4 b).2
  have hValBound4 : w (halfSymbol D δ U b) ≤ m := by
    have e : U = u 1 / u 3 * (-1) := by rw [hU]; ring
    have hx := hmul (u 1 / u 3) (-1) b (div_ne_zero hu1 hu3) (by norm_num) hbNeZero
    rw [← e] at hx
    exact valuation_three_sum_le w _ j (halfSymbol D δ (-1) b) _ m (by ring) (le_max_left _ _)
      (hm1.trans (le_max_right _ _)) (hx.trans (le_max_right _ _))
  have hScaledRankLe : w (halfSymbol D δ b h) ≤ m := by
    have hx := hmul h U b hNonzero15 hUne hbNeZero
    rw [← hBasicOpenLe] at hx
    rw [hanti, Valuation.map_neg]
    refine valuation_three_sum_le w _ (halfSymbol D δ b b) (-halfSymbol D δ U b)
      (-(halfSymbol D δ b b - halfSymbol D δ h b - halfSymbol D δ U b))
      m (by ring) (by rw [hbSq, map_zero]; exact zero_le) (by rw [Valuation.map_neg]; exact hValBound4)
      (by rw [Valuation.map_neg]; exact hx.trans (le_max_right _ _))
  have hRankBOneAddH : w (halfSymbol D δ b (1 + h)) ≤ m := by
    have hx := hshift b h hbNeZero hNonzero15 hOneAddEq
    rw [max_eq_left hLower.le, one_mul] at hx
    have e : w (halfSymbol D δ b (1 + h)) = w ((1 + h) * halfSymbol D δ b (1 + h)) := by
      rw [map_mul, Valuation.map_one_add_of_lt w hLower, one_mul]
    rw [e]
    refine valuation_three_sum_le w _ (h * halfSymbol D δ b h) ((1 + h) * halfSymbol D δ b (1 + h) - h * halfSymbol D δ b h) 0 m
      (by ring) ?_ (hx.trans (le_max_right _ _)) (by rw [map_zero]; exact zero_le)
    rw [map_mul]
    exact (mul_le_of_le_one_left' hLower.le).trans hScaledRankLe
  have hRankRatioB : w (halfSymbol D δ (u 0 / u 1) b) ≤ m := by
    have e : u 0 / u 1 = -1 * (1 + h) := by rw [hHIdentity]; ring
    have hx := hmul (-1) (1 + h) b (by norm_num) hOneAddEq hbNeZero
    rw [← e] at hx
    refine valuation_three_sum_le w _ (halfSymbol D δ (-1) b) (halfSymbol D δ (1 + h) b) _ m (by ring)
      (hm1.trans (le_max_right _ _)) ?_ (hx.trans (le_max_right _ _))
    rw [hanti, Valuation.map_neg]
    exact hRankBOneAddH
  set Y := max (max (w (b * j)) (w (logDeriv2 D (u 2 / u 3))))
    (max (w (b * logDeriv2 D U)) (w (logDeriv2 D (u 0 / u 1)))) with hY
  have hBRewrite : b = -(u 2 / u 3) - 1 := by rw [hb]; field_simp; linear_combination hsum
  have hBlockProductEq : w (b * logDeriv2 D b) = w (logDeriv2 D (u 2 / u 3)) := by
    have e1 : b * logDeriv2 D b = -D (u 2 / u 3) := by
      unfold ArithmeticCore.DiophantineExamples.logDeriv2
      rw [mul_div_cancel₀ _ hbNeZero]
      rw [hBRewrite, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero]
    have e2 : logDeriv2 D (u 2 / u 3) * (u 2 / u 3) = D (u 2 / u 3) := by
      unfold ArithmeticCore.DiophantineExamples.logDeriv2
      field_simp
    rw [e1, Valuation.map_neg, ← e2, map_mul, h32, mul_one]
  have hApproachValue : ∀ x, x ≤ m → w b * x ≤ Y := by
    intro x hx
    refine (mul_le_mul_right hx (w b)).trans ?_
    rw [hm, Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b)), ← map_mul, ← map_mul,
      hBlockProductEq]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have hBlockU : w b * w (logDeriv2 D U) ≤ Y := by
    rw [← map_mul]
    exact le_max_of_le_right (le_max_left _ _)
  have hBlock01Bound : w b * w (logDeriv2 D (u 0 / u 1)) ≤ Y :=
    (mul_le_of_le_one_left' hb1.le).trans (le_max_of_le_right (le_max_right _ _))
  have hNegOne5 : w b * w (logDeriv2 D (-1 : F)) ≤ Y := by
    have : logDeriv2 D (-1 : F) = 0 := by simp [ArithmeticCore.DiophantineExamples.logDeriv2]
    rw [this, map_zero, mul_zero]
    exact zero_le
  have hMaxBound : ∀ x y : Γ, w b * max x y = max (w b * x) (w b * y) :=
    fun x y => Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b))
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (halfSymbol D δ b (1 + h))) (w (logDeriv2 D b)))) with hMDef
  have hM : w b * M ≤ Y := by
    rw [hMDef]
    simp only [ArithmeticCore.DiophantineExamples.size, hMaxBound, max_le_iff]
    and_intros
    all_goals first
      | exact hApproachValue _ ‹_›
      | exact hBlockU
      | exact hBlock01Bound
      | exact hNegOne5
      | exact hApproachValue _ (le_max_right _ _)
      | exact hApproachValue _ (hm1.trans (le_max_right _ _))
  set c := w ((∏ i, u i) ^ 2 / u 0 ^ 8) with hc
  have hpp : ∀ i k, ArithmeticCore.DiophantineExamples.pp D w u i k = w (u i * u k * logDeriv2 D (u i / u k) ^ 7 / u 0 ^ 2) := by
    intro i k
    rw [ArithmeticCore.DiophantineExamples.pp, map_div₀, map_pow, h0]
  have hpn : ∀ i k, ArithmeticCore.DiophantineExamples.pp D w u i k ≤ ArithmeticCore.DiophantineExamples.f670928 D w u := fun i k =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
      (Finset.mem_univ (i, k))
  have hA' : (c * w (b * j) ^ 14) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
    have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u =
        w ((∏ i, u i) * ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D δ u ^ 7 * u 0 ^ 3) := by
      rw [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, ite_cond_eq_true _ _ (eq_true hN), ← h0]
      simp only [map_mul, map_pow]
    have e : c * w (b * j) ^ 14 = ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 2 := by
      rw [hjs, hc, ← map_pow, ← map_mul, ← map_pow]
      refine valuation_mul_pow_eq_of_unit w _ _ (u 1 / u 0) 14 hAux2 ?_
      rw [ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol, ← hb, ← hj, hb]
      field_simp
      try ring
    rw [e, ← pow_mul, hDataZ, ArithmeticCore.DiophantineExamples.localValuationBound]
    exact le_max_of_le_right (le_max_right _ _)
  have hB' : (c * w (logDeriv2 D (u 2 / u 3)) ^ 14) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
    have e : c * w (logDeriv2 D (u 2 / u 3)) ^ 14 = ArithmeticCore.DiophantineExamples.pp D w u 2 3 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      refine valuation_mul_pow_eq_of_unit w _ _ (u 1 / u 0) 2 hAux2 ?_
      rw [Fin.prod_univ_four]
      field_simp
      try ring
    have hp : ArithmeticCore.DiophantineExamples.pp D w u 2 3 ^ 2 ≤ ArithmeticCore.DiophantineExamples.f670928 D w u *
        ArithmeticCore.DiophantineExamples.o153732 D w u := by
      have hFirst : ArithmeticCore.DiophantineExamples.pp D w u 2 3 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := le_max_right _ _
      rw [sq]
      exact mul_le_mul' (hFirst.trans hnn.le) hFirst
    rw [e, hDataZ, ArithmeticCore.DiophantineExamples.localValuationBound]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' hp 7))
  have hD' : (c * w (logDeriv2 D (u 0 / u 1)) ^ 14) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
    have e : c * w (logDeriv2 D (u 0 / u 1)) ^ 14 ≤ ArithmeticCore.DiophantineExamples.pp D w u 0 1 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * logDeriv2 D (u 0 / u 1) ^ 14 =
          (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 *
            ((u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
        rw [Fin.prod_univ_four]
        field_simp
        try ring
      rw [e', map_mul]
      refine mul_le_of_le_one_right' ?_
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' (hle 3) 2)).trans (pow_le_one' (hle 2) 2)
    have hp : ArithmeticCore.DiophantineExamples.pp D w u 0 1 ^ 2 ≤ ArithmeticCore.DiophantineExamples.f670928 D w u *
        ArithmeticCore.DiophantineExamples.o153732 D w u := by
      have hFirst : ArithmeticCore.DiophantineExamples.pp D w u 0 1 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := le_max_left _ _
      rw [sq]
      exact mul_le_mul' (hFirst.trans hnn.le) hFirst
    rw [hDataZ, ArithmeticCore.DiophantineExamples.localValuationBound]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' (e.trans hp) 7))
  have hFourK : pairMaxRatio w u = w (u 3 / u 0) := by
    have hmax : max (w (u 0)) (w (u 1)) = n746359 w u := by rw [h0, h1, max_self]
    have hThreePow : w (u 3) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
    rw [ArithmeticCore.ValuationComplexes.pairMaxRatio, hmax, h23, max_self, min_eq_right hThreePow, map_div₀, h0]
  have hC' : (c * w (b * logDeriv2 D U) ^ 14) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
    have hOrdEq2 : logDeriv2 D U = logDeriv2 D (u 1 / u 3) := by
      rw [hU, neg_div]
      unfold ArithmeticCore.DiophantineExamples.logDeriv2
      rw [Derivation.map_neg, neg_div_neg_eq]
    have e1 : c * w (b * logDeriv2 D U) ^ 14 ≤ w (((u 0 + u 1) / u 0) ^ 7 *
        (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 / (u 3 / u 0) ^ 5) := by
      rw [hc, ← map_pow, ← map_mul, hOrdEq2]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * (b * logDeriv2 D (u 1 / u 3)) ^ 14 =
          ((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
            (u 3 / u 0) ^ 5 * ((u 2 / u 3) ^ 2 * b ^ 7) := by
        rw [Fin.prod_univ_four, hb]
        field_simp
        try ring
      rw [e', map_mul w _ ((u 2 / u 3) ^ 2 * b ^ 7), map_mul w ((u 2 / u 3) ^ 2),
        map_pow w (u 2 / u 3),
        h32, one_pow, one_mul, map_pow w b]
      exact mul_le_of_le_one_right' (pow_le_one' hb1.le 7)
    have e2 : w (((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
        (u 3 / u 0) ^ 5) ≤
          (w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 / pairMaxRatio w u ^ 5 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, ← hpp, hFourK, map_div₀ w (u 0 + u 1),
        h0]
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hpn 1 3) 2) _) _
    rw [hDataZ, ArithmeticCore.DiophantineExamples.localValuationBound]
    exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' (e1.trans e2) 7))
  have hlt : ∀ x y : Γ, (c * (w 2 * x ^ 2) ^ 7) ^ 7 < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u →
      (c * (w 2 * y ^ 2) ^ 7) ^ 7 < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u →
      (c * (w 2 * max x y ^ 2) ^ 7) ^ 7 < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]; exact hy
    · rw [max_eq_left hxy]; exact hx
  calc (c * (w 2 * w b ^ 2 * M ^ 2) ^ 7) ^ 7 = (c * (w 2 * (w b * M) ^ 2) ^ 7) ^ 7 := by
        rw [mul_pow (w b) M, ← mul_assoc]
    _ ≤ (c * (w 2 * Y ^ 2) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
          (mul_le_mul_right (pow_le_pow_left' hM 2) _) 7) _) 7
    _ < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
      rw [hY]
      exact hlt _ _ (hlt _ _ (scaled_sq_pow_lt_of_two_lt_one w h2 c _ _ hR hA') (scaled_sq_pow_lt_of_two_lt_one w h2 c _ _ hR hB'))
        (hlt _ _ (scaled_sq_pow_lt_of_two_lt_one w h2 c _ _ hR hC') (scaled_sq_pow_lt_of_two_lt_one w h2 c _ _ hR hD'))

theorem block_vector_neg_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem triple_form_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol halfSymbol symbol
  ring

theorem valuation_half_symbol_symm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (halfSymbol D δ g h) = w (halfSymbol D δ h g) := by
  rw [show halfSymbol D δ g h = -halfSymbol D δ h g by unfold halfSymbol symbol; ring, Valuation.map_neg]

theorem uncontrolled_swap_error_le {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q) (hL : QuadraticSymbolBounds)
    (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u) (hPair2 : w (u 0 + u 1) < n746359 w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (auxiliaryExpression D δ q (u ∘ swap 0 1) - auxiliaryExpression D δ q u - logDeriv2 D (u 2 / u 3) ^ 2
        - (h ^ 2 * (quadraticSymbol D δ q B h - halfSymbol D δ B h ^ 2) + h * logDeriv2 D B * (logDeriv2 D h -
            logDeriv2 D B)) / (1 + h) ^ 2
        - h ^ 2 * halfSymbol D δ B h ^ 2 / (1 + h) ^ 2) ≤
      w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (halfSymbol D δ B (1 + h))) (w (logDeriv2 D B)))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hA hF
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have hBNe2 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 hu2) hu3
  have hNonzero15 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hoff) hu1
  have hNeBot : u 0 / u 1 ≠ 0 := div_ne_zero hu0 hu1
  have hOneAddEq : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have hOneAddHNeZero : 1 + h ≠ 0 := by rw [hOneAddEq]; exact neg_ne_zero.2 hNeBot
  have hA1 : u 0 / u 1 = -1 * (1 + h) := by rw [hOneAddEq]; ring
  have hNondegAux : -u 0 / u 3 = U * (u 0 / u 1) := by rw [hU]; field_simp
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have hValOneAddH : w (1 + h) = 1 := by
    rw [hOneAddEq, Valuation.map_neg, Valuation.map_div, h0, ← h1, div_self hw1]
  have hHtBound : w h ≤ 1 := by
    rw [hH, Valuation.map_div, Valuation.map_neg]
    exact div_le_one_of_le₀ (hPair2.trans_eq h1.symm).le zero_le
  have hom : logDeriv2 D (u 2 / u 3) = logDeriv2 D B := by rw [hB, neg_div, block_vector_neg_eq]
  have hBlockOneAddH : logDeriv2 D (1 + h) = logDeriv2 D (u 0 / u 1) := by rw [hOneAddEq, block_vector_neg_eq]
  have hNormAux2 : auxiliaryExpression D δ q (u ∘ swap 0 1) = quadraticSymbol D δ q (-u 0 / u 3) B := by
    rw [hB]; unfold auxiliaryExpression; simp [Equiv.swap_apply_def]
  have huAux6 : auxiliaryExpression D δ q u = quadraticSymbol D δ q U B := by rw [hU, hB]; rfl
  obtain ⟨e1, -, -, -⟩ := hL' U B (u 0 / u 1) hUne hBNe2 hNeBot
  obtain ⟨e2, e3, -, -⟩ := hL' (-1) B (1 + h) (neg_ne_zero.2 one_ne_zero) hBNe2 hOneAddHNeZero
  obtain ⟨-, -, -, hEstimate12⟩ := hL' B h 1 hBNe2 hNonzero15 one_ne_zero
  have hProjection9 := hEstimate12 hHtBound hValOneAddH
  set M := max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
    (max (size D w δ (-1) B) (max (w (halfSymbol D δ B (1 + h))) (w (logDeriv2 D B)))) with hM
  have hMU : size D w δ U B ≤ M := le_max_of_le_left (le_max_left _ _)
  have hAddBound2 : size D w δ (u 0 / u 1) B ≤ M := le_max_of_le_left (le_max_right _ _)
  have hMLe3 : size D w δ (-1) B ≤ M := le_max_of_le_right (le_max_left _ _)
  have hMAux13 : w (halfSymbol D δ B (1 + h)) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hZero4 : w (logDeriv2 D B) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hSizeOneAddHB : size D w δ (1 + h) B ≤ M := by
    have hRatio01Estimate : w (logDeriv2 D (u 0 / u 1)) ≤ M :=
      le_trans (by unfold size; exact le_max_of_le_right (le_max_left _ _)) hAddBound2
    unfold size
    rw [valuation_half_symbol_symm, hBlockOneAddH]
    exact max_le hMAux13 (max_le hRatio01Estimate hZero4)
  have b1 : w (quadraticSymbol D δ q (U * (u 0 / u 1)) B - quadraticSymbol D δ q U B - quadraticSymbol D δ q (u 0 / u 1) B) ≤
      w 2 * M ^ 2 :=
    e1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hMU hAddBound2) 2))
  have b2 : w (quadraticSymbol D δ q (-1 * (1 + h)) B - quadraticSymbol D δ q (-1) B - quadraticSymbol D δ q (1 + h) B) ≤
      w 2 * M ^ 2 :=
    e2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hMLe3 hSizeOneAddHB) 2))
  have first_index_card_le_two_pow_T : w (quadraticSymbol D δ q (-1) B - logDeriv2 D B ^ 2) ≤ w 2 * M ^ 2 :=
    e3.trans (mul_le_mul' le_rfl (pow_le_pow_left' hZero4 2))
  have first_construction_cost_le_size : w (((1 + h) ^ 2 * quadraticSymbol D δ q B (1 + h) - h ^ 2 * quadraticSymbol D δ q B h
      - h * logDeriv2 D B * (logDeriv2 D h - logDeriv2 D B)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [Valuation.map_div, map_pow, hValOneAddH, one_pow, div_one]
    refine hProjection9.trans ?_
    rw [mul_assoc, sq]
    exact mul_le_mul' le_rfl (mul_le_mul' (max_le hMAux13 hZero4) hZero4)
  have hc : (1 + h) ^ 2 * quadraticSymbol D δ q B (1 + h) / (1 + h) ^ 2 = quadraticSymbol D δ q B (1 + h) := by
    field_simp
  rw [hNormAux2, hNondegAux, huAux6, hom]
  refine le_trans (le_of_eq (congrArg w ?_))
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w b1 b2) first_index_card_le_two_pow_T)
        first_construction_cost_le_size)
  rw [← hA1, triple_form_swap D δ q (1 + h) B]
  linear_combination (-1 : F) * hc

theorem seventh_pow_lt_of_contraction (a b c z : Γ) (hab : a ≤ c * b) (hc : c < 1) (hb : b ^ 7 ≤ z) (hz : z ≠ 0) :
    a ^ 7 < z := by
  by_cases hNonneg6 : b = 0
  · have ha : a = 0 := le_antisymm (by simpa [hNonneg6] using hab) zero_le
    rw [ha, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hz
  · have hlt : a < b := lt_of_le_of_lt hab (mul_lt_of_lt_one_left (zero_lt_iff.2 hNonneg6) hc)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hb

theorem valuation_div_le_one5 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]
  by_contra hc
  have hc' := not_le.1 hc
  have hy' : 0 < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  have := mul_lt_mul_of_pos_right hc' hy'
  rw [one_mul, div_mul_cancel₀ _ hy'.ne'] at this
  exact absurd h (not_le.2 this)

theorem half_symbol_ratio_change_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hbc : b + c ≠ 0) (hB1 : w (-b / c - 1) = max (w (-b / c)) 1) :
    w (halfSymbol D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹)) ≤
      max (w (halfSymbol D δ (a / c) (b / c))) (max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c)))) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := half_symbol_identities_and_bounds D w δ hA
  have hB0 : -b / c ≠ 0 := div_ne_zero (neg_ne_zero.2 hb) hc
  have hU3 : -a / c ≠ 0 := div_ne_zero (neg_ne_zero.2 ha) hc
  have hConstTerm : -b / c - 1 ≠ 0 := by
    rw [div_sub_one hc]
    exact div_ne_zero (fun e => hbc (by linear_combination -e)) hc
  have hEvalEq2 : -b / c ≠ 1 := fun e => hConstTerm (by rw [e, sub_self])
  have hac : a / c ≠ 0 := div_ne_zero ha hc
  have hbc' : b / c ≠ 0 := div_ne_zero hb hc
  have hom : logDeriv2 D (-b / c) = logDeriv2 D (b / c) := by
    rw [neg_div]
    unfold logDeriv2
    rw [map_neg, neg_div_neg_eq]
  have hDetProd : w (logDeriv2 D (-b / c)) ≤
      max (w (halfSymbol D δ (a / c) (b / c))) (max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c)))) := by
    rw [hom]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hMaxBound5 : w (logDeriv2 D (a / c)) ≤
      max (w (halfSymbol D δ (a / c) (b / c))) (max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hLeJ : w (halfSymbol D δ (a / c) (b / c)) ≤
      max (w (halfSymbol D δ (a / c) (b / c))) (max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c)))) :=
    le_max_left _ _
  have hA7 : w (halfSymbol D δ (-b / c - 1) (-b / c)) ≤
      max (w (halfSymbol D δ (a / c) (b / c))) (max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c)))) := by
    have hFiveBound := h5 (-b / c) hB0 hEvalEq2
    rw [hB1] at hFiveBound
    have hpos : (0 : Γ) < max (w (-b / c)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [h2, Valuation.map_neg]
    exact (le_of_mul_le_mul_left hFiveBound hpos).trans hDetProd
  have haAux6 : w (halfSymbol D δ 1 (-b / c)) ≤
      max (w (halfSymbol D δ (a / c) (b / c))) (max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).1.trans hDetProd
  have haLower2 : w (halfSymbol D δ (-1) (-b / c)) ≤
      max (w (halfSymbol D δ (a / c) (b / c))) (max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans hDetProd
  have ha4 : w (halfSymbol D δ (-1) (a / c)) ≤
      max (w (halfSymbol D δ (a / c) (b / c))) (max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans hMaxBound5
  have haBound5 : w (halfSymbol D δ (b / c) (a / c)) ≤
      max (w (halfSymbol D δ (a / c) (b / c))) (max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact hLeJ
  have e1 := (h1 (-b / c - 1) (-a / c)⁻¹ (-b / c) hConstTerm (inv_ne_zero hU3) hB0).trans hDetProd
  have e2 := (h1 (-a / c)⁻¹ (-a / c) (-b / c) (inv_ne_zero hU3) hU3 hB0).trans hDetProd
  have e3 := (h1 (-1) (a / c) (-b / c) (by norm_num) hac hB0).trans hDetProd
  have hEstimate12 := (h1 (-1) (b / c) (a / c) (by norm_num) hbc' hac).trans hMaxBound5
  rw [inv_mul_cancel₀ hU3] at e2
  rw [show -1 * (a / c) = -a / c by ring] at e3
  rw [show -1 * (b / c) = -b / c by ring] at hEstimate12
  have key : halfSymbol D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹) =
      -((halfSymbol D δ ((-b / c - 1) * (-a / c)⁻¹) (-b / c) - halfSymbol D δ (-b / c - 1) (-b / c)
          - halfSymbol D δ (-a / c)⁻¹ (-b / c)) + halfSymbol D δ (-b / c - 1) (-b / c)
        + (halfSymbol D δ 1 (-b / c) - (halfSymbol D δ 1 (-b / c) - halfSymbol D δ (-a / c)⁻¹ (-b / c)
            - halfSymbol D δ (-a / c) (-b / c))
          - ((halfSymbol D δ (-a / c) (-b / c) - halfSymbol D δ (-1) (-b / c) - halfSymbol D δ (a / c) (-b / c))
            + halfSymbol D δ (-1) (-b / c)
            - ((halfSymbol D δ (-b / c) (a / c) - halfSymbol D δ (-1) (a / c) - halfSymbol D δ (b / c) (a / c))
              + halfSymbol D δ (-1) (a / c) + halfSymbol D δ (b / c) (a / c))))) := by
    rw [h2 (-b / c) ((-b / c - 1) * (-a / c)⁻¹), h2 (a / c) (-b / c)]
    ring
  rw [key, Valuation.map_neg]
  exact w.map_add_le (w.map_add_le e1 hA7) (w.map_sub_le (w.map_sub_le haAux6 e2)
    (w.map_sub_le (w.map_add_le e3 haLower2) (w.map_add_le (w.map_add_le hEstimate12 ha4) haBound5)))


theorem uncontrolled_nu_symbol_sq_lt_radius {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) (hn : ArithmeticCore.DiophantineExamples.o153732 D w u <
        ArithmeticCore.DiophantineExamples.f670928 D w u) (hN : ¬ LocalConfiguration D w u)
    (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u) (h2' : w (u 2) < n746359 w u)
    (hTLe : w (u 3) < n746359 w u) (hFourK : w (u 0 + u 1) = pairMaxRatio w u * n746359 w u)
    (hDataZ : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u =
        ArithmeticCore.DiophantineExamples.localValuationBound D w δ u) (hR :
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    nu2 w u (h ^ 2 * halfSymbol D δ B h ^ 2 / (1 + h) ^ 2 / u 0) < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hPair2 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hNz : n746359 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 hu0
  have hm : max (w (u 2)) (w (u 3)) < n746359 w u := max_lt h2' hTLe
  have hsN : pairMaxRatio w u * n746359 w u = max (w (u 2)) (w (u 3)) := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [h0, h1, max_self, min_eq_right hm.le, div_mul_cancel₀ _ hNz]
  have hHtBound : w h = pairMaxRatio w u := by
    rw [hH, map_div₀, Valuation.map_neg, hFourK, h1, mul_div_cancel_right₀ _ hNz]
  have hhNonneg2 : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 hPair2) hu1
  have hs1 : w h < 1 := by
    rw [hHtBound]
    by_contra hc
    have := mul_le_mul' (not_lt.1 hc) (le_refl (n746359 w u))
    rw [one_mul, hsN] at this
    exact absurd hm (not_lt.2 this)
  have hOneAddEq : w (1 + h) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rw [map_one]; exact hs1), map_one]
  have hBLe : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, div_sub_one hu3]
    congr 1
    linear_combination -hsum
  have hB1 : w (B - 1) = max (w B) 1 := by
    have hPowBound : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
    apply mul_right_cancel₀ hPowBound
    rw [hBLe, map_div₀, div_mul_cancel₀ _ hPowBound, hFourK, hsN, ← max_mul_mul_right, one_mul, hB,
      map_div₀, Valuation.map_neg, div_mul_cancel₀ _ hPowBound]
  have hSizeBound3 : h = (B - 1) * U⁻¹ := by
    rw [hBLe, hH, hU, inv_div]
    field_simp
  have hJ3 : w (halfSymbol D δ B h) ≤ max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) := by
    have := half_symbol_ratio_change_le D w δ hA (u 1) (u 2) (u 3) hu1 hu2 hu3 (hu.off 2 3 (by decide))
      (by rw [← hB]; exact hB1)
    rw [hSizeBound3, hB, hU]
    exact this
  rw [hDataZ]
  have hZero : ArithmeticCore.DiophantineExamples.localValuationBound D w δ u ≠ 0 := hDataZ ▸ hR
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u =
      ArithmeticCore.DiophantineExamples.normalizedRankWeight D w δ u := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    simp only [hN, h0, ↓reduceIte]
  have hzJ : (ArithmeticCore.DiophantineExamples.normalizedRankWeight D w δ u ^ 2) ^ 7 ≤
      ArithmeticCore.DiophantineExamples.localValuationBound D w δ u := by
    rw [← pow_mul, ← hjs]
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hLt : (ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u) ^ 7 ≤
      ArithmeticCore.DiophantineExamples.localValuationBound D w δ u := by
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hs0 : pairMaxRatio w u ≠ 0 := by
    rw [← hHtBound]
    exact (Valuation.ne_zero_iff w).2 hhNonneg2
  have hz2 : (w h ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2) ^ 7 ≤
      ArithmeticCore.DiophantineExamples.localValuationBound D w δ u := by
    have e : (w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 / pairMaxRatio w u ^ 5 =
        w h ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 := by
      rw [hFourK, mul_div_cancel_right₀ _ hNz, hHtBound,
        show pairMaxRatio w u ^ 7 = pairMaxRatio w u ^ 2 * pairMaxRatio w u ^ 5 by rw [← pow_add],
        mul_right_comm (pairMaxRatio w u ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 5 hs0)]
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    rw [e]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hUnit : nu2 w u (h ^ 2 * halfSymbol D δ B h ^ 2 / (1 + h) ^ 2 / u 0) =
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (halfSymbol D δ B h) ^ 2) ^ 7) ^ 7 := by
    unfold nu2
    rw [Fin.prod_univ_four]
    congr 1
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 * (h ^ 2 * halfSymbol D δ B h ^ 2 / (1 + h) ^ 2 / u 0) ^ 7 / u 0 =
      (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * halfSymbol D δ B h ^ 2 / (1 + h) ^ 2) ^ 7 by ring,
      map_mul]
    congr 1
    simp only [map_pow, map_div₀, map_mul, hOneAddEq, one_pow, div_one]
  rw [hUnit]
  have hle : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (halfSymbol D δ B h) ^ 2) ^ 7) ^ 7 ≤
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
        (w h ^ 2 * max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
        (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ^ 2) ^ 7) ^ 7 :=
    pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' hJ3 2)) 7)) 7
  refine lt_of_le_of_lt hle ?_
  have key : ∀ z : F, w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w z ^ 2) ^ 7 =
      w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * z ^ 2) ^ 7) := by
    intro z
    simp only [map_mul, map_pow]
  have hIndexJ : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 2) ^ 7) ^ 7 <
          ArithmeticCore.DiophantineExamples.localValuationBound D w δ u := by
    rw [key]
    refine seventh_pow_lt_of_contraction _ (ArithmeticCore.DiophantineExamples.normalizedRankWeight D w δ u ^ 2)
        (w h ^ 14) _ (le_of_eq ?_)
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hzJ hZero
    have hk : ArithmeticCore.DiophantineExamples.normalizedRankWeight D w δ u =
        w (u 0 * u 1 * u 2 * u 3 * halfSymbol D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) := by
      unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight
      rw [Fin.prod_univ_four, map_div₀ w _ (u 0 ^ 4), map_pow w (u 0), h0]
    rw [hk, show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 *
        (h ^ 2 * halfSymbol D δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 =
        h ^ 14 * (u 0 * u 1 * u 2 * u 3 * halfSymbol D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by
      ring]
    simp only [map_mul, map_pow]
  have h13 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (logDeriv2 D (u 1 / u 3)) ^ 2) ^ 7) ^ 7 < ArithmeticCore.DiophantineExamples.localValuationBound D w δ u := by
    rw [key]
    have hp : ArithmeticCore.DiophantineExamples.pp D w u 1 3 = w (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold ArithmeticCore.DiophantineExamples.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpe : ArithmeticCore.DiophantineExamples.pp D w u 1 3 ≤ ArithmeticCore.DiophantineExamples.f670928 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have hPow20 : w (u 2 / u 0) ≤ 1 := valuation_div_le_one5 w _ _ hu0 (by rw [h0]; exact h2'.le)
    refine seventh_pow_lt_of_contraction _ (w h ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2) (w h ^ 12) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hz2 hZero
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * logDeriv2 D (u 1 / u 3) ^ 2) ^ 7 =
        (u 2 / u 0) ^ 2 * h ^ 12 * (h ^ 2 * (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2) by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp]
    calc w (u 2 / u 0) ^ 2 * w h ^ 12 * (w h ^ 2 * ArithmeticCore.DiophantineExamples.pp D w u 1 3 ^ 2)
        ≤ 1 * w h ^ 12 * (w h ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2) :=
          mul_le_mul' (mul_le_mul' (pow_le_one₀ zero_le hPow20) le_rfl)
            (mul_le_mul' le_rfl (pow_le_pow_left' hpe 2))
      _ = w h ^ 12 * (w h ^ 2 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2) := by rw [one_mul]
  have h23 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (logDeriv2 D (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < ArithmeticCore.DiophantineExamples.localValuationBound D w δ u := by
    rw [key]
    have hp : ArithmeticCore.DiophantineExamples.pp D w u 2 3 = w (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold ArithmeticCore.DiophantineExamples.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpn : ArithmeticCore.DiophantineExamples.pp D w u 2 3 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u := le_max_right _ _
    have hAux2 : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self hNz]
    refine seventh_pow_lt_of_contraction _ (ArithmeticCore.DiophantineExamples.f670928 D w u *
        ArithmeticCore.DiophantineExamples.o153732 D w u) (w h ^ 14) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hLt hZero
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * logDeriv2 D (u 2 / u 3) ^ 2) ^ 7 =
        (u 1 / u 0) ^ 2 * h ^ 14 * (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp, hAux2, one_pow, one_mul]
    exact mul_le_mul' le_rfl (by rw [sq]; exact mul_le_mul' (hpn.trans hn.le) hpn)
  rcases max_choice (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) with e | e
  · rw [e]
    exact hIndexJ
  · rcases max_choice (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))) with e' | e'
    · rw [e, e']
      exact h13
    · rw [e, e']
      exact h23

theorem block_vector_neg_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) : logDeriv2 D (-x / y) = logDeriv2 D (x / y) := by
  unfold logDeriv2
  rw [neg_div, map_neg, neg_div_neg_eq]

theorem div_le_one_of_le3 (x y : Γ) (h : x ≤ y) : x / y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (div_le_one₀ (zero_lt_iff.2 hy)).2 h

theorem valuation_scaled_product_le_sq {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (m : Γ) (hc : w c ≤ 1)
    (hx : w x ≤ m) (hy : w y ≤ m) : w (c * (x * y)) ≤ m ^ 2 := by
  rw [map_mul, map_mul]
  calc w c * (w x * w y) ≤ 1 * (m * m) := mul_le_mul' hc (mul_le_mul' hx hy)
    _ = m ^ 2 := by rw [one_mul, sq]

theorem uncontrolled_nu_correction_lt_radius {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : QuadraticCorrectionBounds w δ q) (hn : ArithmeticCore.DiophantineExamples.o153732 D w u <
        ArithmeticCore.DiophantineExamples.f670928 D w u) (hN : ¬ LocalConfiguration D w u)
    (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u) (h2' : w (u 2) < n746359 w u)
    (hTLe : w (u 3) < n746359 w u) (hFourK : w (u 0 + u 1) = pairMaxRatio w u * n746359 w u)
    (hDataZ : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u =
        ArithmeticCore.DiophantineExamples.localValuationBound D w δ u) (hR :
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    nu2 w u ((h ^ 2 * (quadraticSymbol D δ q B h - halfSymbol D δ B h ^ 2) + h * logDeriv2 D B * (logDeriv2 D h - logDeriv2 D B))
      / (1 + h) ^ 2 / u 0) < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
  have hNonzero := hu.ne
  have hu0 := hNonzero 0
  have hu1 := hNonzero 1
  have hu2 := hNonzero 2
  have hu3 := hNonzero 3
  have hnA : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (hNonzero 0)
  have hTupleSizePos : 0 < n746359 w u := zero_lt_iff.2 hnA
  have hhNonneg2 : h ≠ 0 := by
    rw [hH]; exact div_ne_zero (neg_ne_zero.2 (hu.off 0 1 (by decide))) (hNonzero 1)
  have hB0 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 (hNonzero 2)) (hNonzero 3)
  have hw01 : w (u 0 * u 1) = n746359 w u ^ 2 := by rw [map_mul, h0, h1, sq]
  have hs : w h ≤ 1 := by
    rw [hH, map_div₀, Valuation.map_neg]
    exact div_le_one_of_le3 _ _ ((w.map_add _ _).trans (max_le (h0.trans h1.symm).le le_rfl))
  have hOneAddEq : w (1 + h) = 1 := by
    have e : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, h0, h1, div_self hnA]
  have hDEstimate : w (h * logDeriv2 D h) = w (logDeriv2 D (u 0 / u 1)) := by
    have hFactorEq2 : h * logDeriv2 D h = D h := by unfold logDeriv2; field_simp
    have hq : u 0 / u 1 ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 1)
    have hCoeffEq7 : logDeriv2 D (u 0 / u 1) * (u 0 / u 1) = D (u 0 / u 1) := by unfold logDeriv2; field_simp
    have hIdentity5 : D h = -(logDeriv2 D (u 0 / u 1) * (u 0 / u 1)) := by
      have e1 : h = -(u 0 / u 1) - 1 := by rw [hH]; field_simp; ring
      rw [hCoeffEq7, e1, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    rw [hFactorEq2, hIdentity5, Valuation.map_neg, map_mul, map_div₀ w (u 0), h0, h1, div_self hnA, mul_one]
  have hbBound : w (logDeriv2 D B) = w (logDeriv2 D (u 2 / u 3)) := by rw [hB, block_vector_neg_div]
  have hQLe : w (q B / B ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow]; exact div_le_one_of_le3 _ _ (hF.bound B)
  have hSumLeHalf : w (q h / h ^ 2 * h ^ 2) ≤ 1 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hhNonneg2)]
    exact (hF.bound h).trans (pow_le_one' hs 2)
  have hCancel3 : h ^ 2 * (quadraticSymbol D δ q B h - halfSymbol D δ B h ^ 2) + h * logDeriv2 D B * (logDeriv2 D h - logDeriv2 D B) =
      q B / B ^ 2 * ((h * logDeriv2 D h) * (h * logDeriv2 D h)) + (q h / h ^ 2 * h ^ 2) * (logDeriv2 D B * logDeriv2 D B)
      + h * ((h * logDeriv2 D h) * logDeriv2 D B) + 1 * ((h * logDeriv2 D h) * logDeriv2 D B)
      - h * (logDeriv2 D B * logDeriv2 D B) := by
    unfold quadraticSymbol; ring
  have hwAux2 : w ((h ^ 2 * (quadraticSymbol D δ q B h - halfSymbol D δ B h ^ 2) + h * logDeriv2 D B * (logDeriv2 D h - logDeriv2 D B))
      / (1 + h) ^ 2) ≤ max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 2 / u 3))) ^ 2 := by
    rw [map_div₀, map_pow, hOneAddEq, one_pow, div_one, hCancel3]
    have hx : w (h * logDeriv2 D h) ≤ max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 2 / u 3))) := by
      rw [hDEstimate]; exact le_max_left _ _
    have hy : w (logDeriv2 D B) ≤ max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 2 / u 3))) := by
      rw [hbBound]; exact le_max_right _ _
    refine w.map_sub_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
    · exact valuation_scaled_product_le_sq w _ _ _ _ hQLe hx hx
    · exact valuation_scaled_product_le_sq w _ _ _ _ hSumLeHalf hy hy
    · exact valuation_scaled_product_le_sq w _ _ _ _ hs hx hy
    · exact valuation_scaled_product_le_sq w _ _ _ _ (by rw [map_one]) hx hy
    · exact valuation_scaled_product_le_sq w _ _ _ _ hs hy hy
  generalize (h ^ 2 * (quadraticSymbol D δ q B h - halfSymbol D δ B h ^ 2) + h * logDeriv2 D B * (logDeriv2 D h - logDeriv2 D B))
      / (1 + h) ^ 2 = X at hwAux2 ⊢
  have secondStandardForm : (∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0 =
      (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (u 1 / u 0) ^ 4 * X ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hρ : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self hnA]
  have hc : w (u 2 * u 3 / (u 0 * u 1)) ≤ 1 := by
    rw [map_div₀]
    refine div_le_one_of_le3 _ _ ?_
    rw [map_mul, map_mul, h0, h1]
    exact mul_le_mul' h2'.le hTLe.le
  have hpp01Aux : ArithmeticCore.DiophantineExamples.pp D w u 0 1 = w (logDeriv2 D (u 0 / u 1)) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [← hw01, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have hpp23Aux : ArithmeticCore.DiophantineExamples.pp D w u 2 3 =
      w (u 2 * u 3 / (u 0 * u 1)) * w (logDeriv2 D (u 2 / u 3)) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [← hw01, ← map_div₀, ← map_pow, ← map_mul]
    congr 1
    ring
  have hY : w ((∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0) ≤ ArithmeticCore.DiophantineExamples.o153732 D w u ^ 2 := by
    rw [secondStandardForm, map_mul, map_mul, map_pow, map_pow, map_pow, hρ, one_pow, mul_one]
    have hPp01LeMax : ArithmeticCore.DiophantineExamples.pp D w u 0 1 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u :=
        le_max_left _ _
    have hPp23LeMax : ArithmeticCore.DiophantineExamples.pp D w u 2 3 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u :=
        le_max_right _ _
    refine (mul_le_mul' le_rfl (pow_le_pow_left' hwAux2 7)).trans ?_
    rcases le_total (w (logDeriv2 D (u 2 / u 3))) (w (logDeriv2 D (u 0 / u 1))) with hab | hab
    · rw [max_eq_left hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (logDeriv2 D (u 0 / u 1)) ^ 2) ^ 7
          ≤ 1 * (w (logDeriv2 D (u 0 / u 1)) ^ 7) ^ 2 := by
            refine mul_le_mul' (pow_le_one' hc 2) (le_of_eq ?_)
            rw [← pow_mul, ← pow_mul]
        _ ≤ ArithmeticCore.DiophantineExamples.o153732 D w u ^ 2 := by
            rw [one_mul, ← hpp01Aux]; exact pow_le_pow_left' hPp01LeMax 2
    · rw [max_eq_right hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (logDeriv2 D (u 2 / u 3)) ^ 2) ^ 7
          = ArithmeticCore.DiophantineExamples.pp D w u 2 3 ^ 2 := by
            rw [hpp23Aux, mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ ArithmeticCore.DiophantineExamples.o153732 D w u ^ 2 := pow_le_pow_left' hPp23LeMax 2
  have hz : (ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u) ^ 7 ≤
      ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
    rw [hDataZ]; unfold ArithmeticCore.DiophantineExamples.localValuationBound; exact le_trans (le_max_left _ _) (le_max_left _ _)
  unfold nu2
  refine lt_of_le_of_lt (pow_le_pow_left' hY 7) ?_
  rcases eq_or_ne (ArithmeticCore.DiophantineExamples.o153732 D w u) 0 with hnNonneg | hnNonneg
  · rw [hnNonneg]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact zero_lt_iff.2 hR
  · have hlt : ArithmeticCore.DiophantineExamples.o153732 D w u ^ 2 < ArithmeticCore.DiophantineExamples.f670928 D w u *
      ArithmeticCore.DiophantineExamples.o153732 D w u := by
      rw [sq]; exact mul_lt_mul_of_pos_right hn (zero_lt_iff.2 hnNonneg)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hz

theorem half_symbol_neg_left_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (halfSymbol D δ (-x) y) ≤ max (w (halfSymbol D δ x y)) (w (logDeriv2 D y)) := by
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, -, -⟩ := half_symbol_identities_and_bounds D w δ hA
  have e1 := c1 (-1) x y (by norm_num) hx hy
  have e2 : w (halfSymbol D δ (-1) y) ≤ w (logDeriv2 D y) := by
    rw [c2 (-1) y, Valuation.map_neg]
    exact (finiteness_branch_of_auxiliary_results y).2
  rw [neg_one_mul] at e1
  have e : halfSymbol D δ (-x) y =
      (halfSymbol D δ (-x) y - halfSymbol D δ (-1) y - halfSymbol D δ x y) + halfSymbol D δ (-1) y + halfSymbol D δ x y := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact e1.trans (le_max_right _ _)
  · exact e2.trans (le_max_right _ _)
  · exact le_max_left _ _

theorem block_vector_neg_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem uncontrolled_size_max_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (h2' : w (u 2) < n746359 w u) (hTLe : w (u 3) < n746359 w u) (hFourK : w (u 0 + u 1) = pairMaxRatio w u * n746359 w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (halfSymbol D δ B (1 + h))) (w (logDeriv2 D B)))) ≤
      max (max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3))) (w (logDeriv2 D (u 1 / u 3))))
        (max (w (logDeriv2 D (u 2 / u 3))) (w (logDeriv2 D (u 0 / u 1)))) := by
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels, widthFactor⟩ := half_symbol_identities_and_bounds D w δ hA
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have hFirstBound4 := hu.ne 2
  have sampleDegrees := hu.ne 3
  have hPair01_2 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hPair23_3 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hNBound : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have hm : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
    rw [hFourK, ArithmeticCore.ValuationComplexes.pairMaxRatio, h0, h1, max_self, min_eq_right (max_le h2'.le hTLe.le),
      div_mul_cancel₀ _ hNBound]
  have eB : B = -(u 2 / u 3) := by rw [hB, neg_div]
  have coordValue : U = -(u 1 / u 3) := by rw [hU, neg_div]
  have hLogHouseBound : B ≠ 0 := by rw [eB]; exact neg_ne_zero.2 (div_ne_zero hFirstBound4 sampleDegrees)
  have hRatio13Ne : u 1 / u 3 ≠ 0 := div_ne_zero n1 sampleDegrees
  have hRatio23Ne : u 2 / u 3 ≠ 0 := div_ne_zero hFirstBound4 sampleDegrees
  have beta2 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hPair01_2) n1
  have hHIdentity : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have hOneAddHNe : 1 + h ≠ 0 := by rw [hHIdentity]; exact neg_ne_zero.2 (div_ne_zero n0 n1)
  have hOneAddHUnit : w (1 + h) = 1 := by
    rw [hHIdentity, Valuation.map_neg, map_div₀, h0, h1, div_self hNBound]
  have pointFiltration : w h ≤ 1 := by
    have e : h = (1 + h) - 1 := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (le_of_eq hOneAddHUnit) (le_of_eq (map_one w)))
  have hBlockBVal : w (logDeriv2 D B) = w (logDeriv2 D (u 2 / u 3)) := by rw [eB, block_vector_neg_invariant]
  have errorTerm16 : w (logDeriv2 D U) = w (logDeriv2 D (u 1 / u 3)) := by rw [coordValue, block_vector_neg_invariant]
  have hBlockUnitZero : logDeriv2 D (-1 : F) = 0 := by unfold logDeriv2; simp
  have jx : w (halfSymbol D δ (u 1 / u 3) B) ≤
      max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3))) (w (logDeriv2 D (u 1 / u 3))) := by
    rw [c2 (u 1 / u 3) B, Valuation.map_neg, eB]
    have := half_symbol_neg_left_le D w δ hA (u 2 / u 3) (u 1 / u 3) hRatio23Ne hRatio13Ne
    rwa [c2 (u 2 / u 3), Valuation.map_neg] at this
  have hBSubOne : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, eq_div_iff sampleDegrees, sub_mul, div_mul_cancel₀ _ sampleDegrees]
    linear_combination -hsum
  have hBNeOne : B ≠ 1 := by
    intro e
    have e' : B - 1 = 0 := by rw [e, sub_self]
    rw [hBSubOne] at e'
    exact div_ne_zero hPair01_2 sampleDegrees e'
  have hPowBound : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 sampleDegrees)
  have hmax : max (w B) 1 ≤ w (B - 1) := by
    rw [hBSubOne, map_div₀, hm, eB, Valuation.map_neg, map_div₀]
    refine max_le ((div_le_div_iff_of_pos_right hPowBound).2 (le_max_left _ _)) ?_
    rw [← div_self hPowBound.ne']
    exact (div_le_div_iff_of_pos_right hPowBound).2 (le_max_right _ _)
  have hRankBSubOneLe : w (halfSymbol D δ B (B - 1)) ≤ w (logDeriv2 D B) := by
    have hpos : 0 < w (B - 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (sub_ne_zero.2 hBNeOne))
    have := (widthFactor B hLogHouseBound hBNeOne).trans (mul_le_mul_left hmax _)
    by_contra hc
    exact absurd this (not_le.2 (mul_lt_mul_of_pos_left (not_le.1 hc) hpos))
  have hRankHBLe : w (halfSymbol D δ h B) ≤ max (max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
      (w (logDeriv2 D (u 1 / u 3)))) (w (logDeriv2 D (u 2 / u 3))) := by
    have hHMulRatio : h * (u 1 / u 3) = -(B - 1) := by
      rw [hH, hBSubOne]
      field_simp
    have d1 := c1 h (u 1 / u 3) B beta2 hRatio13Ne hLogHouseBound
    rw [hHMulRatio] at d1
    have a1 : w (halfSymbol D δ (-(B - 1)) B) ≤ w (logDeriv2 D B) := by
      refine (half_symbol_neg_left_le D w δ hA (B - 1) B (sub_ne_zero.2 hBNeOne) hLogHouseBound).trans (max_le ?_ le_rfl)
      rw [c2, Valuation.map_neg]
      exact hRankBSubOneLe
    have e : halfSymbol D δ h B = halfSymbol D δ (-(B - 1)) B - halfSymbol D δ (u 1 / u 3) B -
        (halfSymbol D δ (-(B - 1)) B - halfSymbol D δ h B - halfSymbol D δ (u 1 / u 3) B) := by ring
    rw [e, ← hBlockBVal]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ?_ ?_)) ?_)
    · exact a1.trans (le_max_right _ _)
    · exact jx.trans (le_max_left _ _)
    · exact d1.trans (le_max_right _ _)
  have hRankBOneAddHLe : w (halfSymbol D δ B (1 + h)) ≤ max (max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
      (w (logDeriv2 D (u 1 / u 3)))) (w (logDeriv2 D (u 2 / u 3))) := by
    have d := slotLabels B h hLogHouseBound beta2 hOneAddHNe
    rw [max_eq_left pointFiltration, one_mul, hBlockBVal] at d
    have hScaledRankLe : w (h * halfSymbol D δ B h) ≤ w (halfSymbol D δ h B) := by
      rw [map_mul, c2 B h, Valuation.map_neg]
      exact mul_le_of_le_one_left zero_le pointFiltration
    have e : (1 + h) * halfSymbol D δ B (1 + h) =
        ((1 + h) * halfSymbol D δ B (1 + h) - h * halfSymbol D δ B h) + h * halfSymbol D δ B h := by ring
    calc w (halfSymbol D δ B (1 + h)) = w ((1 + h) * halfSymbol D δ B (1 + h)) := by rw [map_mul, hOneAddHUnit, one_mul]
      _ ≤ _ := by
        rw [e]
        exact (w.map_add _ _).trans (max_le (d.trans (le_max_right _ _))        (hScaledRankLe.trans hRankHBLe))
  have hRank01BLe : w (halfSymbol D δ (u 0 / u 1) B) ≤ max (max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
      (w (logDeriv2 D (u 1 / u 3)))) (w (logDeriv2 D (u 2 / u 3))) := by
    have e : u 0 / u 1 = -(1 + h) := by rw [hHIdentity, neg_neg]
    rw [e]
    refine (half_symbol_neg_left_le D w δ hA (1 + h) B hOneAddHNe hLogHouseBound).trans (max_le ?_ ?_)
    · rw [c2 (1 + h) B, Valuation.map_neg]
      exact hRankBOneAddHLe
    · rw [hBlockBVal]
      exact le_max_right _ _
  have translationUnitProd : w (halfSymbol D δ U B) ≤ max (max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
      (w (logDeriv2 D (u 1 / u 3)))) (w (logDeriv2 D (u 2 / u 3))) := by
    rw [coordValue]
    refine (half_symbol_neg_left_le D w δ hA (u 1 / u 3) B hRatio13Ne hLogHouseBound).trans
      (max_le (jx.trans (le_max_left _ _)) ?_)
    rw [hBlockBVal]
    exact le_max_right _ _
  have hRankNegOneBLe : w (halfSymbol D δ (-1) B) ≤ w (logDeriv2 D (u 2 / u 3)) := by
    rw [c2 (-1) B, Valuation.map_neg, ← hBlockBVal]
    exact (finiteness_branch_of_auxiliary_results B).2
  have up : max (max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3))) (w (logDeriv2 D (u 1 / u 3))))
      (w (logDeriv2 D (u 2 / u 3))) ≤
      max (max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3))) (w (logDeriv2 D (u 1 / u 3))))
        (max (w (logDeriv2 D (u 2 / u 3))) (w (logDeriv2 D (u 0 / u 1)))) :=
    max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
  unfold size
  rw [hBlockBVal, errorTerm16, hBlockUnitZero, map_zero]
  refine max_le (max_le (max_le (translationUnitProd.trans up) (max_le ?_ ?_))
      (max_le (hRank01BLe.trans up) (max_le ?_ ?_)))
    (max_le (max_le (hRankNegOneBLe.trans ?_) (max_le zero_le ?_)) (max_le (hRankBOneAddHLe.trans up) ?_))
  all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem scaled_sq_pow_lt_of_contraction (c x T t R : Γ) (ht : t < 1) (hR : R ≠ 0) (hT : c * x ^ 14 ≤ T)
    (hTR : T ^ 7 ≤ R) : (c * (t * x ^ 2) ^ 7) ^ 7 < R := by
  have e : c * (t * x ^ 2) ^ 7 = t ^ 7 * (c * x ^ 14) := by
    rw [mul_pow, ← pow_mul, mul_left_comm]
  rcases eq_or_ne T 0 with h0 | h0
  · have hc : c * x ^ 14 = 0 := le_antisymm (h0 ▸ hT) zero_le
    rw [e, hc, mul_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hR
  · have hTPos : 0 < T := zero_lt_iff.2 h0
    have hlt : c * (t * x ^ 2) ^ 7 < T := by
      rw [e]
      calc t ^ 7 * (c * x ^ 14) ≤ t ^ 7 * T := mul_le_mul_right hT _
        _ < T := mul_lt_of_lt_one_left hTPos (pow_lt_one₀ zero_le ht (by norm_num))
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hTR

theorem uncontrolled_error_bound_lt_radius {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hn : ArithmeticCore.DiophantineExamples.o153732 D w u <
        ArithmeticCore.DiophantineExamples.f670928 D w u)
    (hN : ¬ LocalConfiguration D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (h2' : w (u 2) < n746359 w u) (hTLe : w (u 3) < n746359 w u) (hFourK : w (u 0 + u 1) = pairMaxRatio w u * n746359 w u)
    (hDataZ : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u =
        ArithmeticCore.DiophantineExamples.localValuationBound D w δ u) (hR :
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (halfSymbol D δ B (1 + h))) (w (logDeriv2 D B)))) ^ 2) ^ 7) ^ 7 <
      ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have hFirstBound4 := hu.ne 2
  have sampleDegrees := hu.ne 3
  have hNBound : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have hNPos : 0 < n746359 w u := zero_lt_iff.2 hNBound
  have hscv : pairMaxRatio w u = max (w (u 2)) (w (u 3)) / n746359 w u := by
    rw [ArithmeticCore.ValuationComplexes.pairMaxRatio, h0, h1, max_self, min_eq_right (max_le h2'.le hTLe.le)]
  have hDegScaleNe : pairMaxRatio w u ≠ 0 := by
    intro e
    rw [e, zero_mul] at hFourK
    exact hu.off 0 1 (by decide) ((Valuation.zero_iff w).1 hFourK)
  have hpe : ∀ i j, ArithmeticCore.DiophantineExamples.pp D w u i j ≤ ArithmeticCore.DiophantineExamples.f670928 D w u := fun i j => by
    unfold ArithmeticCore.DiophantineExamples.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have hpn : ∀ x, x ≤ ArithmeticCore.DiophantineExamples.o153732 D w u → x ≤ ArithmeticCore.DiophantineExamples.f670928 D w u →
      x ^ 2 ≤ ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u := fun x a b => by
    rw [pow_two]
    exact mul_le_mul' b a
  have exists_homogeneous_form : ∀ i, w (u i) ≤ n746359 w u → w (u i / u 0) ≤ 1 := fun i hi => by
    rw [map_div₀, h0, ← div_self hNBound]
    exact (div_le_div_iff_of_pos_right hNPos).2 hi
  have hb := uncontrolled_size_max_le D u hu w δ hA h0 h1 h2' hTLe hFourK U B h hU hB hH
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_mul_right (pow_le_pow_left₀ zero_le
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hb 2) _) 7) _) 7) ?_
  have fin : ∀ X T : Γ, w ((∏ i, u i) ^ 2 / u 0 ^ 8) * X ^ 14 ≤ T →
      T ^ 7 ≤ ArithmeticCore.DiophantineExamples.localValuationBound D w δ u →
      (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * X ^ 2) ^ 7) ^ 7 < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u :=
    fun X T hT hTR => scaled_sq_pow_lt_of_contraction _ X T _ _ h2 hR hT (by rw [hDataZ]; exact hTR)
  have jFactor : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 14 ≤
      ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * halfSymbol D δ (u 1 / u 3) (u 2 / u 3) ^ 14 =
      ((∏ i, u i) * halfSymbol D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by ring)
    simp only [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, hN, h0, ↓reduceIte]
    rw [ArithmeticCore.DiophantineExamples.normalizedRankWeight, ← h0]
    simp only [map_mul, map_pow, map_div₀] at e ⊢
    exact e.le
  have bottomRightBlock : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (logDeriv2 D (u 2 / u 3)) ^ 14 ≤
      ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * logDeriv2 D (u 2 / u 3) ^ 14 =
      (u 1 / u 0) ^ 2 * (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (logDeriv2 D (u 2 / u 3)) ^ 14 =
        w (u 1 / u 0) ^ 2 * ArithmeticCore.DiophantineExamples.pp D w u 2 3 ^ 2 := by
      rw [ArithmeticCore.DiophantineExamples.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    rw [e2, map_div₀, h0, h1, div_self hNBound, one_pow, one_mul]
    exact hpn _ (le_max_right _ _) (hpe 2 3)
  have offDiagBlock : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (logDeriv2 D (u 0 / u 1)) ^ 14 ≤
      ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * logDeriv2 D (u 0 / u 1) ^ 14 =
      (u 2 / u 0 * (u 3 / u 0)) ^ 2 * (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (logDeriv2 D (u 0 / u 1)) ^ 14 =
        w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * ArithmeticCore.DiophantineExamples.pp D w u 0 1 ^ 2 := by
      rw [ArithmeticCore.DiophantineExamples.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have hq : w (u 2 / u 0 * (u 3 / u 0)) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' (exists_homogeneous_form 2 h2'.le) (exists_homogeneous_form 3 hTLe.le)
    rw [e2]
    calc w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * ArithmeticCore.DiophantineExamples.pp D w u 0 1 ^ 2
        ≤ 1 * ArithmeticCore.DiophantineExamples.pp D w u 0 1 ^ 2 := mul_le_mul_left (pow_le_one₀ zero_le hq) _
      _ = ArithmeticCore.DiophantineExamples.pp D w u 0 1 ^ 2 := one_mul _
      _ ≤ _ := hpn _ (le_max_left _ _) (hpe 0 1)
  have topRightBlock : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (logDeriv2 D (u 1 / u 3)) ^ 14 ≤
      (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * logDeriv2 D (u 1 / u 3) ^ 14 =
      (u 2 / u 0) ^ 2 * (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (logDeriv2 D (u 1 / u 3)) ^ 14 =
        w (u 2 / u 0) ^ 2 * ArithmeticCore.DiophantineExamples.pp D w u 1 3 ^ 2 := by
      rw [ArithmeticCore.DiophantineExamples.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have hRatio20LeScale : w (u 2 / u 0) ≤ pairMaxRatio w u := by
      rw [map_div₀, h0, hscv]
      exact (div_le_div_iff_of_pos_right hNPos).2 (le_max_left _ _)
    rw [e2, mul_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hRatio20LeScale 2) (pow_le_pow_left₀ zero_le (hpe 1 3) 2)
  have J_mem2 : (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 2) ^ 7 ≤
      ArithmeticCore.DiophantineExamples.localValuationBound D w δ u := by
    rw [← pow_mul]
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    exact le_max_of_le_right (le_max_right _ _)
  have extAux : (ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732
      D w u) ^ 7 ≤ ArithmeticCore.DiophantineExamples.localValuationBound D w δ u := by
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    exact le_max_of_le_left (le_max_left _ _)
  have hScaleBound42 : ((pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 2) ^ 7 ≤
      ArithmeticCore.DiophantineExamples.localValuationBound D w δ u := by
    have e : (w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 / pairMaxRatio w u ^ 5 =
        (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.f670928 D w u) ^ 2 := by
      rw [hFourK, mul_div_cancel_right₀ _ hNBound, div_eq_iff (pow_ne_zero 5 hDegScaleNe), mul_pow,
        mul_right_comm, ← pow_add]
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    rw [← e]
    exact le_max_of_le_left (le_max_right _ _)
  rcases max_choice (max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3))) (w (logDeriv2 D (u 1 / u 3))))
      (max (w (logDeriv2 D (u 2 / u 3))) (w (logDeriv2 D (u 0 / u 1)))) with e | e <;> rw [e]
  · rcases max_choice (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3))) (w (logDeriv2 D (u 1 / u 3))) with e' | e' <;>
      rw [e']
    · exact fin _ _ jFactor J_mem2
    · exact fin _ _ topRightBlock hScaleBound42
  · rcases max_choice (w (logDeriv2 D (u 2 / u 3))) (w (logDeriv2 D (u 0 / u 1))) with e' | e' <;> rw [e']
    · exact fin _ _ bottomRightBlock extAux
    · exact fin _ _ offDiagBlock extAux

theorem nu_div_first_coord (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    nu2 w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold nu2
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem nu_sum_div_first_lt (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : nu2 w u (X / u 0) < R) (hY : nu2 w u (Y / u 0) < R) : nu2 w u ((X + Y) / u 0) < R := by
  rw [nu_div_first_coord] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem nu_div_first_lt_of_valuation_le (w : Valuation F Γ) (u : Fin 4 → F) (X : F) (x R : Γ) (hX : w X ≤ x)
    (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) : nu2 w u (X / u 0) < R := by
  rw [nu_div_first_coord]
  exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7) hx

theorem nu_lt_of_three_terms_and_error (w : Valuation F Γ) (u : Fin 4 → F) (Δ a X J : F) (x R : Γ)
    (ha : nu2 w u (a / u 0) < R) (hX : nu2 w u (X / u 0) < R) (hIndexJ : nu2 w u (J / u 0) < R)
    (hE : w (Δ - a - X - J) ≤ x) (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) :
    nu2 w u (Δ / u 0) < R := by
  have e : Δ = ((a + X) + J) + (Δ - a - X - J) := by ring
  rw [e]
  exact nu_sum_div_first_lt w u _ _ R (nu_sum_div_first_lt w u _ _ R (nu_sum_div_first_lt w u _ _ R ha hX) hIndexJ)
    (nu_div_first_lt_of_valuation_le w u _ x R hE hx)

theorem attainment_one_of_small_swap_diff {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q)
        (hN : AdmissibleValueEstimates) (hS : RadiusProperties)
    (hr : IsActiveIndex D w δ q u 0) (H0 H1 : F) (hPair2 : w (u 0) = w (u 1))
    (hENonneg : IsAdmissibleAuxiliaryValue D w δ q u (H0 / u 0)) (hEBound : IsAdmissibleAuxiliaryValue D w δ q (u ∘ swap 0 1) (H1 / u 1))
    (hlt : nu2 w u ((H1 - H0) / u 0) < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) : IsActiveIndex D w δ q u 1 := by
  have hRBound : nu2 w u (H0 / u 0) = ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u :=
    nu_eq_radius_of_attaining_index D u hu w δ q h2 hA hF hN hS 0 hr (Equiv.refl _) (H0 / u 0) rfl hENonneg
  have hneg : nu2 w u (H0 / u 0 - H1 / u 0) = nu2 w u ((H1 - H0) / u 0) := by
    rw [show H0 / u 0 - H1 / u 0 = -((H1 - H0) / u 0) by ring]
    unfold nu2
    rw [Odd.neg_pow ⟨3, by norm_num⟩, mul_neg, neg_div, Valuation.map_neg]
  have hR1 := hNuComm w u (H0 / u 0) (H1 / u 0) (by rw [hneg, hRBound]; exact hlt)
  refine ⟨swap 0 1, H1 / u 1, by simp, hEBound, ?_⟩
  rw [nu_perm, ← hRBound, ← hR1]
  unfold nu2
  simp only [swap_apply_left, map_div₀, map_mul, map_pow, hPair2]

end radius_attainment_zero_to_one

theorem radius_attainment_zero_to_one : AttainmentTransfer := by
  intro hLoc K F _ _ _ _ _ D u hu w δ q h2 hA hF hn h0 hr
  obtain ⟨⟨-, hL, -, -⟩, hS, -, hNLe, -, -⟩ := hLoc
  have hS' := hS K F D u hu w δ q h2 hA hF
  have hR := hS'.1
  have hDataZ := hS'.2.2 hn
  have hPair2 := radius_attainment_zero_to_one.first_pair_sum_lt_max_of_gap D u hu w hn h0
  obtain ⟨h1, hc⟩ := radius_attainment_zero_to_one.first_pair_admissible_cases D u hu w hn h0 hPair2 δ q
  have he : w (u 0) = w (u 1) := h0.trans h1.symm
  rcases hc with ⟨hN, -, hENonneg, hEBound⟩ | ⟨hN, h2', hTLe, hFourK, hENonneg, hEBound⟩
  · refine radius_attainment_zero_to_one.attainment_one_of_small_swap_diff D u hu w δ q h2 hA hF hNLe hS hr _ _ he hENonneg hEBound ?_
    exact radius_attainment_zero_to_one.nu_lt_of_three_terms_and_error w u _ _ _ _ _ _
      (radius_attainment_zero_to_one.nu_block_vector_sq_lt_radius D u w δ hn h0 hDataZ hR)
      (radius_attainment_zero_to_one.controlled_nu_correction_lt_radius D u hu w δ q hF hN h0 h1 hDataZ hR _ _ _ rfl rfl rfl)
      (radius_attainment_zero_to_one.controlled_nu_symbol_sq_lt_radius D u hu w δ hA hN h0 h1 hDataZ hR _ _ _ rfl rfl rfl)
      (radius_attainment_zero_to_one.controlled_swap_error_le D u hu w δ q h2 hA hF hL hN h0 h1 _ _ _ rfl rfl rfl)
      (radius_attainment_zero_to_one.controlled_error_bound_lt_radius D u hu w δ h2 hA hN h0 h1 hDataZ hR _ _ _ rfl rfl rfl)
  · refine radius_attainment_zero_to_one.attainment_one_of_small_swap_diff D u hu w δ q h2 hA hF hNLe hS hr _ _ he hENonneg hEBound ?_
    exact radius_attainment_zero_to_one.nu_lt_of_three_terms_and_error w u _ _ _ _ _ _
      (radius_attainment_zero_to_one.nu_block_vector_sq_lt_radius D u w δ hn h0 hDataZ hR)
      (radius_attainment_zero_to_one.uncontrolled_nu_correction_lt_radius D u hu w δ q hF hn hN h0 h1 h2' hTLe
          hFourK hDataZ hR _ _ _ rfl rfl rfl)
      (radius_attainment_zero_to_one.uncontrolled_nu_symbol_sq_lt_radius D u hu w δ hA hn hN h0 h1 h2' hTLe
          hFourK hDataZ hR _ _ _ rfl rfl rfl)
      (radius_attainment_zero_to_one.uncontrolled_swap_error_le D u hu w δ q h2 hA hF hL h0 h1 hPair2 _ _ _ rfl rfl rfl)
      (radius_attainment_zero_to_one.uncontrolled_error_bound_lt_radius D u hu w δ h2 hA hn hN h0 h1 h2' hTLe
          hFourK hDataZ hR _ _ _ rfl rfl rfl)

end ArithmeticCore.DiophantineExamples
