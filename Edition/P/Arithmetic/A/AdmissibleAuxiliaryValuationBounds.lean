/- Reading edition
Combines valuation inequalities, coordinate permutations and separate approximation cases
to reduce the admissible auxiliary estimates to bounded annihilating polynomials and a
symmetric valuation hypothesis.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace admissible_estimates_reduction

theorem valuation_le_coord_max2 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ n746359 w u := by
  unfold n746359
  exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem exists_coordinate_eq_sup3 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = n746359 w u := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, by unfold n746359; exact h.symm⟩

theorem coord_max_comp_perm6 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · unfold n746359
    exact Finset.sup_le fun i _ => valuation_le_coord_max2 w u (σ i)
  · conv_lhs => unfold n746359
    refine Finset.sup_le fun i _ => ?_
    have := valuation_le_coord_max2 w (u ∘ σ) (σ.symm i)
    simpa using this

theorem exists_two_max_coords_avoiding {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (k : Fin 4)
    (hk : w (u k) < n746359 w u) :
    ∃ a b, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ w (u a) = n746359 w u ∧ w (u b) = n746359 w u := by
  obtain ⟨a, ha⟩ := exists_coordinate_eq_sup3 w u
  have hak : a ≠ k := by rintro rfl; exact absurd ha (ne_of_lt hk)
  by_contra hno
  have hlt : ∀ b ∈ Finset.univ.erase a, w (u b) < n746359 w u := by
    intro b hb
    refine lt_of_le_of_ne (valuation_le_coord_max2 w u b) fun hb' => hno ⟨a, b, (Finset.ne_of_mem_erase hb).symm,
      hak, fun hbAux3 => ?_, ha, hb'⟩
    subst hbAux3
    exact absurd hb' (ne_of_lt hk)
  have hNonzero : n746359 w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hk)
  have hs := Valuation.map_sum_lt w hNonzero hlt
  have heq : u a = -∑ b ∈ Finset.univ.erase a, u b := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have h' := ha
  rw [heq, Valuation.map_neg] at h'
  rw [h'] at hs
  exact lt_irrefl _ hs

theorem exists_perm_of_three_distinct : ∀ k a b : Fin 4, a ≠ b → a ≠ k → b ≠ k →
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 2 = a ∧ σ 3 = b := by
  decide

theorem admissibility_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k : Fin 4) :
    ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E := by
  by_cases hN : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ LocalConfiguration D w (u ∘ σ)
  · obtain ⟨σ, hσ, hn⟩ := hN
    exact ⟨σ, _, hσ, Or.inl ⟨hn, rfl⟩⟩
  push Not at hN
  have hFine : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → ∀ i, ¬ LocalConfiguration D w (permutePairing i (u ∘ σ)) := by
    intro σ hσ i
    have h0 : ((Equiv.swap 1 i.succ).trans σ) 0 = k := by
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
    exact hN _ h0
  by_cases hk : w (u k) = n746359 w u
  · refine ⟨Equiv.swap 0 k, _, by simp, Or.inr ⟨hFine _ (by simp), Or.inl ⟨?_, rfl⟩⟩⟩
    simp [coord_max_comp_perm6, hk]
  · have hlt : w (u k) < n746359 w u := lt_of_le_of_ne (valuation_le_coord_max2 w u k) hk
    obtain ⟨a, b, hab, hak, hbAux3, ha, hb⟩ := exists_two_max_coords_avoiding w u hsum k hlt
    obtain ⟨σ, h0, h2, h3⟩ := exists_perm_of_three_distinct k a b hab hak hbAux3
    refine ⟨σ, _, h0, Or.inr ⟨hFine σ h0, Or.inr ⟨?_, ?_, ?_, rfl⟩⟩⟩ <;>
      simp [coord_max_comp_perm6, h0, h2, h3, ha, hb, hlt]

theorem reduction_of_admissible_value_bound (h : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q =>
    ∀ E, IsAdmissibleAuxiliaryValue D w δ q u E →
    nu2 w u E ≤ pairingGrowth D w δ u ∧ ∀ (σ : Equiv.Perm (Fin 4)) E', σ 0 = 0 → IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E' →
      nu2 w u (E - E') ≤ w 2 ^ 49 * pairingGrowth D w δ u) : AdmissibleEstimatesReduction := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr
  exact ⟨fun k => admissibility_comp_perm D w δ q u hu.eq k, h hA hS K F D u hu w δ q h2 hap hfr⟩

theorem matched_basic_comp_perm7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) :
    NondegenerateSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem fine_coordinates_zero {F : Type} (u : Fin 4 → F) : permutePairing 0 u = u := by
  unfold permutePairing
  simp

theorem pp_comp_perm3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [coord_max_comp_perm6]
  rfl

theorem pair_max_comp_perm4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  apply le_antisymm
  · unfold ArithmeticCore.DiophantineExamples.f670928
    refine Finset.sup_le fun c _ => ?_
    rw [pp_comp_perm3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · unfold ArithmeticCore.DiophantineExamples.f670928
    refine Finset.sup_le fun c _ => ?_
    have e : pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
      rw [pp_comp_perm3]
      simp only [Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem product_compatibility_fine_coordinates {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (h : LocalConfiguration D w u) : HasSubmaximalPairing D w u :=
  ⟨0, by rw [fine_coordinates_zero]; exact h.1⟩

theorem nu_zero2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) : nu2 w u 0 = 0 := by
  simp [nu2]

theorem symmetric_value_ne_zero (hS : RadiusProperties) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (i : Fin 3)
    (hi : o153732 D w (permutePairing i u) < f670928 D w u) : pairingGrowth D w δ u = localValuationBound D w δ (permutePairing i u) := by
  have hWitness : NondegenerateSolution D (permutePairing i u) := matched_basic_comp_perm7 D u hu (Equiv.swap 1 i.succ)
  obtain ⟨-, hRewrite2, -⟩ := hS K F D u hu w δ q h2 hap hfr
  obtain ⟨-, -, hz⟩ := hS K F D (permutePairing i u) hWitness w δ q h2 hap hfr
  rw [← hRewrite2 (Equiv.swap 1 i.succ)]
  exact hz (lt_of_lt_of_eq hi (pair_max_comp_perm4 D w u (Equiv.swap 1 i.succ)).symm)

theorem div_le_of_le_mul2 (a b c : Γ) (h : a ≤ c * b) : a / b ≤ c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact (div_le_iff₀ (zero_lt_iff.mpr hb)).mpr h

theorem product_compatibility_pos {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem coordinate_product_bound2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) :
    halfSymbol D δ (-x) (-y) = halfSymbol D δ x y + (δ y + δ (-y)) / y / 2 * logDeriv2 D x -
      (δ x + δ (-x)) / x / 2 * logDeriv2 D y := by
  unfold halfSymbol symbol logDeriv2
  rw [map_neg, map_neg]
  ring

theorem approximation_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (x : F) : w ((δ x + δ (-x)) / x / 2) ≤ 1 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have he : w (δ x + δ (-x)) ≤ w 2 * w x := by
    have := hap.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    have e : (0 : F) - δ x - δ (-x) = -(δ x + δ (-x)) := by ring
    rwa [e, Valuation.map_neg] at this
  rw [map_div₀, map_div₀]
  refine div_le_of_le_mul2 _ _ _ (div_le_of_le_mul2 _ _ _ ?_)
  rw [one_mul]
  exact he

theorem block_vector_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (x y : F) :
    w (halfSymbol D δ (-x) (-y)) ≤ size D w δ x y := by
  have hIndexJ : w (halfSymbol D δ x y) ≤ size D w δ x y := le_max_left _ _
  have hx : w (logDeriv2 D x) ≤ size D w δ x y := le_max_of_le_right (le_max_left _ _)
  have hy : w (logDeriv2 D y) ≤ size D w δ x y := le_max_of_le_right (le_max_right _ _)
  rw [coordinate_product_bound2]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ hIndexJ ?_) ?_
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (approximation_valuation_bound w δ hap y) hx
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (approximation_valuation_bound w δ hap x) hy
      _ = _ := one_mul _

theorem block_vector_quotient_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (hfr : QuadraticCorrectionBounds w δ q) (u : Fin 4 → F) :
    w (auxiliaryExpression D δ q u) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 := by
  have hIndexJ := block_vector_product_bound D w δ hap (u 1 / u 3) (u 2 / u 3)
  have hx : w (logDeriv2 D (u 1 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_left _ _)
  have hy : w (logDeriv2 D (u 2 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_right _ _)
  have hq : ∀ g, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]
    exact div_le_of_le_mul2 _ _ _ (by rw [one_mul]; exact hfr.bound g)
  unfold auxiliaryExpression quadraticSymbol
  rw [neg_div, neg_div, product_compatibility_pos, product_compatibility_pos]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hIndexJ 2
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hy 2)
      _ = _ := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hx 2)
      _ = _ := one_mul _
  · rw [map_mul, sq]
    exact mul_le_mul' hx hy

theorem normalized_block_vector_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u k * u l * (u i * u j)) (hN : n746359 w u ≠ 0) :
    w (∏ m, u m) * w (logDeriv2 D (u i / u j)) ^ 7 ≤ f670928 D w u * n746359 w u ^ 4 := by
  have e : pp D w u i j * n746359 w u ^ 2 = w (u i) * w (u j) * w (logDeriv2 D (u i / u j)) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), map_mul, map_mul, map_pow]
  have hpp : pp D w u i j ≤ f670928 D w u := by
    unfold ArithmeticCore.DiophantineExamples.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  calc w (∏ m, u m) * w (logDeriv2 D (u i / u j)) ^ 7
        = (w (u k) * w (u l)) * (w (u i) * w (u j) * w (logDeriv2 D (u i / u j)) ^ 7) := by
          rw [hP, map_mul, map_mul, map_mul]; ac_rfl
    _ ≤ n746359 w u ^ 2 * (pp D w u i j * n746359 w u ^ 2) := by
          rw [e, sq]
          exact mul_le_mul' (mul_le_mul' (valuation_le_coord_max2 w u k) (valuation_le_coord_max2 w u l)) le_rfl
    _ ≤ n746359 w u ^ 2 * (f670928 D w u * n746359 w u ^ 2) := mul_le_mul' le_rfl (mul_le_mul' hpp le_rfl)
    _ = f670928 D w u * n746359 w u ^ 4 := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; ac_rfl

theorem nu_bound_of_maximal_coordinate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : n746359 w u ≠ 0) :
    w (∏ m, u m) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7 ≤
      max (f670928 D w u) (normalizedRankWeight D w δ u) * n746359 w u ^ 4 := by
  have hIndexJ : w (∏ m, u m) * w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤
      max (f670928 D w u) (normalizedRankWeight D w δ u) * n746359 w u ^ 4 := by
    have e : normalizedRankWeight D w δ u * n746359 w u ^ 4 =
        w (∏ m, u m) * w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight
      rw [div_mul_cancel₀ _ (pow_ne_zero 4 hN), map_mul, map_pow]
    rw [← e]
    exact mul_le_mul' (le_max_right _ _) le_rfl
  have hx := (normalized_block_vector_bound D w u 1 3 0 2 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (f670928 D w u) (normalizedRankWeight D w δ u)) le_rfl)
  have hy := (normalized_block_vector_bound D w u 2 3 0 1 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (f670928 D w u) (normalizedRankWeight D w δ u)) le_rfl)
  unfold ArithmeticCore.DiophantineExamples.size
  rcases max_choice (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact hIndexJ
  · rcases max_choice (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hx
    · exact hy

theorem nu_bound_of_zero_eq_sup : Val fun D u w δ q => w (u 0) = n746359 w u →
    nu2 w u (auxiliaryExpression D δ q u / u 0) ≤ max (f670928 D w u) (normalizedRankWeight D w δ u) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h0
  have hN : n746359 w u ≠ 0 := h0 ▸ (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hS := nu_bound_of_maximal_coordinate D w δ u hN
  have hH := block_vector_quotient_bound D w δ q hap hfr u
  have inner : w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q u / u 0) ^ 7 / u 0) ≤
      max (f670928 D w u) (normalizedRankWeight D w δ u) ^ 2 := by
    rw [show (∏ i, u i) ^ 2 * (auxiliaryExpression D δ q u / u 0) ^ 7 / u 0 =
        (∏ i, u i) ^ 2 * auxiliaryExpression D δ q u ^ 7 / u 0 ^ 8 by ring]
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, h0]
    refine div_le_of_le_mul2 _ _ _ ?_
    calc w (∏ i, u i) ^ 2 * w (auxiliaryExpression D δ q u) ^ 7
          ≤ w (∏ i, u i) ^ 2 * (size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hH 7)
      _ = (w (∏ i, u i) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (max (f670928 D w u) (normalizedRankWeight D w δ u) * n746359 w u ^ 4) ^ 2 := pow_le_pow_left' hS 2
      _ = max (f670928 D w u) (normalizedRankWeight D w δ u) ^ 2 * n746359 w u ^ 8 := by
            rw [mul_pow, ← pow_mul]
  unfold ArithmeticCore.DiophantineExamples.nu2
  calc _ ≤ (max (f670928 D w u) (normalizedRankWeight D w δ u) ^ 2) ^ 7 := pow_le_pow_left' inner 7
    _ = _ := by rw [← pow_mul]

theorem approximation_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w (2 : F) * w g := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h := hap.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rw [e, Valuation.map_neg]
  simpa using h

theorem block_vector_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (halfSymbol D δ (-x) (-y)) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) := by
  have e : halfSymbol D δ (-x) (-y) = halfSymbol D δ x y + (-((δ (-x) + δ x) / (2 * x)) * logDeriv2 D y +
      (δ (-y) + δ y) / (2 * y) * logDeriv2 D x) := by
    simp only [halfSymbol, symbol, logDeriv2, map_neg]
    field_simp
    ring
  have hWeightAux4 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have k : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul,
      div_le_one₀ (zero_lt_iff.2 (mul_ne_zero hWeightAux4 ((Valuation.ne_zero_iff w).2 hz)))]
    exact approximation_error_bound w δ hap z
  have hR : w (-((δ (-x) + δ x) / (2 * x)) * logDeriv2 D y + (δ (-y) + δ y) / (2 * y) * logDeriv2 D x) ≤
      max (w (logDeriv2 D x)) (w (logDeriv2 D y)) := by
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (k x hx)).trans (le_max_right _ _)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (k y hy)).trans (le_max_left _ _)
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl hR)

theorem paired_block_vector_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticCorrectionBounds w δ q)
    (g h : F) (hg : g ≠ 0) (hhNonneg2 : h ≠ 0) :
    w (quadraticSymbol D δ q g h) ≤ max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h))) ^ 2 := by
  have hq : ∀ f : F, f ≠ 0 → w (q f / f ^ 2) ≤ 1 := by
    intro f hf
    rw [Valuation.map_div, Valuation.map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hf)))]
    exact hfr.bound f
  have hj : w (halfSymbol D δ g h) ≤ max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h))) :=
    le_max_left _ _
  have hBlockInv : w (logDeriv2 D g) ≤ max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hBlockH : w (logDeriv2 D h) ≤ max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold quadraticSymbol
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [Valuation.map_pow]
    exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (pow_le_pow_left' hBlockH 2)
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq h hhNonneg2)).trans (pow_le_pow_left' hBlockInv 2)
  · rw [Valuation.map_mul, sq]
    exact mul_le_mul' hBlockInv hBlockH

theorem valuation_add_of_strict_dominance {F : Type} [Field F] (w : Valuation F Γ) {X Y : F} (Z : F)
    (e : X = Y * Z) (hDataZ : w Z ≤ 1) : w X ≤ w Y := by
  rw [e, Valuation.map_mul]
  exact mul_le_of_le_one_right' hDataZ

theorem valuation_linear_combination_bound2 {F : Type} [Field F] (w : Valuation F Γ) (c T1 hMulLe17 : F) (M : Γ)
    (h1 : w (c * T1 ^ 7) ≤ M) (h2 : w (c * hMulLe17 ^ 7) ≤ M) : w (c * (T1 + hMulLe17) ^ 7) ≤ M := by
  rcases le_total (w T1) (w hMulLe17) with h | h
  · have hs : w (T1 + hMulLe17) ≤ w hMulLe17 := Valuation.map_add_le w h le_rfl
    refine le_trans ?_ h2
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)
  · have hs : w (T1 + hMulLe17) ≤ w T1 := Valuation.map_add_le w le_rfl h
    refine le_trans ?_ h1
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)


theorem bound_of_two_three_eq_sup : Val fun D u w δ q => w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    nu2 w u (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) ≤
      max (f670928 D w u) (normalizedRankWeight D w δ (u ∘ Equiv.swap 0 2)) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h2' hTLe
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hN2 : w (u 2) ≠ 0 := (Valuation.ne_zero_iff w).2 hu2
  have hNCubeLe : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have hLt03 : w (u 0 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hNCubeLe), hTLe]
    exact valuation_le_coord_max2 w u 0
  have h13 : w (u 1 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hNCubeLe), hTLe]
    exact valuation_le_coord_max2 w u 1
  have h32 : w (u 3 / u 2) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hN2), h2', hTLe]
  have hpp : ∀ i j, pp D w u i j = w (u i * u j * logDeriv2 D (u i / u j) ^ 7 / u 3 ^ 2) := by
    intro i j
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [Valuation.map_div, Valuation.map_pow, hTLe]
  have hep : ∀ i j, w (u i * u j * logDeriv2 D (u i / u j) ^ 7 / u 3 ^ 2) ≤ f670928 D w u := fun i j => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hs0 : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
  have hs1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have hSqrtLe4 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have hAuxBound2 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hjk : normalizedRankWeight D w δ (u ∘ Equiv.swap 0 2) =
      w (u 0 * u 1 * u 2 * u 3 * halfSymbol D δ (u 1 / u 3) (u 0 / u 3) ^ 7 / u 3 ^ 4) := by
    unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight
    rw [coord_max_comp_perm6, Valuation.map_div (x := u 0 * u 1 * u 2 * u 3 * _), Valuation.map_pow, hTLe]
    simp only [Fin.prod_univ_four, Function.comp_apply, hs0, hs1, hSqrtLe4, hAuxBound2]
    ring_nf
  have hHeightBound3 : auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) = quadraticSymbol D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp only [auxiliaryExpression, Function.comp_apply, hs1, hSqrtLe4, hAuxBound2]
  have hPt : ∀ x : F, logDeriv2 D (-x) = logDeriv2 D x := by
    intro x
    simp only [logDeriv2, map_neg, neg_div_neg_eq]
  have hH : w (auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2)) ≤ max (w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 0 / u 3)))) ^ 2 := by
    rw [hHeightBound3]
    refine (paired_block_vector_bound D w δ q hfr _ _ (div_ne_zero (neg_ne_zero.2 hu1) hu3)
      (div_ne_zero (neg_ne_zero.2 hu0) hu3)).trans (pow_le_pow_left' ?_ 2)
    rw [neg_div, neg_div, hPt, hPt]
    exact max_le (block_vector_difference_bound D w δ hap hTwoNe2 _ _ (div_ne_zero hu1 hu3)
      (div_ne_zero hu0 hu3)) (le_max_right _ _)
  unfold nu2
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  refine pow_le_pow_left' ?_ 7
  have hCoeffEq7 : ∀ E : F, (∏ i, u i) ^ 2 * E ^ 7 / u 0 =
      u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * E ^ 7 := by
    intro E
    rw [Fin.prod_univ_four]
    field_simp
  rw [hCoeffEq7]
  apply valuation_linear_combination_bound2
  ·
    have e1 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ^ 7 =
        u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 *
        auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) ^ 7 := by
      field_simp
    rw [e1, Valuation.map_mul, Valuation.map_pow]
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hH 7)) ?_
    have t1 : ∀ Z : F, w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 * Z ^ 14) ≤
        max (f670928 D w u) (normalizedRankWeight D w δ (u ∘ Equiv.swap 0 2)) ^ 2 →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14) * (w Z ^ 2) ^ 7 ≤
        max (f670928 D w u) (normalizedRankWeight D w δ (u ∘ Equiv.swap 0 2)) ^ 2 := by
      intro Z h
      rw [← pow_mul, ← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    rcases max_choice (w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 0 / u 3)))) with hm | hm <;> rw [hm]
    · apply t1
      refine le_trans ?_ (pow_le_pow_left' (le_max_right _ _) 2)
      rw [hjk, ← Valuation.map_pow]
      refine valuation_add_of_strict_dominance w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 14) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        exact mul_le_one' (pow_le_one' hLt03 6) (pow_le_one' h32 14)
    · rcases max_choice (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 0 / u 3))) with hm' | hm' <;>
        rw [hm']
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 1 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine valuation_add_of_strict_dominance w ((u 0 / u 3) ^ 8 * (u 3 / u 2) ^ 12) ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' hLt03 8) (pow_le_one' h32 12)
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 0 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine valuation_add_of_strict_dominance w ((u 0 / u 3) ^ 6 * (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 12)
          ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            Valuation.map_pow]
          exact mul_le_one' (mul_le_one' (pow_le_one' hLt03 6) (pow_le_one' h13 2))
            (pow_le_one' h32 12)
  ·
    have e2 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * (logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) ^ 7
        = u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * logDeriv2 D (u 1 / u 3) ^ 7 / u 2 ^ 7 * sumLogDerivRatios D u ^ 7 := by
      field_simp
    rw [e2, Valuation.map_mul, Valuation.map_pow]
    have hG : w (sumLogDerivRatios D u) ≤ max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 2 / u 3))) := by
      unfold sumLogDerivRatios
      exact Valuation.map_add w _ _
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hG 7)) ?_
    have t2 : ∀ (Z : F) (T : Γ), w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        logDeriv2 D (u 1 / u 3) ^ 7 / u 2 ^ 7 * Z ^ 7) ≤ T →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * logDeriv2 D (u 1 / u 3) ^ 7 / u 2 ^ 7) * w Z ^ 7 ≤ T := by
      intro Z T h
      rw [← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    refine le_trans ?_ ((pow_le_pow_left' (le_max_left _ _) 2).trans_eq' (sq _))
    rcases max_choice (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 2 / u 3))) with hm | hm <;> rw [hm] <;>
      apply t2
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 0 1))
      rw [← Valuation.map_mul]
      refine valuation_add_of_strict_dominance w ((u 3 / u 2) ^ 5) ?_ ?_
      · field_simp
      · rw [Valuation.map_pow]
        exact pow_le_one' h32 5
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 2 3))
      rw [← Valuation.map_mul]
      refine valuation_add_of_strict_dominance w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
        exact mul_le_one' (mul_le_one' hLt03 h13) (pow_le_one' h32 6)

theorem approximable_family_of_pair_bounds : ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    hAConditions D δ q u = (((u 0 + u 1) / u 3 * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * logDeriv2 D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * logDeriv2 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * logDeriv2 D (-u 1 / u 3) * logDeriv2 D (u 0 / u 1)) / (u 2 / u 3) ^ 2 := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hPair2 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hb : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hs
  unfold hAConditions
  dsimp only
  rw [hb, neg_sq]
  congr 1
  unfold quadraticSymbol logDeriv2
  simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
  field_simp
  ring

theorem mul_le_mul_of_bounds {a b c d : Γ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_left h1 c).trans (mul_le_mul_right h2 b)

theorem le_of_mul_le_mul_right_ne_zero {x y k : Γ} (hk : k ≠ 0) (h : x * k ≤ y * k) : x ≤ y :=
  (mul_le_mul_iff_left₀ (zero_lt_iff.2 hk)).1 h

theorem fourth_mul_seventh_mono {a c M s t : Γ} (hst : s ≤ t) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * s ^ 7 ≤ M * a ^ 4 :=
  le_trans (mul_le_mul_right (pow_le_pow_left' hst 7) _) h

theorem mixed_power_le_of_common_lower_bound {a b c : Γ} (hba : b ≤ a) (hbc : b ≤ c) (i : ℕ) (hi : i ≤ 7) :
    b ^ 7 ≤ a ^ i * c ^ (7 - i) := by
  have e : b ^ 7 = b ^ i * b ^ (7 - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [e]
  exact mul_le_mul_of_bounds (pow_le_pow_left' hba i) (pow_le_pow_left' hbc _)

theorem max_scale_product_bound {a c N b e first_offset_add_width_le_q_one s Z : Γ} (hN : N = max a c) (hs : s * N = min a c)
    (hba : b ≤ a) (hbc : b ≤ c) (ValuationDenominatorClearing : a * c * first_offset_add_width_le_q_one ^ 7 ≤ e * N ^ 2)
    (hDataZ : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) :
    (a * c * first_offset_add_width_le_q_one ^ 7) ^ 2 * b ^ 14 ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    calc (a * c * first_offset_add_width_le_q_one ^ 7) ^ 2 * b ^ 14 ≤ (e * a ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' ValuationDenominatorClearing 2) _
      _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * b ^ 7) := by
          rw [hDataZ]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * b ^ 7)) := by rw [hs]
      _ ≤ Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 7)) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hbc 7) _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
  · rw [max_eq_right hac] at hN
    rw [min_eq_left hac] at hs
    subst N
    have hSeventh2 := mixed_power_le_of_common_lower_bound hba hbc 1 (by norm_num)
    calc (a * c * first_offset_add_width_le_q_one ^ 7) ^ 2 * b ^ 14 ≤ (e * c ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' ValuationDenominatorClearing 2) _
      _ = Z * s ^ 5 * c ^ 7 * (c ^ 4 * b ^ 7) := by
          rw [hDataZ]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * ((s * c) ^ 5 * (c ^ 6 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * (a ^ 5 * (c ^ 6 * b ^ 7)) := by rw [hs]
      _ ≤ Z * (a ^ 5 * (c ^ 6 * (a ^ 1 * c ^ (7 - 1)))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hSeventh2 _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem scaled_fourth_seventh_bound {a c N b e first_offset_add_width_le_q_one s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0) (hN : N = max a c)
    (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (ValuationDenominatorClearing : a * c *
        first_offset_add_width_le_q_one ^ 7 ≤ e * N ^ 2)
    (hDataZ : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hMBound4 : Z ≤ M) (ht : c ^ 2 * t ≤ b ^ 2 * first_offset_add_width_le_q_one ^ 2) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply le_of_mul_le_mul_right_ne_zero (k := a ^ 2 * c ^ 12) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
  calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 12) = (c ^ 2 * t) ^ 7 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ (b ^ 2 * first_offset_add_width_le_q_one ^ 2) ^ 7 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' ht 7) _
    _ = (a * c * first_offset_add_width_le_q_one ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := max_scale_product_bound hN hs hba hbc ValuationDenominatorClearing hDataZ
    _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left hMBound4 _) _

theorem paired_scaled_product_bound {a c N b e n hBlock01Val first_offset_add_width_le_q_one hBlock23Val s Z M t :
    Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (hNonzero : n ≤ e)
    (hFirstBound11 : a ^ 2 * hBlock01Val ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * hBlock23Val ^ 7 ≤ n * N ^ 2)
    (ValuationDenominatorClearing : a * c * first_offset_add_width_le_q_one ^ 7 ≤ e * N ^ 2) (two_mul_I_ne_zero :
        c * hBlock23Val ≤ max (b * first_offset_add_width_le_q_one) (a * hBlock01Val))
    (hDataZ : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hM1 : e * n ≤ M) (hMBound4 : Z ≤ M)
    (ht : t ≤ hBlock23Val ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  refine fourth_mul_seventh_mono ht ?_
  have hT := max_scale_product_bound hN hs hba hbc ValuationDenominatorClearing hDataZ
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    calc c ^ 4 * (hBlock23Val ^ 2) ^ 7 = (c ^ 2 * hBlock23Val ^ 7) ^ 2 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (n * a ^ 2) ^ 2 := pow_le_pow_left' H23 2
      _ = n * n * a ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 := mul_le_mul_left ((mul_le_mul_left hNonzero _).trans hM1) _
  · rw [max_eq_right hac] at hN
    subst N
    rcases le_max_iff.1 two_mul_I_ne_zero with h | h
    · apply le_of_mul_le_mul_right_ne_zero (k := a ^ 2 * c ^ 12)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * (hBlock23Val ^ 2) ^ 7 * (a ^ 2 * c ^ 12) = (c * hBlock23Val) ^ 14 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * first_offset_add_width_le_q_one) ^ 14 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' h 14) _
        _ = (a * c * first_offset_add_width_le_q_one ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := hT
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left hMBound4 _) _
    · apply le_of_mul_le_mul_right_ne_zero (k := c ^ 10) (pow_ne_zero _ hc)
      calc c ^ 4 * (hBlock23Val ^ 2) ^ 7 * c ^ 10 = (c * hBlock23Val) ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * hBlock01Val) ^ 14 := pow_le_pow_left' h 14
        _ = (a ^ 2 * hBlock01Val ^ 7) ^ 2 * a ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (n * c ^ 2) ^ 2 * a ^ 10 := mul_le_mul_left (pow_le_pow_left' hFirstBound11 2) _
        _ = n * (a ^ 6 * c ^ 4) * (n * a ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * (c ^ 6 * c ^ 4) * (n * a ^ 4) :=
          mul_le_mul_left (mul_le_mul_of_bounds hNonzero (mul_le_mul_left (pow_le_pow_left' hac 6) _)) _
        _ = e * n * a ^ 4 * c ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * c ^ 10 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem paired_normalized_product_bound {a c N b e n first_offset_add_width_le_q_one hBlock23Val M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hba : b ≤ a) (hbc : b ≤ c)
    (H23 : c ^ 2 * hBlock23Val ^ 7 ≤ n * N ^ 2) (ValuationDenominatorClearing : a * c *
        first_offset_add_width_le_q_one ^ 7 ≤ e * N ^ 2) (hM1 : e * n ≤ M)
    (ht : c * t ≤ b * first_offset_add_width_le_q_one * hBlock23Val) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply le_of_mul_le_mul_right_ne_zero (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
  have key : c ^ 4 * t ^ 7 * (a * c ^ 10) ≤ a * c * first_offset_add_width_le_q_one ^ 7 * (c ^ 2 * hBlock23Val ^ 7) * (b ^ 7 * c ^ 4) :=
    calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (b * first_offset_add_width_le_q_one * hBlock23Val) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * first_offset_add_width_le_q_one ^ 7 * (c ^ 2 * hBlock23Val ^ 7) * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
  refine key.trans ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left hM1 _) _)
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    have hSeventh2 := mixed_power_le_of_common_lower_bound hba hbc 1 (by norm_num)
    calc a * c * first_offset_add_width_le_q_one ^ 7 * (c ^ 2 * hBlock23Val ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * a ^ 2 * (n * a ^ 2) * (a ^ 1 * c ^ (7 - 1) * c ^ 4) :=
          mul_le_mul_of_bounds (mul_le_mul_of_bounds ValuationDenominatorClearing H23) (mul_le_mul_left hSeventh2 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel
  · rw [max_eq_right hac] at hN
    subst N
    have hSeventh2 := mixed_power_le_of_common_lower_bound hba hbc 5 (by norm_num)
    calc a * c * first_offset_add_width_le_q_one ^ 7 * (c ^ 2 * hBlock23Val ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 5 * c ^ (7 - 5) * c ^ 4) :=
          mul_le_mul_of_bounds (mul_le_mul_of_bounds ValuationDenominatorClearing H23) (mul_le_mul_left hSeventh2 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem scaled_pair_seventh_bound {a c N b e n hBlock01Val first_offset_add_width_le_q_one hBlock23Val s Z M t :
    Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hFirstBound11 : a ^ 2 * hBlock01Val ^ 7 ≤ n * N ^ 2)
    (H23 : c ^ 2 * hBlock23Val ^ 7 ≤ n * N ^ 2) (ValuationDenominatorClearing : a * c * first_offset_add_width_le_q_one ^ 7 ≤ e * N ^ 2)
    (degreeAndJoinDefectBounds : a * hBlock01Val ≤ max (b * first_offset_add_width_le_q_one) (c * hBlock23Val))
        (hDataZ : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2)
    (hM1 : e * n ≤ M) (hMBound4 : Z ≤ M) (ht : c * t ≤ a * first_offset_add_width_le_q_one * hBlock01Val) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    rcases le_max_iff.1 degreeAndJoinDefectBounds with h | h
    · apply le_of_mul_le_mul_right_ne_zero (k := a ^ 2 * c ^ 9)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 9) = (c * t) ^ 7 * (a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * first_offset_add_width_le_q_one * hBlock01Val) ^ 7 * (a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * hBlock01Val) ^ 7 * (first_offset_add_width_le_q_one ^ 7 * a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * first_offset_add_width_le_q_one) ^ 7 * (first_offset_add_width_le_q_one ^ 7 * a ^ 2 * c ^ 6) :=
            mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = (a * c * first_offset_add_width_le_q_one ^ 7) ^ 2 * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (e * a ^ 2) ^ 2 * (b ^ 7 * c ^ 4) := mul_le_mul_left (pow_le_pow_left' ValuationDenominatorClearing 2) _
        _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * c ^ 4) := by
          rw [hDataZ]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
        _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * c ^ 4)) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 4)) := by rw [hs]
        _ = Z * a ^ 4 * (a ^ 2 * c ^ 9) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 9) := mul_le_mul_left (mul_le_mul_left hMBound4 _) _
    · apply le_of_mul_le_mul_right_ne_zero (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * first_offset_add_width_le_q_one * hBlock01Val) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * hBlock01Val) ^ 7 * (first_offset_add_width_le_q_one ^ 7 * a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (c * hBlock23Val) ^ 7 * (first_offset_add_width_le_q_one ^ 7 * a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = a * c * first_offset_add_width_le_q_one ^ 7 * (c ^ 2 * hBlock23Val ^ 7) * (c * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * a ^ 2 * (n * a ^ 2) * (a * c ^ 10) :=
          mul_le_mul_of_bounds (mul_le_mul_of_bounds ValuationDenominatorClearing H23) (mul_le_mul_left hca _)
        _ = e * n * a ^ 4 * (a * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a * c ^ 10) := mul_le_mul_left (mul_le_mul_left hM1 _) _
  · rw [max_eq_right hac] at hN
    subst N
    apply le_of_mul_le_mul_right_ne_zero (k := c ^ 7) (pow_ne_zero _ hc)
    calc c ^ 4 * t ^ 7 * c ^ 7 = (c * t) ^ 7 * c ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (a * first_offset_add_width_le_q_one * hBlock01Val) ^ 7 * c ^ 4 := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * first_offset_add_width_le_q_one ^ 7 * (a ^ 2 * hBlock01Val ^ 7) * (a ^ 4 * c ^ 3) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 4 * c ^ 3) :=
          mul_le_mul_left (mul_le_mul_of_bounds ValuationDenominatorClearing hFirstBound11) _
      _ = e * n * a ^ 4 * c ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 * c ^ 7 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem scaled_pair_auxiliary_bound {a c N b e n hBlock01Val first_offset_add_width_le_q_one hBlock23Val s Z
    M t j symbolOrMinorSize : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (hNonzero : n ≤ e)
    (hFirstBound11 : a ^ 2 * hBlock01Val ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * hBlock23Val ^ 7 ≤ n * N ^ 2)
    (ValuationDenominatorClearing : a * c * first_offset_add_width_le_q_one ^ 7 ≤ e * N ^ 2) (two_mul_I_ne_zero :
        c * hBlock23Val ≤ max (b * first_offset_add_width_le_q_one) (a * hBlock01Val))
    (hDataZ : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hjs : symbolOrMinorSize = a ^ 2 * c ^ 2 * j ^ 7 * N ^ 3)
    (hM1 : e * n ≤ M) (hMBound4 : Z ≤ M) (hMAux13 : symbolOrMinorSize ^ 2 ≤ M)
    (ht : t ≤ max (j * a) hBlock23Val ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases max_choice (j * a) hBlock23Val with h | h <;> rw [h] at ht
  · have haN : a ≤ N := hN ▸ le_max_left a c
    calc c ^ 4 * t ^ 7 ≤ c ^ 4 * ((j * a) ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' ht 7) _
      _ = c ^ 4 * j ^ 14 * a ^ 8 * a ^ 6 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ c ^ 4 * j ^ 14 * a ^ 8 * N ^ 6 := mul_le_mul_right (pow_le_pow_left' haN 6) _
      _ = symbolOrMinorSize ^ 2 * a ^ 4 := by
          rw [hjs]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ ≤ M * a ^ 4 := mul_le_mul_left hMAux13 _
  · exact paired_scaled_product_bound ha hc hN hs hba hbc hNonzero hFirstBound11 H23 ValuationDenominatorClearing
      two_mul_I_ne_zero hDataZ hM1 hMBound4 ht

theorem div_fourth_mul_seventh_le {a c t M : Γ} (ha : a ≠ 0) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    (a * a * c * c) ^ 2 * (t / a) ^ 7 / a ≤ M := by
  rw [div_le_iff₀ (zero_lt_iff.2 ha), div_pow, mul_div_assoc',
    div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 7 ha))]
  calc (a * a * c * c) ^ 2 * t ^ 7 = a ^ 4 * (c ^ 4 * t ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ a ^ 4 * (M * a ^ 4) := mul_le_mul_right h _
    _ = M * a * a ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel

theorem valuation_ratio_seventh_bound {F : Type} [Field F] (w : Valuation F Γ) {a c M : Γ} {x y : F}
    (hx : c ^ 4 * w x ^ 7 ≤ M * a ^ 4) (hy : c ^ 4 * w y ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * w (x + y) ^ 7 ≤ M * a ^ 4 := by
  rcases le_total (w x) (w y) with h | h
  · exact fourth_mul_seventh_mono ((w.map_add x y).trans (max_le h le_rfl)) hy
  · exact fourth_mul_seventh_mono ((w.map_add x y).trans (max_le le_rfl h)) hx

theorem controlled_coordinate_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : logDeriv2 D (g / h) = D g / g - D h / h := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem controlled_pair_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem controlled_pair_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g : F} (hg : g ≠ 0) : D g = g * logDeriv2 D g := by
  unfold logDeriv2
  rw [mul_div_cancel₀ _ hg]

theorem controlled_pair_nu_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {x b : F} (hx : x ≠ 0) (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) :
    halfSymbol D δ (-x) b = halfSymbol D δ x b - (δ (-x) + δ x) / 2 * D b / x / b := by
  unfold halfSymbol symbol
  rw [map_neg]
  generalize δ (-x) = A
  generalize δ x = B
  generalize δ b = C
  generalize D b = E
  generalize D x = G
  field_simp
  ring

theorem controlled_approx_initial_estimate : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q => LocalConfiguration D w u →
    nu2 w u ((((u 0 + u 1) / u 3 * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * logDeriv2 D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * logDeriv2 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * logDeriv2 D (-u 1 / u 3) * logDeriv2 D (u 0 / u 1)) / (u 2 / u 3) ^ 2 / u 0) ≤ localValuationBound D w δ u := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr hApprox4
  obtain ⟨-, hb1, hBBound⟩ := id hApprox4
  have hNonzero := hu.ne
  have hsAux : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hw1 : w (u 1) = w (u 0) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    have h := Valuation.map_add_eq_of_lt_right w (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h.symm
  have hWeightAux4 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination hsAux
    have h := Valuation.map_add_eq_of_lt_right w (x := -(u 0 + u 1)) (y := -u 3)
      (by rwa [Valuation.map_neg, Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero 0)
  have hc0 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero 3)
  have hControl : n746359 w u = max (w (u 0)) (w (u 3)) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := exists_coordinate_eq_sup3 w u
      rw [← hi]
      fin_cases i <;> simp [hw1, hWeightAux4]
    · exact max_le (valuation_le_coord_max2 w u 0) (valuation_le_coord_max2 w u 3)
  have hNBound : n746359 w u ≠ 0 := by
    rw [hControl]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hpp : ∀ i j, w (u i * u j * logDeriv2 D (u i / u j) ^ 7) = ArithmeticCore.DiophantineExamples.pp D w u i j * n746359 w u ^ 2 :=
    fun i j => by
      unfold ArithmeticCore.DiophantineExamples.pp
      exact (div_mul_cancel₀ _ (pow_ne_zero _ hNBound)).symm
  have hep : ∀ i j, ArithmeticCore.DiophantineExamples.pp D w u i j ≤ ArithmeticCore.DiophantineExamples.f670928 D w u := fun i j => by
    unfold ArithmeticCore.DiophantineExamples.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have hDefectCompare : ArithmeticCore.DiophantineExamples.o153732 D w u ≤ ArithmeticCore.DiophantineExamples.f670928 D w u := by
    unfold ArithmeticCore.DiophantineExamples.o153732
    exact max_le (hep 0 1) (hep 2 3)
  have hFirstBound11 : w (u 0) ^ 2 * w (logDeriv2 D (u 0 / u 1)) ^ 7 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u *
      n746359 w u ^ 2 := by
    have h := hpp 0 1
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold ArithmeticCore.DiophantineExamples.o153732; exact le_max_left _ _) _
  have H23 : w (u 3) ^ 2 * w (logDeriv2 D (u 2 / u 3)) ^ 7 ≤ ArithmeticCore.DiophantineExamples.o153732 D w u * n746359 w u ^ 2 := by
    have h := hpp 2 3
    rw [map_mul, map_mul, map_pow, hWeightAux4] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold ArithmeticCore.DiophantineExamples.o153732; exact le_max_right _ _) _
  have ValuationDenominatorClearing : w (u 0) * w (u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7 ≤
      ArithmeticCore.DiophantineExamples.f670928 D w u * n746359 w u ^ 2 := by
    have h := hpp 1 3
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [h]
    exact mul_le_mul_left (hep 1 3) _
  have hFourK : pairMaxRatio w u * n746359 w u = min (w (u 0)) (w (u 3)) := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [hw1, hWeightAux4, max_self, max_self]
    exact div_mul_cancel₀ _ hNBound
  have hDegScaleNe : pairMaxRatio w u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hFourK
    rcases min_choice (w (u 0)) (w (u 3)) with h | h <;> rw [h] at hFourK
    · exact ha0 hFourK.symm
    · exact hc0 hFourK.symm
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsAux, map_zero]
  have auxiliaryBlockCompatibility : (u 0 + u 1) * logDeriv2 D (u 1 / u 3) + u 0 * logDeriv2 D (u 0 / u 1) +
      u 2 * logDeriv2 D (u 2 / u 3) = 0 := by
    have h0 := hNonzero 0
    have h1 := hNonzero 1
    have h2' := hNonzero 2
    have h3 := hNonzero 3
    rw [controlled_coordinate_product_bound D h1 h3, controlled_coordinate_product_bound D h0 h1,
        controlled_coordinate_product_bound D h2' h3]
    calc (u 0 + u 1) * (D (u 1) / u 1 - D (u 3) / u 3) + u 0 * (D (u 0) / u 0 - D (u 1) / u 1) +
          u 2 * (D (u 2) / u 2 - D (u 3) / u 3)
        = D (u 0) + D (u 1) + D (u 2) - (u 0 + u 1 + u 2) * (D (u 3) / u 3) := by
          field_simp
          ring
      _ = D (u 0) + D (u 1) + D (u 2) + u 3 * (D (u 3) / u 3) := by
          rw [show u 0 + u 1 + u 2 = -u 3 by linear_combination hsAux]
          ring
      _ = 0 := by rw [mul_div_cancel₀ _ h3, hD]
  have degreeAndJoinDefectBounds : w (u 0) * w (logDeriv2 D (u 0 / u 1)) ≤
      max (w (u 0 + u 1) * w (logDeriv2 D (u 1 / u 3))) (w (u 3) * w (logDeriv2 D (u 2 / u 3))) := by
    have e : u 0 * logDeriv2 D (u 0 / u 1) =
        -((u 0 + u 1) * logDeriv2 D (u 1 / u 3) + u 2 * logDeriv2 D (u 2 / u 3)) := by linear_combination auxiliaryBlockCompatibility
    rw [← hWeightAux4, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have two_mul_I_ne_zero : w (u 3) * w (logDeriv2 D (u 2 / u 3)) ≤
      max (w (u 0 + u 1) * w (logDeriv2 D (u 1 / u 3))) (w (u 0) * w (logDeriv2 D (u 0 / u 1))) := by
    have e : u 2 * logDeriv2 D (u 2 / u 3) =
        -((u 0 + u 1) * logDeriv2 D (u 1 / u 3) + u 0 * logDeriv2 D (u 0 / u 1)) := by linear_combination auxiliaryBlockCompatibility
    rw [← hWeightAux4, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u =
      w (u 0) ^ 2 * w (u 3) ^ 2 * w (scaledPairSumHalfSymbol D δ u) ^ 7 * n746359 w u ^ 3 := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    simp only [hApprox4, ↓reduceIte]
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw1, hWeightAux4]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    abel
  have hDataZ : (w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 /
      pairMaxRatio w u ^ 5 * pairMaxRatio w u ^ 5 *
      n746359 w u ^ 7 = w (u 0 + u 1) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 5 hDegScaleNe), div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero 7 hNBound)]
  have hDeltaNonneg : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hQuotNe2 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hbe (hNonzero 3)
  have hValEq23_2 : w (u 2 / u 3) = 1 := by rw [map_div₀, hWeightAux4, div_self hc0]
  have hDBound6 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
      field_simp [hNonzero 3]
      linear_combination hsAux
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hDerivVal3 : w (D ((u 0 + u 1) / u 3)) = w (logDeriv2 D (u 2 / u 3)) := by
    rw [hDBound6, Valuation.map_neg, controlled_pair_ratio_bound D (div_ne_zero (hNonzero 2) (hNonzero 3)), map_mul, hValEq23_2,
      one_mul]
  have hom : logDeriv2 D (-u 1 / u 3) = logDeriv2 D (u 1 / u 3) := by rw [neg_div, controlled_pair_scale_bound]
  have hwb : w ((u 0 + u 1) / u 3) = w (u 0 + u 1) / w (u 3) := map_div₀ _ _ _
  have hTwoPos2 : 0 < w (2 : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hTwoNe2)
  have htLower : w ((u 0 + u 1) / u 3 * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w (scaledPairSumHalfSymbol D δ u) * w (u 0)) (w (logDeriv2 D (u 2 / u 3))) := by
    have e : (u 0 + u 1) / u 3 * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = scaledPairSumHalfSymbol D δ u * u 1 -
        (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3) := by
      rw [neg_div, controlled_pair_nu_bound D δ hx0 hQuotNe2 hTwoNe2, mul_sub]
      unfold scaledPairSumHalfSymbol
      congr 1
      · field_simp [hNonzero 1, hNonzero 3]
      · field_simp [hNonzero 1, hNonzero 3, hbe]
    have hs : w (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) ≤ w 2 * w (u 1 / u 3) := by
      have h := hap.add (u 1 / u 3) (-(u 1 / u 3))
      rw [add_neg_cancel, hDeltaNonneg, Valuation.map_neg, max_self] at h
      have e' : (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) =
          -(δ (-(u 1 / u 3)) + δ (u 1 / u 3)) := by ring
      rwa [e', Valuation.map_neg] at h
    have hSumLe : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3)) ≤
        w (logDeriv2 D (u 2 / u 3)) := by
      have hx : w (u 1 / u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
      have hh : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2) ≤ w (u 1 / u 3) := by
        rw [map_div₀, div_le_iff₀ hTwoPos2, mul_comm]
        exact hs
      rw [map_div₀, map_mul, hDerivVal3, div_le_iff₀ (zero_lt_iff.2 hx), mul_comm _ (w (u 1 / u 3))]
      exact mul_le_mul_left hh _
    rw [e, ← hw1, ← map_mul]
    exact (w.map_sub _ _).trans (max_le_max le_rfl hSumLe)
  have h1 : w (u 3) ^ 4 *
      w (((u 0 + u 1) / u 3 * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤
      max (max (ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 / pairMaxRatio w u ^ 5))
        (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 2) * w (u 0) ^ 4 := by
    rw [map_pow]
    exact scaled_pair_auxiliary_bound ha0 hc0 hControl hFourK (le_of_lt (hw1 ▸ hb1))
        (le_of_lt hBBound) hDefectCompare hFirstBound11 H23 ValuationDenominatorClearing two_mul_I_ne_zero
      hDataZ hjs (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) (pow_le_pow_left' htLower 2)
  set M := max (max (ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 / pairMaxRatio w u ^ 5))
        (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 2) with hM
  have hM1 : ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u ≤ M :=
      le_max_of_le_left (le_max_left _ _)
  have hMBound4 : (w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 / pairMaxRatio w u ^ 5 ≤ M :=
    le_max_of_le_left (le_max_right _ _)
  have hba : w (u 0 + u 1) ≤ w (u 0) := le_of_lt (hw1 ▸ hb1)
  have hbc : w (u 0 + u 1) ≤ w (u 3) := le_of_lt hBBound
  have h2' : w (u 3) ^ 4 * w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    have hU3 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hNonzero 1)) (hNonzero 3)
    have hq : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2
        ((Valuation.ne_zero_iff w).2 hU3)))]
      exact hfr.bound _
    refine paired_scaled_product_bound ha0 hc0 hControl hFourK hba hbc hDefectCompare hFirstBound11 H23
        ValuationDenominatorClearing two_mul_I_ne_zero hDataZ hM1 hMBound4 ?_
    rw [map_mul, map_pow, hDerivVal3]
    exact (mul_le_mul_left hq _).trans (one_mul _).le
  have h3 : w (u 3) ^ 4 * w (q ((u 0 + u 1) / u 3) * logDeriv2 D (-u 1 / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine scaled_fourth_seventh_bound ha0 hc0 hControl hFourK hba hbc ValuationDenominatorClearing hDataZ hMBound4 ?_
    rw [map_mul, map_pow, hom, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    calc w (u 3) ^ 2 * w (q ((u 0 + u 1) / u 3)) ≤ w (u 3) ^ 2 * w ((u 0 + u 1) / u 3) ^ 2 :=
          mul_le_mul_right (hfr.bound _) _
      _ = w (u 0 + u 1) ^ 2 := by rw [hwb, ← mul_pow, mul_div_cancel₀ _ hc0]
  have h4 : w (u 3) ^ 4 * w ((u 0 + u 1) / u 3 * logDeriv2 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine paired_normalized_product_bound ha0 hc0 hControl hba hbc H23 ValuationDenominatorClearing hM1 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, hDerivVal3, hwb, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have h5 : w (u 3) ^ 4 * w (u 0 / u 3 * logDeriv2 D (-u 1 / u 3) * logDeriv2 D (u 0 / u 1)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine scaled_pair_seventh_bound ha0 hc0 hControl hFourK hFirstBound11 H23 ValuationDenominatorClearing
        degreeAndJoinDefectBounds hDataZ hM1 hMBound4 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, map_div₀, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have hX :=
    valuation_ratio_seventh_bound w (valuation_ratio_seventh_bound w (valuation_ratio_seventh_bound w
        (valuation_ratio_seventh_bound w h1 h2') h3) h4) h5
  have hReduction30 : M ^ 7 ≤ ArithmeticCore.DiophantineExamples.localValuationBound D w δ u := by
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    rcases max_choice (max (ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 / pairMaxRatio w u ^ 5))
        (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 2) with h | h <;> rw [hM, h]
    · rcases max_choice (ArithmeticCore.DiophantineExamples.f670928 D w u * ArithmeticCore.DiophantineExamples.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * ArithmeticCore.DiophantineExamples.f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) with h' | h' <;>
        rw [h']
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)
  unfold nu2
  simp only [map_div₀, map_mul, map_pow, Fin.prod_univ_four, hw1, hWeightAux4, div_self hc0, one_pow,
    div_one]
  exact le_trans (pow_le_pow_left' (div_fourth_mul_seventh_le ha0 hX) 7) hReduction30

theorem approximation_sum_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [zero_mul, mul_zero, map_zero, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem approximation_quotient_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [one_mul, mul_one, map_one, Nat.cast_ofNat] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem approximation_product_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, approximation_sum_bound w δ hap] at h
  simp only [Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (approximation_quotient_bound w δ hap)

theorem pairing_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) (c z : F)
    (hc : c ≠ 0) (hz : z ≠ 0) (hDAux2 : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (halfSymbol D δ c z) ≤ w (logDeriv2 D z) := by
  have e : halfSymbol D δ c z = δ c / (2 * c) * logDeriv2 D z := by
    unfold halfSymbol ArithmeticCore.ValuationComplexes.symbol logDeriv2
    rw [hDAux2]
    field_simp
    ring
  rw [e, map_mul, map_div₀, map_mul, hwc, mul_one]
  have hpos : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  calc w (δ c) / w 2 * w (logDeriv2 D z) ≤ 1 * w (logDeriv2 D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 hδ) le_rfl
    _ = w (logDeriv2 D z) := one_mul _

theorem pairing_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (halfSymbol D δ (x * y) z - halfSymbol D δ x z - halfSymbol D δ y z) ≤ w (logDeriv2 D z) := by
  have e : halfSymbol D δ (x * y) z - halfSymbol D δ x z - halfSymbol D δ y z =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) * logDeriv2 D z := by
    unfold halfSymbol ArithmeticCore.ValuationComplexes.symbol logDeriv2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hb := hap.mul x y
  rw [Nat.cast_ofNat] at hb
  have hpos : 0 < w (2 * (x * y)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero h2 (mul_ne_zero hx hy)))
  rw [e, map_mul, map_div₀]
  calc _ ≤ 1 * w (logDeriv2 D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 (by rw [map_mul, map_mul]; exact hb)) le_rfl
    _ = w (logDeriv2 D z) := one_mul _

theorem pairing_quotient_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) : halfSymbol D δ x y = -halfSymbol D δ y x := by
  unfold halfSymbol ArithmeticCore.ValuationComplexes.symbol
  rw [mul_comm y x]
  ring

theorem pairing_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : F) : halfSymbol D δ x x = 0 := by
  unfold halfSymbol ArithmeticCore.ValuationComplexes.symbol
  simp

theorem pairing_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem pairing_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x * y) = logDeriv2 D x + logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem valuation_difference_le_of_bounds {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (m : Γ)
    (h : w (x - y) ≤ m) : w x ≤ max (w y) m := by
  have e : x = y + (x - y) := by ring
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl h)

theorem fine_pairing_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (-1 * g) (-1 * h) - halfSymbol D δ g h) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hY : -1 * h ≠ 0 := mul_ne_zero hn1 hh
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hδ1 := approximation_product_bound w δ hap
  have ho : w (logDeriv2 D (-1 * h)) = w (logDeriv2 D h) := by rw [neg_one_mul, pairing_scale_bound]
  have d1 := pairing_product_bound D w δ hap h2 (-1) g (-1 * h) hn1 hg hY
  have c1 := pairing_coordinate_bound D w δ h2 (-1) (-1 * h) hn1 hY hD1 hw1 hδ1
  have d2 := pairing_product_bound D w δ hap h2 (-1) h g hn1 hh hg
  have c2 := pairing_coordinate_bound D w δ h2 (-1) g hn1 hg hD1 hw1 hδ1
  have a1 := pairing_quotient_bound D δ g (-1 * h)
  have a2 := pairing_quotient_bound D δ h g
  rw [ho] at d1 c1
  have e : halfSymbol D δ (-1 * g) (-1 * h) - halfSymbol D δ g h =
      (halfSymbol D δ (-1 * g) (-1 * h) - halfSymbol D δ (-1) (-1 * h) - halfSymbol D δ g (-1 * h)) +
        halfSymbol D δ (-1) (-1 * h) - (halfSymbol D δ (-1 * h) g - halfSymbol D δ (-1) g - halfSymbol D δ h g) -
        halfSymbol D δ (-1) g := by
    linear_combination a1 - a2
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact d1.trans (le_max_right _ _)
  · exact c1.trans (le_max_right _ _)
  · exact d2.trans (le_max_left _ _)
  · exact c2.trans (le_max_left _ _)

theorem fine_pairing_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (-1 * g⁻¹) (h * g⁻¹) + halfSymbol D δ g h) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hgi : g⁻¹ ≠ 0 := inv_ne_zero hg
  have hW : h * g⁻¹ ≠ 0 := mul_ne_zero hh hgi
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hYw : w (1 : F) = 1 := map_one w
  have hBlockInv : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
    have := pairing_max_bound D g g⁻¹ hg hgi
    rw [mul_inv_cancel₀ hg] at this
    have h0 : logDeriv2 D (1 : F) = 0 := by unfold logDeriv2; simp
    linear_combination -this + h0
  have hValBlockInv : w (logDeriv2 D g⁻¹) = w (logDeriv2 D g) := by rw [hBlockInv, Valuation.map_neg]
  have hBlockMulInv : w (logDeriv2 D (h * g⁻¹)) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) := by
    rw [pairing_max_bound D h g⁻¹ hh hgi, hBlockInv, ← sub_eq_add_neg, max_comm]
    exact Valuation.map_sub w _ _
  have A1 := pairing_product_bound D w δ hap h2 (-1) g⁻¹ (h * g⁻¹) hn1 hgi hW
  have hBOne := pairing_coordinate_bound D w δ h2 (-1) (h * g⁻¹) hn1 hW hD1 hw1
    (approximation_product_bound w δ hap)
  have A2 := pairing_product_bound D w δ hap h2 h g⁻¹ g⁻¹ hh hgi hgi
  have hHost := pairing_product_bound D w δ hap h2 g⁻¹ g h hgi hg hh
  have hInitialBound3 := pairing_coordinate_bound D w δ h2 1 h one_ne_zero hh (Derivation.map_one_eq_zero D) hYw
    (approximation_quotient_bound w δ hap)
  have s1 := pairing_quotient_bound D δ g⁻¹ (h * g⁻¹)
  have s2 := pairing_quotient_bound D δ h g⁻¹
  have hSumEstimate3 := pairing_error_bound D δ g⁻¹
  have hFrame6 : halfSymbol D δ (g⁻¹ * g) h = halfSymbol D δ 1 h := by rw [inv_mul_cancel₀ hg]
  rw [hValBlockInv] at A2
  have e : halfSymbol D δ (-1 * g⁻¹) (h * g⁻¹) + halfSymbol D δ g h =
      (halfSymbol D δ (-1 * g⁻¹) (h * g⁻¹) - halfSymbol D δ (-1) (h * g⁻¹) - halfSymbol D δ g⁻¹ (h * g⁻¹)) +
        halfSymbol D δ (-1) (h * g⁻¹) - (halfSymbol D δ (h * g⁻¹) g⁻¹ - halfSymbol D δ h g⁻¹ - halfSymbol D δ g⁻¹ g⁻¹) +
        halfSymbol D δ 1 h - (halfSymbol D δ (g⁻¹ * g) h - halfSymbol D δ g⁻¹ h - halfSymbol D δ g h) := by
    linear_combination s1 - s2 - hSumEstimate3 + hFrame6
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_
  · exact A1.trans hBlockMulInv
  · exact hBOne.trans hBlockMulInv
  · exact A2.trans (le_max_left _ _)
  · exact hInitialBound3.trans (le_max_right _ _)
  · exact hHost.trans (le_max_right _ _)

theorem fine_pairing_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticCorrectionBounds w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (m : Γ) (hj : w (halfSymbol D δ g h) ≤ m) (hgm : w (logDeriv2 D g) ≤ m)
    (hhProp : w (logDeriv2 D h) ≤ m) : w (quadraticSymbol D δ q g h) ≤ m ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx)))).2
      (hfr.bound x)
  have hsq : ∀ x : F, w x ≤ m → w (x ^ 2) ≤ m ^ 2 := fun x hx => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 2
  unfold quadraticSymbol
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact hsq _ hj
  · rw [map_mul]
    exact (mul_le_mul' (hq g hg) (hsq _ hhProp)).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' (hq h hh) (hsq _ hgm)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hgm hhProp

theorem coordinate_sup_bound_of_sum {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : ∑ i, v i = 0) (h0 : w (v 0) = n746359 w v)
    (hn : ¬ (w (v 0 + v 1) < w (v 1) ∧ w (v 0 + v 1) < w (v 3))) :
    max (w (v 2)) (w (v 3)) ≤ w (v 0 + v 1) := by
  have hle : ∀ k, w (v k) ≤ w (v 0) := fun k => h0 ▸ valuation_le_coord_max2 w v k
  have e : v 0 + v 1 = -(v 2 + v 3) := by
    rw [Fin.sum_univ_four] at hsum
    linear_combination hsum
  rcases lt_or_eq_of_le (hle 1) with h1 | h1
  · rw [Valuation.map_add_eq_of_lt_left w h1]
    exact max_le (hle 2) (hle 3)
  · by_cases hb : w (v 0 + v 1) < w (v 1)
    · have h3 : w (v 3) ≤ w (v 0 + v 1) := le_of_not_gt fun h => hn ⟨hb, h⟩
      rcases le_or_gt (w (v 2)) (w (v 3)) with h23 | h23
      · exact max_le (h23.trans h3) h3
      · rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w h23]
        exact max_le le_rfl h23.le
    · have hb' : w (v 1) ≤ w (v 0 + v 1) := le_of_not_gt hb
      exact max_le ((hle 2).trans (h1.symm.le.trans hb')) ((hle 3).trans (h1.symm.le.trans hb'))

theorem power_bound_of_two_upper_bounds (p c e n : Γ) (hpe : p ≤ e) (hpn : p ≤ n) (hc : c ≤ 1) :
    p ^ 2 * c ^ 2 ≤ e * n := by
  calc p ^ 2 * c ^ 2 ≤ p ^ 2 * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hc)
    _ = p * p := by rw [mul_one, sq]
    _ ≤ e * n := mul_le_mul' hpe hpn

theorem scaled_power_bound_of_nonzero (p c e s b : Γ) (hs : s ≠ 0) (hp : p ≤ e) (hc : c ≤ s) (hb : s ≤ b) :
    p ^ 2 * c ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
  rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hs))]
  calc p ^ 2 * c ^ 2 * s ^ 5 ≤ e ^ 2 * s ^ 2 * s ^ 5 :=
        mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le hp 2)
          (pow_le_pow_left₀ zero_le hc 2)) le_rfl
    _ = s ^ 7 * e ^ 2 := by rw [mul_assoc, ← pow_add, mul_comm]
    _ ≤ b ^ 7 * e ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le hb 7) le_rfl

theorem seventh_le_max_of_max_sq_bound (X A B C J : Γ) (h : X ≤ max (max A B) (J ^ 2)) :
    X ^ 7 ≤ max (max (A ^ 7) (B ^ 7)) (max C (J ^ 14)) := by
  rcases le_max_iff.1 h with h | h
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left₀ zero_le h 7))
    · exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left₀ zero_le h 7))
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
    exact pow_le_pow_left₀ zero_le h 7


theorem fine_coordinate_initial_estimate : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q =>
    ∀ i, o153732 D w (permutePairing i u) < f670928 D w u →
    (∀ j, ¬ LocalConfiguration D w (permutePairing j u)) → w (u 0) = n746359 w u →
    nu2 w u (auxiliaryExpression D δ q u / u 0) ≤ localValuationBound D w δ (permutePairing i u) := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q _ hap hfr i hi hnn h0
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e, _root_.map_ne_zero]
    exact two_ne_zero
  have hNonzero := hu.ne
  have hZeroAux : u 0 ≠ 0 := hNonzero 0
  have hPair2 : u 1 ≠ 0 := hNonzero 1
  have hLt03 : u 3 ≠ 0 := hNonzero 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hNonzero 1)) (hNonzero 3)
  have hhAux : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hNonzero 2)) (hNonzero 3)
  have hom1 : logDeriv2 D (-u 1 / u 3) = logDeriv2 D (u 1 / u 3) := by rw [neg_div, pairing_scale_bound]
  have hom2 : logDeriv2 D (-u 2 / u 3) = logDeriv2 D (u 2 / u 3) := by rw [neg_div, pairing_scale_bound]
  have hpp : ∀ a b, pp D w u a b = w (u a * u b * logDeriv2 D (u a / u b) ^ 7 / u 0 ^ 2) := by
    intro a b
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [← h0, map_div₀, map_pow]
  have hPPLe : ∀ a b, pp D w u a b ≤ f670928 D w u := by
    intro a b
    unfold ArithmeticCore.DiophantineExamples.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((a, b) : Fin 4 × Fin 4))
  have hProdFour : ∏ k, u k = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have hsplit : ∀ (x : F) (a b c : Fin 4), ∏ k, u k = u 0 * u a * u b * u c →
      w ((∏ k, u k) ^ 2 * (x ^ 2 / u 0) ^ 7 / u 0) =
        w (u a * u b * x ^ 7 / u 0 ^ 2) ^ 2 * w (u c / u 0) ^ 2 := by
    intro x a b c hp
    rw [hp, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hc1 : ∀ c, w (u c / u 0) ≤ 1 := by
    intro c
    rw [map_div₀, h0]
    exact (div_le_one₀ (zero_lt_iff.2 (h0 ▸ (Valuation.ne_zero_iff w).2 hZeroAux))).2 (valuation_le_coord_max2 w u c)
  have hX : ∀ y : F, w (auxiliaryExpression D δ q u) ≤ w y →
      w ((∏ k, u k) ^ 2 * (auxiliaryExpression D δ q u / u 0) ^ 7 / u 0) ≤
        w ((∏ k, u k) ^ 2 * (y / u 0) ^ 7 / u 0) := by
    intro y hy
    simp only [map_mul, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_right hy zero_le) 7)) zero_le
  have hNz2 : permutePairing i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have hSqrtPos : NondegenerateSolution D (permutePairing i u) := matched_basic_comp_perm7 D u hu (Equiv.swap 1 i.succ)
  have hMinEq : n746359 w (permutePairing i u) = n746359 w u := coord_max_comp_perm6 w u (Equiv.swap 1 i.succ)
  have hFEq7 : f670928 D w (permutePairing i u) = f670928 D w u := pair_max_comp_perm4 D w u (Equiv.swap 1 i.succ)
  have hProdEq13 : ∏ k, permutePairing i u k = ∏ k, u k := by
    simp only [permutePairing, Function.comp_apply]
    exact Equiv.prod_comp _ u
  have hjs : symbolOrMinorSize D w δ (permutePairing i u) = normalizedRankWeight D w δ (permutePairing i u) := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_neg (hnn i), if_pos (by rw [hNz2, hMinEq, h0])]
  have hbe := coordinate_sup_bound_of_sum w (permutePairing i u) hSqrtPos.eq (by rw [hNz2, hMinEq, h0])
    (fun hb => hnn i ⟨hi.trans_eq hFEq7.symm, hb⟩)
  have hsne : pairMaxRatio w (permutePairing i u) ≠ 0 := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    refine div_ne_zero (ne_of_gt (lt_min ?_ ?_)) ?_
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hSqrtPos.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hSqrtPos.ne 2)))
    · rw [hMinEq, ← h0]
      exact (Valuation.ne_zero_iff w).2 hZeroAux
  have hsb : pairMaxRatio w (permutePairing i u) ≤ w (permutePairing i u 0 + permutePairing i u 1) / n746359 w (permutePairing i u) := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans hbe) zero_le
  have hcs : ∀ c : Fin 4, w (u c) ≤ max (w (permutePairing i u 2)) (w (permutePairing i u 3)) →
      w (u c / u 0) ≤ pairMaxRatio w (permutePairing i u) := by
    intro c hc
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [map_div₀, h0, ← hMinEq]
    refine div_le_div_of_nonneg_right (le_min ?_ hc) zero_le
    rw [hNz2]
    exact le_max_of_le_left ((valuation_le_coord_max2 w u c).trans h0.symm.le)
  have hjk : normalizedRankWeight D w δ (permutePairing i u) ^ 2 = w ((∏ k, u k) ^ 2 *
      (halfSymbol D δ (permutePairing i u 1 / permutePairing i u 3) (permutePairing i u 2 / permutePairing i u 3) ^ 2 /
          u 0) ^ 7 / u 0) := by
    unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight
    rw [hProdEq13, hMinEq, ← h0, ← map_pow, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have hCases : w (halfSymbol D δ (-u 1 / u 3) (-u 2 / u 3)) ≤
        max (w (halfSymbol D δ (permutePairing i u 1 / permutePairing i u 3) (permutePairing i u 2 / permutePairing i u 3)))
          (max (w (logDeriv2 D (-u 1 / u 3))) (w (logDeriv2 D (-u 2 / u 3)))) ∧
      w ((∏ k, u k) ^ 2 * (logDeriv2 D (-u 1 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (f670928 D w u * o153732 D w (permutePairing i u))
          ((w (permutePairing i u 0 + permutePairing i u 1) / n746359 w (permutePairing i u)) ^ 7 * f670928 D w u ^ 2 /
            pairMaxRatio w (permutePairing i u) ^ 5) ∧
      w ((∏ k, u k) ^ 2 * (logDeriv2 D (-u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (f670928 D w u * o153732 D w (permutePairing i u))
          ((w (permutePairing i u 0 + permutePairing i u 1) / n746359 w (permutePairing i u)) ^ 7 * f670928 D w u ^ 2 /
            pairMaxRatio w (permutePairing i u) ^ 5) := by
    have hT1 := hsplit (logDeriv2 D (-u 1 / u 3)) 1 3 2 (by rw [hProdFour]; ring)
    have hUpperBound := hsplit (logDeriv2 D (-u 2 / u 3)) 2 3 1 (by rw [hProdFour]; ring)
    have hqLower : w (u 1 * u 3 * logDeriv2 D (-u 1 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 1 3 := by
      rw [hom1, hpp]
    have hTwoLe7 : w (u 2 * u 3 * logDeriv2 D (-u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      rw [hom2, hpp]
    rw [hqLower] at hT1
    rw [hTwoLe7] at hUpperBound
    rw [hT1, hUpperBound]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have c1 : permutePairing 0 u 1 = u 1 := rfl
      have c2 : permutePairing 0 u 2 = u 2 := rfl
      have finiteness_branch_of_auxiliary_results : permutePairing 0 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, finiteness_branch_of_auxiliary_results, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring]
        apply valuation_difference_le_of_bounds
        rw [Valuation.map_sub_swap]
        exact fine_pairing_bound D w δ hap hTwoNe2 _ _ hg hhAux
      · refine le_max_of_le_right (scaled_power_bound_of_nonzero _ _ _ _ _ hsne (hPPLe 1 3) (hcs 2 ?_) hsb)
        rw [c2, finiteness_branch_of_auxiliary_results]
        exact le_max_left _ _
      · refine le_max_of_le_left (power_bound_of_two_upper_bounds _ _ _ _ (hPPLe 2 3) ?_ (hc1 1))
        unfold ArithmeticCore.DiophantineExamples.o153732
        rw [fine_coordinates_zero]
        exact le_max_right _ _
    · have c1 : permutePairing 1 u 1 = u 2 := rfl
      have c2 : permutePairing 1 u 2 = u 1 := rfl
      have finiteness_branch_of_auxiliary_results : permutePairing 1 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, finiteness_branch_of_auxiliary_results, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring,
          pairing_quotient_bound D δ (-1 * (-u 2 / u 3)), Valuation.map_neg]
        apply valuation_difference_le_of_bounds
        rw [Valuation.map_sub_swap]
        exact fine_pairing_bound D w δ hap hTwoNe2 _ _ hg hhAux
      · refine le_max_of_le_left (power_bound_of_two_upper_bounds _ _ _ _ (hPPLe 1 3) ?_ (hc1 2))
        unfold ArithmeticCore.DiophantineExamples.o153732
        exact le_max_of_le_right (le_of_eq (pp_comp_perm3 D w u (Equiv.swap 1 (Fin.succ 1)) 2 3).symm)
      · refine le_max_of_le_right (scaled_power_bound_of_nonzero _ _ _ _ _ hsne (hPPLe 2 3) (hcs 1 ?_) hsb)
        rw [c2, finiteness_branch_of_auxiliary_results]
        exact le_max_left _ _
    · have c1 : permutePairing 2 u 1 = u 3 := rfl
      have c2 : permutePairing 2 u 2 = u 2 := rfl
      have finiteness_branch_of_auxiliary_results : permutePairing 2 u 3 = u 1 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, finiteness_branch_of_auxiliary_results, show u 3 / u 1 = -1 * (-u 1 / u 3)⁻¹ by field_simp,
          show u 2 / u 1 = (-u 2 / u 3) * (-u 1 / u 3)⁻¹ by field_simp,
          ← Valuation.map_neg w (halfSymbol D δ (-1 * (-u 1 / u 3)⁻¹) _)]
        apply valuation_difference_le_of_bounds
        rw [sub_neg_eq_add, add_comm]
        exact fine_pairing_product_bound D w δ hap hTwoNe2 _ _ hg hhAux
      · refine le_max_of_le_right (scaled_power_bound_of_nonzero _ _ _ _ _ hsne (hPPLe 1 3) (hcs 2 ?_) hsb)
        rw [c2, finiteness_branch_of_auxiliary_results]
        exact le_max_left _ _
      · refine le_max_of_le_right (scaled_power_bound_of_nonzero _ _ _ _ _ hsne (hPPLe 2 3) (hcs 1 ?_) hsb)
        rw [c2, finiteness_branch_of_auxiliary_results]
        exact le_max_right _ _
  obtain ⟨hJ3, hT1, hUpperBound⟩ := hCases
  have hm := fine_pairing_scale_bound D w δ q hfr _ _ hg hhAux _ hJ3
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have hHeightBound3 : auxiliaryExpression D δ q u = quadraticSymbol D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  rw [← hHeightBound3] at hm
  have hBAux2 : w ((∏ k, u k) ^ 2 * (auxiliaryExpression D δ q u / u 0) ^ 7 / u 0) ≤
      max (max (f670928 D w u * o153732 D w (permutePairing i u))
        ((w (permutePairing i u 0 + permutePairing i u 1) / n746359 w (permutePairing i u)) ^ 7 * f670928 D w u ^ 2 /
          pairMaxRatio w (permutePairing i u) ^ 5)) (normalizedRankWeight D w δ (permutePairing i u) ^ 2) := by
    rcases max_choice (w (halfSymbol D δ (permutePairing i u 1 / permutePairing i u 3) (permutePairing i u 2 / permutePairing i u 3)))
      (max (w (logDeriv2 D (-u 1 / u 3))) (w (logDeriv2 D (-u 2 / u 3)))) with hc | hc
    · rw [hc, ← map_pow] at hm
      exact le_max_of_le_right ((hX _ hm).trans hjk.symm.le)
    · rw [hc] at hm
      rcases max_choice (w (logDeriv2 D (-u 1 / u 3))) (w (logDeriv2 D (-u 2 / u 3))) with hc' | hc'
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans hT1)
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans hUpperBound)
  unfold ArithmeticCore.DiophantineExamples.nu2 ArithmeticCore.DiophantineExamples.localValuationBound
  rw [hFEq7, hjs]
  exact seventh_le_max_of_max_sq_bound _ _ _ _ _ hBAux2

theorem normalized_pairing_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem normalized_pairing_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem normalized_pairing_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (hNonzero : ∀ i, u i ≠ 0) :
    u 0 * logDeriv2 D (u 0 / u 3) + u 1 * logDeriv2 D (u 1 / u 3) + u 2 * logDeriv2 D (u 2 / u 3) = 0 := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have h3 := hNonzero 3
  have e : ∀ k, u k * logDeriv2 D (u k / u 3) = D (u k) - u k * D (u 3) / u 3 := by
    intro k
    have hk := hNonzero k
    unfold logDeriv2
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [e, e, e]
  field_simp
  linear_combination u 3 * hD - D (u 3) * h4

theorem normalized_pairing_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    halfSymbol D δ g h = δ g / (2 * g) * logDeriv2 D h - δ h / (2 * h) * logDeriv2 D g := by
  unfold halfSymbol symbol logDeriv2
  field_simp

theorem approximation_neg_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  rw [Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem approximation_sub_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h)) ≤ 1 := by
  have e : δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h) =
      (δ (g * h) - g * δ h - h * δ g) / (2 * g * h) := by
    field_simp
    ring
  have hp : 0 < w (2 * g * h) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, hh, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul, map_mul, mul_assoc]
  simpa using hap.mul g h

theorem approximation_mul_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ (-g) / (2 * -g) - δ g / (2 * g)) ≤ 1 := by
  have e : δ (-g) / (2 * -g) - δ g / (2 * g) = (δ (g + -g) - δ g - δ (-g)) / (2 * g) := by
    rw [add_neg_cancel, approximation_neg_bound w δ hap]
    field_simp
    ring
  have hp : 0 < w (2 * g) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul]
  simpa using hap.add g (-g)

theorem approximation_div_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) : w (δ 1 / (2 * 1)) ≤ 1 := by
  have e : δ 1 / (2 * 1) = -(δ (1 * 1) - 1 * δ 1 - 1 * δ 1) / 2 := by
    field_simp
    ring
  have hp : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [e, map_div₀, div_le_one₀ hp, Valuation.map_neg]
  simpa using hap.mul 1 1

theorem approximation_square_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) ≤ 1 := by
  have h1 := approximation_sub_bound w δ hap h2 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h1
  have e : δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g) =
      δ 1 / (2 * 1) - (δ 1 / (2 * 1) - δ g / (2 * g) - δ g⁻¹ / (2 * g⁻¹)) := by ring
  rw [e]
  exact Valuation.map_sub_le w (approximation_div_error_bound w δ hap h2) h1

theorem valuation_perturbation_bound {F : Type} [Field F] (w : Valuation F Γ) {e x : F} (he : w e ≤ 1) :
    w (e * x) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_left' he

theorem block_vector_sum_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (-g) (-h) - halfSymbol D δ g h) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) := by
  rw [normalized_pairing_scale_bound D δ (neg_ne_zero.2 hg) (neg_ne_zero.2 hh), normalized_pairing_scale_bound D δ hg hh,
    normalized_pairing_product_bound, normalized_pairing_product_bound]
  have e : δ (-g) / (2 * -g) * logDeriv2 D h - δ (-h) / (2 * -h) * logDeriv2 D g -
      (δ g / (2 * g) * logDeriv2 D h - δ h / (2 * h) * logDeriv2 D g) =
      (δ (-g) / (2 * -g) - δ g / (2 * g)) * logDeriv2 D h -
        (δ (-h) / (2 * -h) - δ h / (2 * h)) * logDeriv2 D g := by ring
  rw [e, max_comm]
  exact Valuation.map_sub_le w
    ((valuation_perturbation_bound w (approximation_mul_error_bound w δ hap h2 hg)).trans (le_max_left _ _))
    ((valuation_perturbation_bound w (approximation_mul_error_bound w δ hap h2 hh)).trans (le_max_right _ _))

theorem block_vector_sub_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ g⁻¹ (h / g) + halfSymbol D δ g h) ≤ max (w (logDeriv2 D (h / g))) (w (logDeriv2 D g)) := by
  have hoLeOne : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
    unfold logDeriv2
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have hScaledBound3 : logDeriv2 D (h / g) = logDeriv2 D h - logDeriv2 D g := by
    rw [div_eq_mul_inv, normalized_pairing_bound D hh (inv_ne_zero hg), hoLeOne]
    ring
  have key : halfSymbol D δ g⁻¹ (h / g) + halfSymbol D δ g h =
      (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) * logDeriv2 D (h / g) +
        ((δ (h * g⁻¹) / (2 * (h * g⁻¹)) - δ h / (2 * h) - δ g⁻¹ / (2 * g⁻¹)) +
          (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g))) * logDeriv2 D g := by
    rw [normalized_pairing_scale_bound D δ (inv_ne_zero hg) (div_ne_zero hh hg), normalized_pairing_scale_bound D δ hg hh,
      hoLeOne, hScaledBound3, ← div_eq_mul_inv]
    ring_nf
  rw [key]
  have hi := approximation_square_bound w δ hap h2 hg
  exact Valuation.map_add_le w
    ((valuation_perturbation_bound w hi).trans (le_max_left _ _))
    ((valuation_perturbation_bound w (Valuation.map_add_le w
      (approximation_sub_bound w δ hap h2 hh (inv_ne_zero hg)) hi)).trans (le_max_right _ _))

theorem block_vector_mul_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = n746359 w u) (i j : Fin 4) :
    pp D w u i j = w (u i / u 3 * (u j / u 3) * logDeriv2 D (u i / u j) ^ 7) := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [← h3, ← map_pow, ← map_div₀]
  congr 1
  have := hNonzero 3
  field_simp

theorem block_vector_div_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j ≤ f670928 D w u := by
  unfold ArithmeticCore.DiophantineExamples.f670928
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem valuation_scaled_sum_bound2 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (hx : w (c * x ^ 7) ≤ M) (hy : w (c * y ^ 7) ≤ M) : w (c * (x + y) ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hx hy ⊢
  rcases le_total (w x) (w y) with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le h le_rfl)) 7)).trans hy
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le le_rfl h)) 7)).trans hx

theorem valuation_scaled_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (h : w x ≤ w y) (hy : w (c * y ^ 7) ≤ M) : w (c * x ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hy ⊢
  exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hy

theorem valuation_weighted_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (k a b x y : F) (s e M : Γ)
    (hk : w k ≤ 1) (ha : w a ≤ s) (hb : w b ≤ s) (hx : w x ≤ e) (hy : w y ≤ e)
    (hM : (s * e) ^ 2 ≤ M) : w (k * (a * x) * (b * y)) ≤ M := by
  rw [map_mul, map_mul, map_mul, map_mul]
  refine le_trans ?_ hM
  rw [sq]
  calc w k * (w a * w x) * (w b * w y) ≤ 1 * (s * e) * (s * e) :=
        mul_le_mul' (mul_le_mul' hk (mul_le_mul' ha hx)) (mul_le_mul' hb hy)
    _ = s * e * (s * e) := by rw [one_mul]

theorem pairing_block_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (hfr : QuadraticCorrectionBounds w δ q) (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * f670928 D w u) ^ 2 ≤ M)
    (h5 : pp D w u 1 3 * pp D w u 0 1 ≤ M) (h6 : pp D w u 1 3 * pp D w u 2 3 ≤ M)
    (hIndexJ : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * halfSymbol D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ^ 7) ≤ M) :
    nu2 w u (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) ≤
      M ^ 7 := by
  have hNonzero := hu.ne
  have n0 := hNonzero 0
  have n1 := hNonzero 1
  have hFirstBound4 := hNonzero 2
  have sampleDegrees := hNonzero 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 sampleDegrees
  have hY : w (u 3 / u 2) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 sampleDegrees)), h3]
    exact valuation_le_coord_max2 w u k
  have hpp := block_vector_mul_estimate D w u hNonzero h3
  have hep := block_vector_div_estimate D w u
  have hHeightBound3 : auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) = quadraticSymbol D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    unfold auxiliaryExpression
    simp [Equiv.swap_apply_of_ne_of_ne]
  have hoLeOne : logDeriv2 D (-u 1 / u 3) = logDeriv2 D (u 1 / u 3) := by rw [neg_div, normalized_pairing_product_bound]
  have hONonneg : logDeriv2 D (-u 0 / u 3) = logDeriv2 D (u 0 / u 3) := by rw [neg_div, normalized_pairing_product_bound]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (pow_ne_zero 2 hg))),
      map_pow]
    exact hfr.bound g
  have hg1 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) sampleDegrees
  have hg0 : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) sampleDegrees
  have hE : u 3 * (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) =
      u 0 / u 3 * halfSymbol D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * logDeriv2 D (u 0 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * logDeriv2 D (u 1 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 3)) * (u 3 / u 2) ^ 2 +
      logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) * (u 3 / u 2) +
      logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3) * (u 3 / u 2) := by
    rw [hHeightBound3]
    unfold quadraticSymbol sumLogDerivRatios
    rw [hoLeOne, hONonneg]
    field_simp
    ring
  have hc : (∏ i, u i) ^ 2 * (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 3 * (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) /
        u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2)) ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  unfold nu2
  refine pow_le_pow_left' ?_ 7
  rw [hc, hE]
  have hMulBound24 : w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le (hle 0)
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * logDeriv2 D (u i / u j) ^ 7) ≤ f670928 D w u := by
    intro i j
    rw [← hpp]
    exact hep i j
  refine valuation_scaled_sum_bound2 w _ _ _ M (valuation_scaled_sum_bound2 w _ _ _ M
    (valuation_scaled_sum_bound2 w _ _ _ M (valuation_scaled_sum_bound2 w _ _ _ M
    (valuation_scaled_sum_bound2 w _ _ _ M ?_ ?_) ?_) ?_) ?_) ?_
  · refine valuation_scaled_difference_bound w _ _ _ M (le_of_eq ?_) hIndexJ
    rw [Valuation.map_mul w (u 0 / u 3 * halfSymbol D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ((u 3 / u 2) ^ 2),
      map_pow, hY, one_pow, mul_one]
  · have e1 : u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * logDeriv2 D (u 0 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
          (u 0 / u 3 * logDeriv2 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine valuation_scaled_difference_bound w _ _ (u 0 / u 3 * logDeriv2 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact valuation_perturbation_bound w (hq _ hg1)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * logDeriv2 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * logDeriv2 D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * logDeriv2 D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact valuation_weighted_pair_bound w _ _ _ _ _ s _ M hMulBound24 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e1 : u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * logDeriv2 D (u 1 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 *
          (u 0 / u 3 * logDeriv2 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine valuation_scaled_difference_bound w _ _ (u 0 / u 3 * logDeriv2 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact valuation_perturbation_bound w (hq _ hg0)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * logDeriv2 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * logDeriv2 D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * logDeriv2 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact valuation_weighted_pair_bound w _ _ _ _ _ s _ M hMulBound24 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 3)) * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * logDeriv2 D (u 0 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * logDeriv2 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact valuation_weighted_pair_bound w _ _ _ _ _ s _ M hMulBound24 hs1 hs0 (hp 0 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) * (u 3 / u 2)) ^ 7 =
        (u 3 / u 2) ^ 5 * (u 1 / u 3 * (u 3 / u 3) * logDeriv2 D (u 1 / u 3) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * logDeriv2 D (u 0 / u 1) ^ 7) := by
      field_simp
    rw [e2, map_mul, map_mul, map_pow, hY, one_pow, one_mul, ← hpp, ← hpp]
    exact h5
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3) * (u 3 / u 2)) ^ 7 =
        u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6 *
          ((u 1 / u 3 * (u 3 / u 3) * logDeriv2 D (u 1 / u 3) ^ 7) *
          (u 2 / u 3 * (u 3 / u 3) * logDeriv2 D (u 2 / u 3) ^ 7)) := by
      field_simp
    have hk : w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ≤ 1 := by
      rw [map_mul, map_mul, map_pow, hY, one_pow, mul_one]
      exact mul_le_one' (hle 0) (hle 1)
    rw [e2]
    refine (valuation_perturbation_bound w hk).trans ?_
    rw [map_mul, ← hpp, ← hpp]
    exact h6

theorem pairing_block_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  by_cases hg : g = 0
  · simp [hg, logDeriv2]
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pairing_block_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) :
    pp D w u 0 1 = w (u 0 / u 3) * w (u 1 / u 3) * w (logDeriv2 D (u 0 / u 1)) ^ 7 ∧
    pp D w u 0 2 = w (u 0 / u 3) * w (logDeriv2 D (u 0 / u 2)) ^ 7 ∧
    pp D w u 0 3 = w (u 0 / u 3) * w (logDeriv2 D (u 0 / u 3)) ^ 7 ∧
    pp D w u 1 2 = w (u 1 / u 3) * w (logDeriv2 D (u 1 / u 2)) ^ 7 ∧
    pp D w u 1 3 = w (u 1 / u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7 ∧
    pp D w u 2 3 = w (logDeriv2 D (u 2 / u 3)) ^ 7 := by
  have hpp := block_vector_mul_estimate D w u hNonzero h3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (hNonzero 3)
  have hPowTwentyTwo : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hPowUpper4 : w (u 3 / u 3) = 1 := by rw [div_self (hNonzero 3), map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpp, map_mul, map_mul, map_pow] <;>
    simp only [hPowTwentyTwo, hPowUpper4, mul_one, one_mul]

theorem pairing_block_quotient_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], pairing_block_difference_bound,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem pairing_normalized_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [div_self (hNonzero i)]
  simp [logDeriv2]

theorem pairing_normalized_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    o153732 D w (permutePairing 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
  unfold ArithmeticCore.DiophantineExamples.o153732 permutePairing
  rw [pp_comp_perm3, pp_comp_perm3]
  simp [Equiv.swap_apply_of_ne_of_ne]

theorem pairing_scaled_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (h0 : w (u 0) < n746359 w u)
    (hi : o153732 D w (permutePairing 1 u) < f670928 D w u) : w (u 1) = n746359 w u := by
  have hNonzero := hu.ne
  have sampleDegrees := hNonzero 3
  have hFirstBound4 := hNonzero 2
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 sampleDegrees
  have hThreePLeOne : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 sampleDegrees)
  have hα : w (u 0 / u 3) < 1 := by rw [map_div₀, div_lt_one₀ hThreePLeOne, h3]; exact h0
  by_contra hb
  have hβ : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ hThreePLeOne, h3]
    exact lt_of_le_of_ne (valuation_le_coord_max2 w u 1) hb
  have hPos10 : 0 < f670928 D w u := lt_of_le_of_lt zero_le hi
  obtain ⟨hInvBounds, hPP02Le, error_zero_three_decomposition, kernel_inf_preserves_components, hPP13, hPP23Le⟩ :=
      pairing_block_product_bound D w u hNonzero h2 h3
  have hep := block_vector_div_estimate D w u
  rw [pairing_normalized_error_bound] at hi
  have hNondeg9 : pp D w u 0 2 < f670928 D w u := lt_of_le_of_lt (le_max_left _ _) hi
  have h13 : pp D w u 1 3 < f670928 D w u := lt_of_le_of_lt (le_max_right _ _) hi
  have hm : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
    intro x y hx hy
    rw [div_eq_mul_inv, normalized_pairing_bound D hx (inv_ne_zero hy), pairing_block_difference_bound]
    ring
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hNonzero k) sampleDegrees
  have hPair2 : pp D w u 0 1 < f670928 D w u := by
    have e : u 0 / u 1 = (u 0 / u 3) / (u 1 / u 3) := by field_simp
    have ho : w (logDeriv2 D (u 0 / u 1)) ≤ max (w (logDeriv2 D (u 0 / u 3))) (w (logDeriv2 D (u 1 / u 3))) := by
      rw [e, hm (hX 0) (hX 1)]
      exact Valuation.map_sub w _ _
    rw [hInvBounds]
    rcases le_max_iff.1 ho with h | h
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (logDeriv2 D (u 0 / u 1)) ^ 7
          ≤ w (u 1 / u 3) * (w (u 0 / u 3) * w (logDeriv2 D (u 0 / u 3)) ^ 7) := by
            rw [mul_comm (w (u 0 / u 3)), mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 1 / u 3) * f670928 D w u := by rw [← error_zero_three_decomposition]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left hPos10 hβ
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (logDeriv2 D (u 0 / u 1)) ^ 7
          ≤ w (u 0 / u 3) * (w (u 1 / u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7) := by
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 0 / u 3) * f670928 D w u := by rw [← hPP13]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left hPos10 hα
  have h23 : pp D w u 2 3 < f670928 D w u := by
    have hs := normalized_pairing_error_bound D u hu.eq hNonzero
    have hPowTwentyTwo : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
    have e : u 2 / u 3 * logDeriv2 D (u 2 / u 3) =
        -(u 0 / u 3 * logDeriv2 D (u 0 / u 3) + u 1 / u 3 * logDeriv2 D (u 1 / u 3)) := by
      field_simp
      linear_combination hs
    have ho : w (logDeriv2 D (u 2 / u 3)) ≤
        max (w (u 0 / u 3 * logDeriv2 D (u 0 / u 3))) (w (u 1 / u 3 * logDeriv2 D (u 1 / u 3))) := by
      have := congrArg w e
      rw [map_mul, hPowTwentyTwo, one_mul, Valuation.map_neg] at this
      rw [this]
      exact Valuation.map_add w _ _
    rw [hPP23Le]
    rcases le_max_iff.1 ho with h | h
    · calc w (logDeriv2 D (u 2 / u 3)) ^ 7
          ≤ w (u 0 / u 3) ^ 6 * (w (u 0 / u 3) * w (logDeriv2 D (u 0 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 0 / u 3) ^ 6 * f670928 D w u := by rw [← error_zero_three_decomposition]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left hPos10 (pow_lt_one₀ zero_le hα (by norm_num))
    · calc w (logDeriv2 D (u 2 / u 3)) ^ 7
          ≤ w (u 1 / u 3) ^ 6 * (w (u 1 / u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 1 / u 3) ^ 6 * f670928 D w u := by rw [← hPP13]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left hPos10 (pow_lt_one₀ zero_le hβ (by norm_num))
  have hLt03 : pp D w u 0 3 < f670928 D w u := by
    have e : u 0 / u 3 = u 0 / u 2 * (u 2 / u 3) := by field_simp
    have ho : w (logDeriv2 D (u 0 / u 3)) ≤ max (w (logDeriv2 D (u 0 / u 2))) (w (logDeriv2 D (u 2 / u 3))) := by
      rw [e, normalized_pairing_bound D (div_ne_zero (hNonzero 0) (hNonzero 2)) (hX 2)]
      exact Valuation.map_add w _ _
    rw [error_zero_three_decomposition]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [hPP02Le]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) hNondeg9
    · refine lt_of_le_of_lt ?_ h23
      rw [hPP23Le]
      exact (mul_le_mul' (le_of_lt hα) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have h12 : pp D w u 1 2 < f670928 D w u := by
    have e : u 1 / u 2 = u 1 / u 3 * (u 2 / u 3)⁻¹ := by field_simp
    have ho : w (logDeriv2 D (u 1 / u 2)) ≤ max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))) := by
      rw [e, normalized_pairing_bound D (hX 1) (inv_ne_zero (hX 2)), pairing_block_difference_bound, ← sub_eq_add_neg]
      exact Valuation.map_sub w _ _
    rw [kernel_inf_preserves_components]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [hPP13]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h13
    · refine lt_of_le_of_lt ?_ h23
      rw [hPP23Le]
      exact (mul_le_mul' (le_of_lt hβ) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have imported_bound_spec : ∀ a b, pp D w u a b < f670928 D w u := by
    have hs := pairing_block_quotient_bound D w u
    have hd := pairing_normalized_sum_bound D w u hNonzero
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | (rw [hd]; exact hPos10)
      | exact hPair2 | exact hNondeg9 | exact hLt03 | exact h12 | exact h13 | exact h23
      | (rw [hs]; first | exact hPair2 | exact hNondeg9 | exact hLt03 | exact h12 | exact h13 | exact h23)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have := imported_bound_spec c.1 c.2
  unfold ArithmeticCore.DiophantineExamples.f670928 at this
  rw [hc] at this
  exact lt_irrefl _ this

theorem pairing_combined_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * f670928 D w u) ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * logDeriv2 D (u 0 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * logDeriv2 D (u 1 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * logDeriv2 D (u 0 / u 2) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * logDeriv2 D (u 2 / u 3) ^ 2) ^ 7)
      ≤ M := by
  have hFirstBound4 := hNonzero 2
  have sampleDegrees := hNonzero 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 sampleDegrees
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : w (u 0 / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 sampleDegrees)), h3]
    exact valuation_le_coord_max2 w u 0
  have hpp := block_vector_mul_estimate D w u hNonzero h3
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * logDeriv2 D (u i / u j) ^ 7) ≤ f670928 D w u := by
    intro i j
    rw [← hpp]
    exact block_vector_div_estimate D w u i j
  have hMulBound24 : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * logDeriv2 D (u 0 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * logDeriv2 D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * logDeriv2 D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_weighted_pair_bound w _ _ _ _ _ s _ M hMulBound24 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * logDeriv2 D (u 1 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * logDeriv2 D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * logDeriv2 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_weighted_pair_bound w _ _ _ _ _ s _ M hMulBound24 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * logDeriv2 D (u 0 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * logDeriv2 D (u 0 / u 2) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * logDeriv2 D (u 0 / u 2) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_weighted_pair_bound w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 0 2) (hp 0 2) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * logDeriv2 D (u 2 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 8 *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * logDeriv2 D (u 2 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * logDeriv2 D (u 2 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_weighted_pair_bound w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 2 3) (hp 2 3) hM

theorem coordinate_pair_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hNonzero : ∀ i, u i ≠ 0) (z : F) (j M : Γ) (hle : w (u 0 / u 3) ≤ 1)
    (hz : w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ≤ j) (hM : j ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7) ≤ M := by
  have sampleDegrees := hNonzero 3
  have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7 =
      (u 0 / u 3) ^ 6 * (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2 := by
    field_simp
  rw [e, map_mul, map_pow, map_pow]
  calc w (u 0 / u 3) ^ 6 * w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2
      ≤ 1 * j ^ 2 := mul_le_mul' (pow_le_one₀ zero_le hle) (pow_le_pow_left' hz 2)
    _ ≤ M := by rw [one_mul]; exact hM

theorem valuation_scaled_pair_estimate {F : Type} [Field F] (w : Valuation F Γ) (c a z hOneLeZ2 topGram : F) (M : Γ)
    (h : w z ≤ max (w hOneLeZ2) (w topGram)) (h1 : w (c * (a * hOneLeZ2 ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * topGram ^ 2) ^ 7) ≤ M) : w (c * (a * z ^ 2) ^ 7) ≤ M := by
  have hm : ∀ y, w z ≤ w y → w (c * (a * y ^ 2) ^ 7) ≤ M → w (c * (a * z ^ 2) ^ 7) ≤ M := by
    intro y hy hy'
    refine valuation_scaled_difference_bound w c _ _ M ?_ hy'
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hy 2)
  rcases le_max_iff.1 h with h' | h'
  · exact hm hOneLeZ2 h' h1
  · exact hm topGram h' h2

theorem scaled_block_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = n746359 w u) (σ : Equiv.Perm (Fin 4)) :
    normalizedRankWeight D w δ (u ∘ σ) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      halfSymbol D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ^ 7) := by
  have sampleDegrees := hNonzero 3
  unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight
  rw [coord_max_comp_perm6, ← h3, ← map_pow, ← map_div₀]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u, Fin.prod_univ_four]
  field_simp

theorem scaled_block_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (x : Γ)
    (hx : x ≤ max (max (f670928 D w v * o153732 D w v)
      ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / pairMaxRatio w v ^ 5)) (symbolOrMinorSize D w δ v ^ 2)) :
    x ^ 7 ≤ localValuationBound D w δ v := by
  refine (pow_le_pow_left' hx 7).trans ?_
  unfold ArithmeticCore.DiophantineExamples.localValuationBound
  rcases le_total (max (f670928 D w v * o153732 D w v)
      ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / pairMaxRatio w v ^ 5)) (symbolOrMinorSize D w δ v ^ 2) with h | h
  · rw [max_eq_right h, ← pow_mul]
    exact le_max_of_le_right (le_max_right _ _)
  · rw [max_eq_left h]
    rcases le_total (f670928 D w v * o153732 D w v)
        ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / pairMaxRatio w v ^ 5) with h' | h'
    · rw [max_eq_right h']
      exact le_max_of_le_left (le_max_right _ _)
    · rw [max_eq_left h']
      exact le_max_of_le_left (le_max_left _ _)

theorem seventh_mul_sq_div_fifth {s e : Γ} (hs : s ≠ 0) : s ^ 7 * e ^ 2 / s ^ 5 = (s * e) ^ 2 := by
  rw [div_eq_iff (pow_ne_zero 5 hs), mul_pow, mul_right_comm (s ^ 2), ← pow_add]

theorem valuation_scaled_pair_square_bound {F : Type} [Field F] (w : Valuation F Γ)
    (c a z hOneLeZ2 topGram three_term_ratio_bound : F) (M : Γ)
    (h : w z ≤ max (w hOneLeZ2) (max (w topGram) (w three_term_ratio_bound))) (h1 : w (c * (a * hOneLeZ2 ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * topGram ^ 2) ^ 7) ≤ M) (h3 : w (c * (a * three_term_ratio_bound ^ 2) ^ 7) ≤ M) :
    w (c * (a * z ^ 2) ^ 7) ≤ M := by
  rcases le_max_iff.1 h with h' | h'
  · exact valuation_scaled_pair_estimate w c a z hOneLeZ2 hOneLeZ2 M (le_max_of_le_left h') h1 h1
  · exact valuation_scaled_pair_estimate w c a z topGram three_term_ratio_bound M h' h2 h3

theorem block_pair_square_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) :
    w (halfSymbol D δ (-u 1 / u 3) (-u 0 / u 3)) ≤ max (w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 0 / u 3)))) := by
  have hn := block_vector_sum_estimate D w δ hap h2 (div_ne_zero (hNonzero 1) (hNonzero 3))
    (div_ne_zero (hNonzero 0) (hNonzero 3))
  rw [← neg_div, ← neg_div] at hn
  rw [← sub_add_cancel (halfSymbol D δ (-u 1 / u 3) (-u 0 / u 3)) (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)),
    max_comm]
  exact Valuation.map_add w _ _ |>.trans (max_le_max hn le_rfl)

theorem block_error_square_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hTwoNe2 : (2 : F) ≠ 0)
    (hi : o153732 D w u < f670928 D w u) (hnn : ¬ LocalConfiguration D w u) (h0 : w (u 0) < n746359 w u)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) :
    nu2 w u (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) ≤
      localValuationBound D w δ u := by
  have hNonzero := hu.ne
  have n0 := hNonzero 0
  have n1 := hNonzero 1
  have sampleDegrees := hNonzero 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 sampleDegrees
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 sampleDegrees)), h3]
    exact valuation_le_coord_max2 w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hNonzero k) sampleDegrees
  have hep := block_vector_div_estimate D w u
  have hpp := block_vector_mul_estimate D w u hNonzero h3
  have hMaxBound : max (w (u 0)) (w (u 1)) ≤ n746359 w u := max_le (valuation_le_coord_max2 w u 0) (valuation_le_coord_max2 w u 1)
  have hbe : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle' : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    unfold LocalConfiguration at hnn
    push Not at hnn
    by_cases h31 : w (u 0 + u 1) < w (u 1)
    · exact le_antisymm hle' (hMaxBound.trans (h3 ▸ hnn hi h31))
    · push Not at h31
      rcases lt_or_ge (w (u 1)) (w (u 0)) with h | h
      · rw [Valuation.map_add_eq_of_lt_left w h, max_eq_left h.le]
      · rw [max_eq_right h]
        exact le_antisymm (hle'.trans (max_eq_right h).le) h31
  have hDegScale : pairMaxRatio w u = max (w (u 0)) (w (u 1)) / n746359 w u := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [h2, h3, max_self, min_eq_left hMaxBound]
  have hFourK : w (u 0 + u 1) / n746359 w u = pairMaxRatio w u := by rw [hDegScale, hbe]
  have hDegScaleNe : pairMaxRatio w u ≠ 0 := by
    rw [← hFourK]
    exact div_ne_zero ((Valuation.ne_zero_iff w).2 (hu.off 0 1 (by decide))) hN
  have hs : ∀ k, k = 0 ∨ k = 1 → w (u k / u 3) ≤ pairMaxRatio w u := by
    intro k hk
    rw [map_div₀, h3, hDegScale]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hjs : symbolOrMinorSize D w δ u = normalizedRankWeight D w δ (swapPairs3 u) := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_neg hnn, if_neg (ne_of_lt h0)]
  have hMaxSwap : swapPairs3 u = u ∘ ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)) := by
    funext k
    fin_cases k <;> simp [swapPairs3, Equiv.swap_apply_of_ne_of_ne]
  have hjk : symbolOrMinorSize D w δ u = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      halfSymbol D δ (u 3 / u 1) (u 0 / u 1) ^ 7) := by
    rw [hjs, hMaxSwap, scaled_block_pair_bound D w δ u hNonzero h3]
    rfl
  set M := max (max (f670928 D w u * o153732 D w u)
    ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5)) (symbolOrMinorSize D w δ u ^ 2) with hMDef
  have hM : (pairMaxRatio w u * f670928 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [hFourK, seventh_mul_sq_div_fifth hDegScaleNe]
  have hMaxLt : ∀ a b, a ≤ f670928 D w u → b ≤ o153732 D w u → a * b ≤ M := fun a b ha hb =>
    (mul_le_mul' ha hb).trans (le_max_of_le_left (le_max_left _ _))
  have hPair01Le : pp D w u 0 1 ≤ o153732 D w u := by unfold ArithmeticCore.DiophantineExamples.o153732; exact le_max_left _ _
  have hPair23Le2 : pp D w u 2 3 ≤ o153732 D w u := by unfold ArithmeticCore.DiophantineExamples.o153732; exact le_max_right _ _
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  obtain ⟨hPair03Estimate, frobenius_bounded, -, -⟩ := pairing_combined_error_bound D w u hNonzero h2 h3
      (pairMaxRatio w u) M (hs 0 (Or.inl rfl))
    (hs 1 (Or.inr rfl)) hM
  have gj := coordinate_pair_valuation_bound w u hNonzero (halfSymbol D δ (u 3 / u 1) (u 0 / u 1)) (symbolOrMinorSize D w δ u) M (hle 0)
    hjk.symm.le (le_max_right _ _)
  have ad_mem_grade : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * logDeriv2 D (u 0 / u 1) ^ 2) ^ 7) ≤ M := by
    have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * logDeriv2 D (u 0 / u 1) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * (u 1 / u 3) * logDeriv2 D (u 0 / u 1) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * logDeriv2 D (u 0 / u 1) ^ 7) := by
      field_simp
    have hk : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
      rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
      exact pow_le_one₀ zero_le (hle 0)
    rw [e, map_mul, map_mul, ← hpp 0 1]
    calc w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) * pp D w u 0 1 * pp D w u 0 1
        ≤ 1 * pp D w u 0 1 * pp D w u 0 1 := mul_le_mul' (mul_le_mul' hk le_rfl) le_rfl
      _ ≤ M := by rw [one_mul]; exact hMaxLt _ _ (hep 0 1) hPair01Le
  have hinv := block_vector_sub_estimate D w δ hap hTwoNe2 (hX 1) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ sampleDegrees] at hinv
  have hJ2 : w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (halfSymbol D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (logDeriv2 D (u 0 / u 1))) (w (logDeriv2 D (u 1 / u 3)))) := by
    rw [← add_sub_cancel_left (halfSymbol D δ (u 3 / u 1) (u 0 / u 1)) (halfSymbol D δ (u 1 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have hFixX := valuation_scaled_pair_square_bound w _ _ _ _ _ _ M hJ2 gj ad_mem_grade frobenius_bounded
  have hAdjacentPair := valuation_scaled_pair_square_bound w _ _ _ _ _ _ M (block_pair_square_bound D w δ hap hTwoNe2 u hNonzero)
    hFixX frobenius_bounded hPair03Estimate
  exact (pairing_block_sum_bound D u hu w δ q hfr h2 h3 (pairMaxRatio w u) M (hs 0 (Or.inl rfl)) (hs 1 (Or.inr rfl))
    hM (hMaxLt _ _ (hep 1 3) hPair01Le) (hMaxLt _ _ (hep 1 3) hPair23Le2) hAdjacentPair).trans
    (scaled_block_error_bound D w δ u M le_rfl)

theorem fine_coordinate_square_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hTwoNe2 : (2 : F) ≠ 0)
    (hnn : ¬ LocalConfiguration D w (permutePairing 2 u)) (h0 : w (u 0) < n746359 w u)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) :
    nu2 w u (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) ≤
      localValuationBound D w δ (permutePairing 2 u) := by
  have hNonzero := hu.ne
  have sampleDegrees := hNonzero 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 sampleDegrees
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 sampleDegrees)), h3]
    exact valuation_le_coord_max2 w u k
  have hep := block_vector_div_estimate D w u
  have hWitness : permutePairing 2 u = u ∘ Equiv.swap 1 3 := rfl
  have hMinEq : n746359 w (permutePairing 2 u) = n746359 w u := by rw [hWitness, coord_max_comp_perm6]
  have hFEq7 : f670928 D w (permutePairing 2 u) = f670928 D w u := by rw [hWitness, pair_max_comp_perm4]
  have hNz2 : permutePairing 2 u 0 = u 0 := rfl
  have hv1 : permutePairing 2 u 1 = u 3 := rfl
  have hVSpec3 : permutePairing 2 u 2 = u 2 := rfl
  have hVal : permutePairing 2 u 3 = u 1 := rfl
  have hsum : w (permutePairing 2 u 0 + permutePairing 2 u 1) = n746359 w u := by
    rw [hNz2, hv1, Valuation.map_add_eq_of_lt_right w (h3 ▸ h0), h3]
  have hscv : pairMaxRatio w (permutePairing 2 u) = 1 := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [hMinEq, hNz2, hv1, hVSpec3, hVal, h3, h2, max_eq_right h0.le, max_eq_left (valuation_le_coord_max2 w u 1),
      min_self, div_self hN]
  have hFourK : w (permutePairing 2 u 0 + permutePairing 2 u 1) / n746359 w (permutePairing 2 u) =
      pairMaxRatio w (permutePairing 2 u) := by
    rw [hscv, hsum, hMinEq, div_self hN]
  have hDegScaleNe : pairMaxRatio w (permutePairing 2 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : symbolOrMinorSize D w δ (permutePairing 2 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      halfSymbol D δ (u 1 / u 3) (u 0 / u 3) ^ 7) := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_neg hnn, if_neg (by rw [hNz2, hMinEq]; exact ne_of_lt h0)]
    have hMaxSwap : swapPairs3 (permutePairing 2 u) = u ∘ Equiv.swap (0 : Fin 4) 2 := by
      funext k
      fin_cases k <;> rfl
    rw [hMaxSwap, scaled_block_pair_bound D w δ u hNonzero h3]
    rfl
  set M := max (max (f670928 D w (permutePairing 2 u) * o153732 D w (permutePairing 2 u))
    ((w (permutePairing 2 u 0 + permutePairing 2 u 1) / n746359 w (permutePairing 2 u)) ^ 7 * f670928 D w (permutePairing 2 u) ^ 2 /
      pairMaxRatio w (permutePairing 2 u) ^ 5)) (symbolOrMinorSize D w δ (permutePairing 2 u) ^ 2) with hMDef
  have hM : (1 * f670928 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [hFourK, seventh_mul_sq_div_fifth hDegScaleNe, hscv, hFEq7]
  have hpM : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨hPair03Estimate, frobenius_bounded, -, -⟩ := pairing_combined_error_bound D w u hNonzero h2 h3 1 M (hle 0) (hle 1) hM
  have gj := coordinate_pair_valuation_bound w u hNonzero (halfSymbol D δ (u 1 / u 3) (u 0 / u 3))
      (symbolOrMinorSize D w δ (permutePairing 2 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have hAdjacentPair := valuation_scaled_pair_square_bound w _ _ _ _ _ _ M (block_pair_square_bound D w δ hap hTwoNe2 u hNonzero)
    gj frobenius_bounded hPair03Estimate
  exact (pairing_block_sum_bound D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (hpM _ _ _ _) (hpM _ _ _ _)
    hAdjacentPair).trans (scaled_block_error_bound D w δ (permutePairing 2 u) M le_rfl)

theorem fine_coordinate_seventh_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hTwoNe2 : (2 : F) ≠ 0)
    (hi : o153732 D w (permutePairing 1 u) < f670928 D w u) (hnn : ¬ LocalConfiguration D w (permutePairing 1 u))
        (h0 : w (u 0) < n746359 w u)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u)
    (hK : w (u 1 * halfSymbol D δ (u 1 / u 3) (u 0 / u 3) + u 2 * halfSymbol D δ (u 2 / u 3) (u 0 / u 3)) ≤
      w (u 3 * logDeriv2 D (u 0 / u 3))) :
    nu2 w u (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) ≤
      localValuationBound D w δ (permutePairing 1 u) := by
  have hNonzero := hu.ne
  have n1 := hNonzero 1
  have hFirstBound4 := hNonzero 2
  have sampleDegrees := hNonzero 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 sampleDegrees
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 sampleDegrees)), h3]
    exact valuation_le_coord_max2 w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hNonzero k) sampleDegrees
  have hep := block_vector_div_estimate D w u
  have hb := pairing_scaled_error_bound D u hu w h2 h3 h0 hi
  have hWitness : permutePairing 1 u = u ∘ Equiv.swap 1 2 := rfl
  have hMinEq : n746359 w (permutePairing 1 u) = n746359 w u := by rw [hWitness, coord_max_comp_perm6]
  have hFEq7 : f670928 D w (permutePairing 1 u) = f670928 D w u := by rw [hWitness, pair_max_comp_perm4]
  have hNz2 : permutePairing 1 u 0 = u 0 := rfl
  have hv1 : permutePairing 1 u 1 = u 2 := rfl
  have hVSpec3 : permutePairing 1 u 2 = u 1 := rfl
  have hVal : permutePairing 1 u 3 = u 3 := rfl
  have hsum : w (permutePairing 1 u 0 + permutePairing 1 u 1) = n746359 w u := by
    rw [hNz2, hv1, Valuation.map_add_eq_of_lt_right w (h2 ▸ h0), h2]
  have hscv : pairMaxRatio w (permutePairing 1 u) = 1 := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [hMinEq, hNz2, hv1, hVSpec3, hVal, h3, h2, hb, max_eq_right h0.le, max_self, min_self,
      div_self hN]
  have hFourK : w (permutePairing 1 u 0 + permutePairing 1 u 1) / n746359 w (permutePairing 1 u) =
      pairMaxRatio w (permutePairing 1 u) := by
    rw [hscv, hsum, hMinEq, div_self hN]
  have hDegScaleNe : pairMaxRatio w (permutePairing 1 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : symbolOrMinorSize D w δ (permutePairing 1 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      halfSymbol D δ (u 3 / u 2) (u 0 / u 2) ^ 7) := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_neg hnn, if_neg (by rw [hNz2, hMinEq]; exact ne_of_lt h0)]
    have hMaxSwap : swapPairs3 (permutePairing 1 u) = u ∘ ((Equiv.swap (2 : Fin 4) 3).trans
        ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (0 : Fin 4) 1))) := by
      funext k
      fin_cases k <;> rfl
    rw [hMaxSwap, scaled_block_pair_bound D w δ u hNonzero h3]
    rfl
  set M := max (max (f670928 D w (permutePairing 1 u) * o153732 D w (permutePairing 1 u))
    ((w (permutePairing 1 u 0 + permutePairing 1 u 1) / n746359 w (permutePairing 1 u)) ^ 7 * f670928 D w (permutePairing 1 u) ^ 2 /
      pairMaxRatio w (permutePairing 1 u) ^ 5)) (symbolOrMinorSize D w δ (permutePairing 1 u) ^ 2) with hMDef
  have hM : (1 * f670928 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [hFourK, seventh_mul_sq_div_fifth hDegScaleNe, hscv, hFEq7]
  have hpM : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨hPair03Estimate, frobenius_bounded, hFirstEst3, hPair23Estimate⟩ :=
      pairing_combined_error_bound D w u hNonzero h2 h3 1 M (hle 0) (hle 1) hM
  have gj := coordinate_pair_valuation_bound w u hNonzero (halfSymbol D δ (u 3 / u 2) (u 0 / u 2))
      (symbolOrMinorSize D w δ (permutePairing 1 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have hinv := block_vector_sub_estimate D w δ hap hTwoNe2 (hX 2) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ sampleDegrees] at hinv
  have hJ2 : w (halfSymbol D δ (u 2 / u 3) (u 0 / u 3)) ≤ max (w (halfSymbol D δ (u 3 / u 2) (u 0 / u 2)))
      (max (w (logDeriv2 D (u 0 / u 2))) (w (logDeriv2 D (u 2 / u 3)))) := by
    rw [← add_sub_cancel_left (halfSymbol D δ (u 3 / u 2) (u 0 / u 2)) (halfSymbol D δ (u 2 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have hEst3 := valuation_scaled_pair_square_bound w _ _ _ _ _ _ M hJ2 gj hFirstEst3 hPair23Estimate
  have hJ1 : w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (halfSymbol D δ (u 2 / u 3) (u 0 / u 3)))
      (w (logDeriv2 D (u 0 / u 3))) := by
    have e : halfSymbol D δ (u 1 / u 3) (u 0 / u 3) =
        (u 1 * halfSymbol D δ (u 1 / u 3) (u 0 / u 3) + u 2 * halfSymbol D δ (u 2 / u 3) (u 0 / u 3)) / u 1 -
          u 2 / u 1 * halfSymbol D δ (u 2 / u 3) (u 0 / u 3) := by
      field_simp
      ring
    have h1 : w ((u 1 * halfSymbol D δ (u 1 / u 3) (u 0 / u 3) + u 2 * halfSymbol D δ (u 2 / u 3) (u 0 / u 3)) /
        u 1) ≤ w (logDeriv2 D (u 0 / u 3)) := by
      rw [map_div₀]
      refine (div_le_div_of_nonneg_right hK zero_le).trans (le_of_eq ?_)
      rw [map_mul, h3, hb, mul_div_cancel_left₀ _ hN]
    have h2' : w (u 2 / u 1 * halfSymbol D δ (u 2 / u 3) (u 0 / u 3)) =
        w (halfSymbol D δ (u 2 / u 3) (u 0 / u 3)) := by
      rw [map_mul, map_div₀, h2, hb, div_self hN, one_mul]
    rw [e, max_comm]
    exact (Valuation.map_sub w _ _).trans (max_le_max h1 h2'.le)
  have hFixX := valuation_scaled_pair_estimate w _ _ _ _ _ M hJ1 hEst3 hPair03Estimate
  have hAdjacentPair := valuation_scaled_pair_square_bound w _ _ _ _ _ _ M (block_pair_square_bound D w δ hap hTwoNe2 u hNonzero)
    hFixX frobenius_bounded hPair03Estimate
  exact (pairing_block_sum_bound D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (hpM _ _ _ _) (hpM _ _ _ _)
    hAdjacentPair).trans (scaled_block_error_bound D w δ (permutePairing 1 u) M le_rfl)

theorem fine_coordinate_refined_estimate : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q =>
    ∀ i, o153732 D w (permutePairing i u) < f670928 D w u →
    (∀ j, ¬ LocalConfiguration D w (permutePairing j u)) → w (u 0) < n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    nu2 w u (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) *
        sumLogDerivRatios D u / u 2) ≤ localValuationBound D w δ (permutePairing i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 h2' hTLe
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoNe2 : (2 : F) ≠ 0 := two_ne_zero
  have hCases3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hCases3 with rfl | rfl | rfl
  · have e : permutePairing 0 u = u := fine_coordinates_zero u
    rw [e] at hi ⊢
    exact block_error_square_bound D u hu w δ q hap hfr hTwoNe2 hi (e ▸ hnn 0) h0 h2' hTLe
  · have hK := (hA.2.2.1 K F D (u ∘ Equiv.swap 0 2) (matched_basic_comp_perm7 D u hu _) w δ q h2 hap hfr
      (by rw [coord_max_comp_perm6]; exact hTLe)).1
    exact fine_coordinate_seventh_bound D u hu w δ q hap hfr hTwoNe2 hi (hnn 1) h0 h2' hTLe hK
  · exact fine_coordinate_square_bound D u hu w δ q hap hfr hTwoNe2 (hnn 2) h0 h2' hTLe

theorem valuation_eq_of_small_difference2 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x + y) < w y) : w x = w y := by
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact lt_irrefl _ h
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_asymm h h'

theorem controlled_pairing_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (a * b) = logDeriv2 D a + logDeriv2 D b := by
  simp only [logDeriv2, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem controlled_pairing_swap_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    logDeriv2 D (a / b) = logDeriv2 D (a / c) + logDeriv2 D (c / b) := by
  rw [← controlled_pairing_symmetry D (div_ne_zero ha hc) (div_ne_zero hc hb)]
  congr 1
  field_simp

theorem controlled_pairing_perm_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (b / a) = -logDeriv2 D (a / b) := by
  have h := controlled_pairing_swap_bound D ha ha hb
  rw [div_self ha] at h
  have h1 : logDeriv2 D (1 : F) = 0 := by simp [logDeriv2]
  rw [h1] at h
  linear_combination -h

theorem controlled_pairing_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [controlled_pairing_perm_bound D (hu i) (hu j)]
  congr 1
  rw [show u j * u i * (-logDeriv2 D (u i / u j)) ^ 7 = -(u i * u j * logDeriv2 D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem controlled_pairing_uniform_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j k : Fin 4) : w (logDeriv2 D (u i / u j)) ^ 7 ≤
      max (w (logDeriv2 D (u i / u k)) ^ 7) (w (logDeriv2 D (u k / u j)) ^ 7) := by
  rw [controlled_pairing_swap_bound D (hu i) (hu j) (hu k)]
  have h := pow_le_pow_left' (Valuation.map_add w (logDeriv2 D (u i / u k)) (logDeriv2 D (u k / u j))) 7
  refine le_trans h ?_
  rcases le_total (w (logDeriv2 D (u i / u k))) (w (logDeriv2 D (u k / u j))) with h' | h'
  · rw [max_eq_right h']
    exact le_max_right _ _
  · rw [max_eq_left h']
    exact le_max_left _ _

theorem symmetric_fin_four_bound {f : Fin 4 → Fin 4 → Γ} {M : Γ} (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j k, f i j ≤ max (f i k) (f k j)) (hPair2 : f 0 1 < M) (h23 : f 2 3 < M)
    (hp : (f 0 2 < M ∧ f 1 3 < M) ∨ (f 0 3 < M ∧ f 1 2 < M)) : ∀ i j, f i j < M := by
  have hsAux7 : ∀ i j, f i j < M → f j i < M := fun i j h => by rw [hs]; exact h
  have tr : ∀ i j k, f i k < M → f k j < M → f i j < M := fun i j k h h' =>
    lt_of_le_of_lt (ht i j k) (max_lt h h')
  have hAux2 := hsAux7 0 1 hPair2
  have imported_bound_spec : f 0 2 < M ∧ f 1 3 < M ∧ f 0 3 < M ∧ f 1 2 < M := by
    rcases hp with ⟨hNondeg9, h13⟩ | ⟨hLt03, h12⟩
    · exact ⟨hNondeg9, h13, tr 0 3 1 hPair2 h13, tr 1 2 0 hAux2 hNondeg9⟩
    · exact ⟨tr 0 2 1 hPair2 h12, tr 1 3 0 hAux2 hLt03, hLt03, h12⟩
  obtain ⟨hNondeg9, h13, hLt03, h12⟩ := imported_bound_spec
  have hd : ∀ i k, f i k < M → f i i < M := fun i k h => tr i i k h (hsAux7 i k h)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | assumption
    | exact hsAux7 _ _ (by assumption)
    | exact hd _ 1 (by assumption)
    | exact hd _ 0 (by assumption)
    | exact hd _ 0 (hsAux7 _ _ (by assumption))

theorem perm_fix_zero_one_cases : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 = 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem perm_fix_zero_move_one_cases : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 ≠ 1 →
    (σ 1 = 2 ∧ ((σ 2 = 1 ∧ σ 3 = 3) ∨ (σ 2 = 3 ∧ σ 3 = 1))) ∨
      (σ 1 = 3 ∧ ((σ 2 = 1 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 1))) := by
  decide

theorem perm_fix_zero_swap_decomposition : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ j : Fin 3,
    σ * Equiv.swap 1 j.succ = 1 ∨ σ * Equiv.swap 1 j.succ = Equiv.swap 2 3 := by
  decide

theorem controlled_approx_perm_estimate : Val fun D u w _ _ => LocalConfiguration D w u → ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    (LocalConfiguration D w (u ∘ σ) → σ = 1 ∨ σ = Equiv.swap 2 3) ∧ ∃ j, LocalConfiguration D w (permutePairing j (u ∘ σ)) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN σ hSigma
  have hNonzero := hu.ne
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  have hw01 : w (u 0) = w (u 1) := valuation_eq_of_small_difference2 w hN.2.1
  have hValEq23_2 : w (u 2) = w (u 3) := by
    apply valuation_eq_of_small_difference2 w
    rw [hsum, Valuation.map_neg]
    exact hN.2.2
  have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have s2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have hSumEstimate3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  have hOrder23 : LocalConfiguration D w (u ∘ Equiv.swap 2 3) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [pair_max_comp_perm4]
      unfold ArithmeticCore.DiophantineExamples.o153732
      rw [pp_comp_perm3, pp_comp_perm3, s0, s1, s2, hSumEstimate3, controlled_pairing_coordinate_bound D w u hNonzero 3 2]
      exact hN.1
    · simp only [Function.comp_apply, s0, s1]
      exact hN.2.1
    · simp only [Function.comp_apply, s0, s1, hSumEstimate3]
      rw [hValEq23_2]
      exact hN.2.2
  refine ⟨fun hSigmaPow => ?_, ?_⟩
  · by_cases h1 : σ 1 = 1
    · exact perm_fix_zero_one_cases σ hSigma h1
    · exfalso
      have hc := perm_fix_zero_move_one_cases σ hSigma h1
      have hs1 : w (u 0) = w (u (σ 1)) := by
        have h := hSigmaPow.2.1
        simp only [Function.comp_apply, hSigma] at h
        exact valuation_eq_of_small_difference2 w h
      have hValTwo2 : w (u 0) = w (u 2) := by
        rcases hc with ⟨h', -⟩ | ⟨h', -⟩
        · rwa [h'] at hs1
        · rw [hs1, h', hValEq23_2]
      have hAllEq : ∀ i, w (u i) = w (u 0) := by
        intro i
        fin_cases i
        · rfl
        · exact hw01.symm
        · exact hValTwo2.symm
        · exact hValEq23_2.symm.trans hValTwo2.symm
      have hA : n746359 w u = w (u 0) := by
        refine le_antisymm ?_ (valuation_le_coord_max2 w u 0)
        unfold n746359
        exact Finset.sup_le fun i _ => (hAllEq i).le
      have hNonneg : n746359 w u ≠ 0 := by
        rw [hA]
        exact (Valuation.ne_zero_iff w).mpr (hNonzero 0)
      have hpp : ∀ i j, pp D w u i j = w (logDeriv2 D (u i / u j)) ^ 7 := by
        intro i j
        unfold ArithmeticCore.DiophantineExamples.pp
        rw [map_mul, map_mul, map_pow, hAllEq i, hAllEq j, ← hA, ← pow_two]
        exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hNonneg)
      have hFrameEstimate : ∀ i j, w (logDeriv2 D (u i / u j)) ^ 7 = w (logDeriv2 D (u j / u i)) ^ 7 := by
        intro i j
        rw [← hpp, ← hpp, controlled_pairing_coordinate_bound D w u hNonzero]
      have hN1 := hN.1
      unfold ArithmeticCore.DiophantineExamples.o153732 at hN1
      rw [max_lt_iff, hpp, hpp] at hN1
      have hσ1 := hSigmaPow.1
      rw [pair_max_comp_perm4] at hσ1
      unfold ArithmeticCore.DiophantineExamples.o153732 at hσ1
      rw [pp_comp_perm3, pp_comp_perm3, hSigma, max_lt_iff] at hσ1
      have hp : (w (logDeriv2 D (u 0 / u 2)) ^ 7 < f670928 D w u ∧ w (logDeriv2 D (u 1 / u 3)) ^ 7 < f670928 D w u) ∨
          (w (logDeriv2 D (u 0 / u 3)) ^ 7 < f670928 D w u ∧ w (logDeriv2 D (u 1 / u 2)) ^ 7 < f670928 D w u) := by
        rcases hc with ⟨e1, ⟨e2, e3⟩ | ⟨e2, e3⟩⟩ | ⟨e1, ⟨e2, e3⟩ | ⟨e2, e3⟩⟩ <;>
          rw [e1, e2, e3, hpp, hpp] at hσ1
        · exact Or.inl hσ1
        · exact Or.inl ⟨hσ1.1, by rw [hFrameEstimate]; exact hσ1.2⟩
        · exact Or.inr hσ1
        · exact Or.inr ⟨hσ1.1, by rw [hFrameEstimate]; exact hσ1.2⟩
      have key := symmetric_fin_four_bound (f := fun i j => w (logDeriv2 D (u i / u j)) ^ 7) (M := f670928 D w u)
        hFrameEstimate (fun i j k => controlled_pairing_uniform_bound D w u hNonzero i j k) hN1.1 hN1.2 hp
      obtain ⟨c, -, hc'⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hep : f670928 D w u = pp D w u c.1 c.2 := by
        unfold ArithmeticCore.DiophantineExamples.f670928
        exact hc'
      have hk : w (logDeriv2 D (u c.1 / u c.2)) ^ 7 < f670928 D w u := key c.1 c.2
      rw [← hpp, ← hep] at hk
      exact lt_irrefl _ hk
  · obtain ⟨j, hj⟩ := perm_fix_zero_swap_decomposition σ hSigma
    refine ⟨j, ?_⟩
    have e : permutePairing j (u ∘ σ) = u ∘ ⇑(σ * Equiv.swap 1 j.succ) := by
      unfold permutePairing
      rw [Equiv.Perm.coe_mul]
      rfl
    rw [e]
    rcases hj with h | h
    · rw [h, Equiv.Perm.coe_one]
      exact hN
    · rw [h]
      exact hOrder23

theorem coordinate_perturbation_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (Δ m : F)
    (h : w Δ ≤ w 2 * w m) : nu2 w u (Δ / u 0) ≤ w 2 ^ 49 * nu2 w u (m / u 0) := by
  unfold nu2
  have e1 : (∏ i, u i) ^ 2 * (Δ / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * Δ ^ 7 := by ring
  have e2 : (∏ i, u i) ^ 2 * (m / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * m ^ 7 := by ring
  rw [e1, e2, map_mul, map_mul, map_pow, map_pow]
  have h7 : w Δ ^ 7 ≤ (w 2 * w m) ^ 7 := pow_le_pow_left' h 7
  calc (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Δ ^ 7) ^ 7
      ≤ (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * w m) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right h7 _) 7
    _ = w 2 ^ 49 * (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w m ^ 7) ^ 7 := by
        simp only [mul_pow, ← pow_mul]
        exact mul_left_comm _ _ _

namespace controlled_approx_estimate

theorem valuation_div_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem controlled_sum_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, halfSymbol D δ h g = -halfSymbol D δ g h) ∧ (∀ g, halfSymbol D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) ≤ w (logDeriv2 D h)) ∧
    (∀ h, h ≠ 0 → w (halfSymbol D δ (-1) h) ≤ w (logDeriv2 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * halfSymbol D δ (1 + g) h - g * halfSymbol D δ g h) ≤ w (logDeriv2 D h)) := by
  obtain ⟨hAdd2, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at hAdd2 hmul
  have h0 : δ 0 = 0 := by
    have := hAdd2 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (hAdd2 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (halfSymbol D δ (-1) h) ≤ w (logDeriv2 D h) := by
    intro h hh
    refine valuation_div_difference_bound w _ _ 2 h2 ?_
    have e : halfSymbol D δ (-1) h * 2 = -δ (-1) * logDeriv2 D h := by
      simp only [halfSymbol, symbol, logDeriv2, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (logDeriv2 D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [halfSymbol, symbol]
    ring
  · simp [halfSymbol, symbol]
  · refine valuation_div_difference_bound w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) * (2 * (g * g')) =
        logDeriv2 D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [halfSymbol, symbol, logDeriv2, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine valuation_div_difference_bound w _ _ 2 h2 ?_
      have e : ((1 + g) * halfSymbol D δ (1 + g) h - g * halfSymbol D δ g h) * 2 =
          (δ (1 + g) - δ g) * logDeriv2 D h := by
        simp only [halfSymbol, symbol, logDeriv2, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (logDeriv2 D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (hAdd2 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem controlled_sum_ratio_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) (b V X : F) (M : Γ) (hNonneg6 : b ≠ 0) (hV : V ≠ 0) (hX : 1 + b = -X)
    (hb : w b < 1) (hM1 : w (b * halfSymbol D δ V b) ≤ M) (hM2 : w (b * logDeriv2 D V) ≤ M)
    (hM3 : w (logDeriv2 D X) ≤ M) :
    w (b * logDeriv2 D (-V)) ≤ M ∧ w (b * logDeriv2 D b) ≤ M ∧ w (b * logDeriv2 D (1 + b)) ≤ M ∧
    w (b * halfSymbol D δ (-V) b) ≤ M ∧ w (b * halfSymbol D δ b (-V)) ≤ M ∧
    w (b * halfSymbol D δ (1 + b) (-V)) ≤ M ∧ w (b * halfSymbol D δ (-V) (1 + b)) ≤ M ∧
    w (b * halfSymbol D δ (1 + b) b) ≤ M ∧ w (b * halfSymbol D δ b (1 + b)) ≤ M := by
  obtain ⟨hanti, hGrowthLe3, hAdd2, hneg, hshift⟩ := controlled_sum_ratio_estimate D w δ hap h2
  have h1b : w (1 + b) = 1 := w.map_one_add_of_lt hb
  have hbUpper : w b ≤ 1 := hb.le
  have hOneAddBNeZero : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h1b
    exact zero_ne_one h1b
  have hXZero : X ≠ 0 := by
    intro h
    rw [h, neg_zero] at hX
    exact hOneAddBNeZero hX
  have hwAux2 : w X = 1 := by
    rw [show X = -(1 + b) by rw [hX, neg_neg], w.map_neg, h1b]
  have hBlockNeg3 : ∀ g : F, logDeriv2 D (-g) = logDeriv2 D g := by
    intro g
    unfold logDeriv2
    rw [map_neg, neg_div_neg_eq]
  have hDBound6 : D b = -D X := by
    rw [show b = -X - 1 by linear_combination hX, map_sub, map_neg,
      Derivation.map_one_eq_zero, sub_zero]
  have hMulBlock : b * logDeriv2 D b = D b := by
    unfold logDeriv2
    field_simp
  have hDX : D X = X * logDeriv2 D X := by
    unfold logDeriv2
    field_simp
  have e2 : w (b * logDeriv2 D b) ≤ M := by
    rw [hMulBlock, hDBound6, w.map_neg, hDX, map_mul, hwAux2, one_mul]
    exact hM3
  have e1 : w (b * logDeriv2 D (-V)) ≤ M := by
    rw [hBlockNeg3]
    exact hM2
  have hBlockOneAdd : logDeriv2 D (1 + b) = D b / (1 + b) := by
    unfold logDeriv2
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have e3 : w (b * logDeriv2 D (1 + b)) ≤ M := by
    calc w (b * logDeriv2 D (1 + b)) = w b * w (b * logDeriv2 D b) := by
          rw [hBlockOneAdd, hMulBlock, map_mul, map_div₀, h1b, div_one]
      _ ≤ w (b * logDeriv2 D b) := mul_le_of_le_one_left' hbUpper
      _ ≤ M := e2
  have hdiff : w (halfSymbol D δ (-V) b - halfSymbol D δ V b) ≤ w (logDeriv2 D b) := by
    have hA := hAdd2 (-1) V b (neg_ne_zero.mpr one_ne_zero) hV hNonneg6
    have hB := hneg b hNonneg6
    rw [show halfSymbol D δ (-V) b - halfSymbol D δ V b =
      (halfSymbol D δ ((-1) * V) b - halfSymbol D δ (-1) b - halfSymbol D δ V b) + halfSymbol D δ (-1) b by
        rw [neg_one_mul]; ring]
    exact w.map_add_le hA hB
  have hEstimate12 : w (b * halfSymbol D δ (-V) b) ≤ M := by
    rw [show b * halfSymbol D δ (-V) b = b * (halfSymbol D δ (-V) b - halfSymbol D δ V b) + b * halfSymbol D δ V b by ring]
    refine w.map_add_le ?_ hM1
    calc w (b * (halfSymbol D δ (-V) b - halfSymbol D δ V b)) ≤ w b * w (logDeriv2 D b) := by
          rw [map_mul]; exact mul_le_mul_right hdiff _
      _ = w (b * logDeriv2 D b) := (map_mul w b _).symm
      _ ≤ M := e2
  have hRelBound : w (b * halfSymbol D δ b (-V)) ≤ M := by
    rw [hanti (-V) b, mul_neg, w.map_neg]
    exact hEstimate12
  have key : ∀ h : F, h ≠ 0 → w (b * logDeriv2 D h) ≤ M → w (b * halfSymbol D δ b h) ≤ M →
      w (b * halfSymbol D δ (1 + b) h) ≤ M := by
    intro h hh hom hJ3
    have hS := hshift b h hNonneg6 hh hbUpper
    have hw : w (b * halfSymbol D δ (1 + b) h) = w (b * ((1 + b) * halfSymbol D δ (1 + b) h)) := by
      simp only [map_mul, h1b, one_mul]
    rw [hw, show b * ((1 + b) * halfSymbol D δ (1 + b) h) =
      b * ((1 + b) * halfSymbol D δ (1 + b) h - b * halfSymbol D δ b h) + b * (b * halfSymbol D δ b h) by ring]
    refine w.map_add_le ?_ ?_
    · calc w (b * ((1 + b) * halfSymbol D δ (1 + b) h - b * halfSymbol D δ b h)) ≤ w b * w (logDeriv2 D h) := by
            rw [map_mul]; exact mul_le_mul_right hS _
        _ = w (b * logDeriv2 D h) := (map_mul w b _).symm
        _ ≤ M := hom
    · rw [map_mul]
      exact (mul_le_of_le_one_left' hbUpper).trans hJ3
  have hSix2 := key (-V) (neg_ne_zero.mpr hV) e1 hRelBound
  have hProduct4 := key b hNonneg6 e2 (by rw [hGrowthLe3, mul_zero, map_zero]; exact zero_le)
  have hSeven : w (b * halfSymbol D δ (-V) (1 + b)) ≤ M := by
    rw [hanti (1 + b) (-V), mul_neg, w.map_neg]
    exact hSix2
  have hScaleEstimate2 : w (b * halfSymbol D δ b (1 + b)) ≤ M := by
    rw [hanti (1 + b) b, mul_neg, w.map_neg]
    exact hProduct4
  exact ⟨e1, e2, e3, hEstimate12, hRelBound, hSix2, hSeven, hProduct4, hScaleEstimate2⟩


theorem controlled_sum_div_three_bound : Val fun D u w δ _ => LocalConfiguration D w u →
    w ((u 0 + u 1) / u 3) < 1 ∧ w (1 + ((u 0 + u 1) / u 3)) = 1 ∧
    w (((u 0 + u 1) / u 3) * logDeriv2 D (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * logDeriv2 D ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * logDeriv2 D (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ ((u 0 + u 1) / u 3) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hNormSq : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hNonneg6 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) hu3
  have hV : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) hu3
  have hX : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hsum
  have hb : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (w.pos_iff.mpr hu3)).mpr hN.2.2
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := w.map_one_add_of_lt hb
  obtain ⟨e1, e2, e3, hEstimate12, hRelBound, hSix2, hSeven, hProduct4, hScaleEstimate2⟩ :=
      controlled_sum_ratio_scale_bound D w δ hap hNormSq
    ((u 0 + u 1) / u 3) (u 1 / u 3) (u 2 / u 3)
    (max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))))) hNonneg6 hV hX hb (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  simp only [neg_div] at *
  exact ⟨hb, h1b, e1, e2, e3, hEstimate12, hRelBound, hSix2, hSeven, hProduct4, hScaleEstimate2⟩

theorem controlled_ratio_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = -logDeriv2 D (y / x) := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem controlled_ratio_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem controlled_sum_ratio_power_bound : Val fun D u w δ _ => LocalConfiguration D w u →
    w (((u 0 + u 1) / u 3) * logDeriv2 D (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * logDeriv2 D (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ (u 3 / u 2) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ (u 3 / u 2) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ ((u 0 + u 1) / u 3) (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * halfSymbol D δ (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 *
          logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, hbNe2, hU, hbSq, -, -, hBoundC3, hBoundD5, -, hjLt2, -⟩ :=
    controlled_sum_div_three_bound K F D u hu w δ q h2 hap hfr hN
  have hLeftNeZero : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  obtain ⟨hanti, hGrowthLe3, hAdd2, hneg, -⟩ := controlled_sum_ratio_estimate D w δ hap hLeftNeZero
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hbNeZero : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hUne : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hExistsNe : u 3 / u 2 ≠ 0 := div_ne_zero (hu.ne 3) (hu.ne 2)
  have hOneAddNe : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at hbNe2
    exact zero_ne_one hbNe2
  have hProdNe3 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    have e : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
      field_simp [hu.ne 3]
      linear_combination hs
    rw [e]
    field_simp [hu.ne 3, hu.ne 2]
  have hBlockW : logDeriv2 D (u 3 / u 2) = -logDeriv2 D (u 2 / u 3) :=
    controlled_ratio_error_bound D _ _ (hu.ne 3) (hu.ne 2)
  set b := (u 0 + u 1) / u 3 with hbDef
  set U := -u 1 / u 3 with hUDef2
  set W := u 3 / u 2 with hCast2
  set M := max (w (b * halfSymbol D δ (u 1 / u 3) b))
    (max (w (b * logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) with hM
  have hC : w (logDeriv2 D (u 2 / u 3)) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmul : ∀ x y : F, w x ≤ w y → w (b * x) ≤ w (b * y) := fun x y h => by
    rw [map_mul, map_mul]
    gcongr
  have hBlockU2 : w (b * halfSymbol D δ (-1) U) ≤ M := (hmul _ _ (hneg U hUne)).trans hU
  have hBlockB : w (b * halfSymbol D δ (-1) b) ≤ M := (hmul _ _ (hneg b hbNeZero)).trans hbSq
  have g1 : w (b * logDeriv2 D W) ≤ M := by
    rw [hBlockW, mul_neg, Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left' hb1.le).trans hC
  have g2 : w (b * logDeriv2 D (b * W)) ≤ M := by
    rw [controlled_ratio_product_bound D b W hbNeZero hExistsNe, mul_add]
    exact Valuation.map_add_le _ hbSq g1
  have hComp10 : w (b * halfSymbol D δ W U) ≤ M := by
    have e : b * halfSymbol D δ W U = b * halfSymbol D δ (-1) U - b * halfSymbol D δ (1 + b) U -
        b * (halfSymbol D δ ((1 + b) * W) U - halfSymbol D δ (1 + b) U - halfSymbol D δ W U) := by
      rw [hProdNe3]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hBlockU2 hBoundD5)
      ((hmul _ _ (hAdd2 _ _ _ hOneAddNe hExistsNe hUne)).trans hU)
  have hComp11 : w (b * halfSymbol D δ W b) ≤ M := by
    have e : b * halfSymbol D δ W b = b * halfSymbol D δ (-1) b - b * halfSymbol D δ (1 + b) b -
        b * (halfSymbol D δ ((1 + b) * W) b - halfSymbol D δ (1 + b) b - halfSymbol D δ W b) := by
      rw [hProdNe3]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hBlockB hjLt2)
      ((hmul _ _ (hAdd2 _ _ _ hOneAddNe hExistsNe hbNeZero)).trans hbSq)
  have hSizeBound9 : w (b * halfSymbol D δ b W) ≤ M := by
    rw [hanti W b, mul_neg, Valuation.map_neg]
    exact hComp11
  have hGLe4 : w (b * halfSymbol D δ U (b * W)) ≤ M := by
    have e : b * halfSymbol D δ U (b * W) = -(b * halfSymbol D δ b U + b * halfSymbol D δ W U +
        b * (halfSymbol D δ (b * W) U - halfSymbol D δ b U - halfSymbol D δ W U)) := by
      rw [hanti (b * W) U]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ hBoundC3 hComp10)
      ((hmul _ _ (hAdd2 _ _ _ hbNeZero hExistsNe hUne)).trans hU)
  have hDoubleG : w (b * halfSymbol D δ W (b * W)) ≤ M := by
    have e : b * halfSymbol D δ W (b * W) = -(b * halfSymbol D δ b W +
        b * (halfSymbol D δ (b * W) W - halfSymbol D δ b W - halfSymbol D δ W W)) := by
      rw [hanti (b * W) W, hGrowthLe3 W]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ hSizeBound9 ((hmul _ _ (hAdd2 _ _ _ hbNeZero hExistsNe hExistsNe)).trans g1)
  exact ⟨g1, g2, hComp10, hComp11, hSizeBound9, hGLe4, hDoubleG⟩

theorem controlled_auxiliary_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x * y) = logDeriv2 D x + logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem controlled_auxiliary_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : quadraticSymbol D δ q x y = quadraticSymbol D δ q y x := by
  unfold quadraticSymbol halfSymbol symbol
  ring

theorem approximable_family_of_ratio_bounds : ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    hAConditions D δ q u - hAConditions D δ q (u ∘ Equiv.swap 2 3) = -(((u 0 + u 1) / u 3) ^ 2 *
        ((quadraticSymbol D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) -
        quadraticSymbol D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - quadraticSymbol D δ q (u 3 /
        u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (quadraticSymbol D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - quadraticSymbol D δ q ((u 0 +
          u 1) / u 3) (-u 1 / u 3) - quadraticSymbol D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (quadraticSymbol D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - quadraticSymbol D δ q ((u 0 +
          u 1) / u 3) (u 3 / u 2) - quadraticSymbol D δ q (u 3 / u 2) (u 3 / u 2)) +
      (quadraticSymbol D δ q (u 3 / u 2) (u 3 / u 2) - logDeriv2 D (u 3 / u 2) ^ 2) -
      (quadraticSymbol D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - quadraticSymbol D δ q (1 +
          ((u 0 + u 1) / u 3)) (-u 1 / u 3) - quadraticSymbol D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (quadraticSymbol D δ q (-1) (-u 1 / u 3) - logDeriv2 D (-u 1 / u 3) ^ 2) -
      (quadraticSymbol D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - quadraticSymbol D δ q (1 +
          ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - quadraticSymbol D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (quadraticSymbol D δ q (-1) ((u 0 + u 1) / u 3) - logDeriv2 D ((u 0 + u 1) / u 3) ^ 2))) +
      ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * quadraticSymbol D δ q (-u 1 / u 3) (1 +
          ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) /
          u 3) - ((u 0 + u 1) / u 3) * logDeriv2 D (-u 1 / u 3) * (logDeriv2 D ((u 0 + u 1) / u 3) -
          logDeriv2 D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * quadraticSymbol D δ q ((u 0 + u 1) / u 3)
          (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * quadraticSymbol D δ q ((u 0 + u 1) / u 3)
          ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * logDeriv2 D ((u 0 + u 1) / u 3) * (logDeriv2 D ((u 0 +
          u 1) / u 3) - logDeriv2 D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (quadraticSymbol D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - logDeriv2 D ((u 0 +
          u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) +
      (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) /
          u 3) ^ 3) * logDeriv2 D (-u 1 / u 3) * (logDeriv2 D (-u 1 / u 3) - logDeriv2 D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * logDeriv2 D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 +
          u 1) / u 3) ^ 3 * quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hPair2 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hswap : hAConditions D δ q (u ∘ Equiv.swap 2 3) =
      (((u 0 + u 1) / u 2) ^ 2 * quadraticSymbol D δ q (-u 1 / u 2) ((u 0 + u 1) / u 2) +
        (u 0 + u 1) / u 2 * logDeriv2 D (-u 1 / u 2) *
          (logDeriv2 D ((u 0 + u 1) / u 2) - logDeriv2 D (-u 1 / u 2))) / (1 + (u 0 + u 1) / u 2) ^ 2 := by
    unfold hAConditions
    simp only [Function.comp_apply]
    rw [show Equiv.swap (2 : Fin 4) 3 0 = 0 from by decide,
      show Equiv.swap (2 : Fin 4) 3 1 = 1 from by decide,
      show Equiv.swap (2 : Fin 4) 3 3 = 2 from by decide]
  have hProdNe3 : (u 0 + u 1) / u 2 = (u 0 + u 1) / u 3 * (u 3 / u 2) := by
    field_simp
  have hUW : -u 1 / u 2 = -u 1 / u 3 * (u 3 / u 2) := by
    field_simp
  have hm1 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    field_simp
    linear_combination hs
  rw [hswap, hProdNe3, hUW, hm1]
  dsimp only [hAConditions]
  set b := (u 0 + u 1) / u 3 with hbDef
  set U := -u 1 / u 3 with hUDef2
  set W := u 3 / u 2 with hCast2
  have hNonneg6 : b ≠ 0 := div_ne_zero hPair2 h3
  have hU3 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have hWNeZero : W ≠ 0 := div_ne_zero h3 h2
  have hb1 : 1 + b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm1
    exact one_ne_zero (neg_eq_zero.mp hm1.symm)
  have hD : D ((1 + b) * W) = 0 := by
    rw [hm1, map_neg, Derivation.map_one_eq_zero, neg_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
    zero_add] at hD
  have hOpenAux2 : D W = -(W * D b) / (1 + b) := by
    field_simp
    linear_combination hD
  have hBlockW : logDeriv2 D W = -(b * logDeriv2 D b) / (1 + b) := by
    unfold logDeriv2
    rw [hOpenAux2]
    field_simp
  have hW : W = -1 / (1 + b) := by
    field_simp
    linear_combination hm1
  rw [controlled_auxiliary_identity D U W hU3 hWNeZero, controlled_auxiliary_identity D b W hNonneg6 hWNeZero, hBlockW,
    controlled_auxiliary_estimate D δ q (b * W) U, controlled_auxiliary_estimate D δ q (b * W) W,
    controlled_auxiliary_estimate D δ q b U, controlled_auxiliary_estimate D δ q W b,
    controlled_auxiliary_estimate D δ q (1 + b) U, controlled_auxiliary_estimate D δ q (1 + b) b]
  clear_value b U W
  generalize quadraticSymbol D δ q (U * W) (b * W) = f1
  generalize quadraticSymbol D δ q U (b * W) = f2
  generalize quadraticSymbol D δ q W (b * W) = hCombined3
  generalize quadraticSymbol D δ q U b = hConstraint
  generalize quadraticSymbol D δ q W U = hSpec12
  generalize quadraticSymbol D δ q b W = hWeight4
  generalize quadraticSymbol D δ q W W = hPowLe15
  generalize quadraticSymbol D δ q U (1 + b) = hDist8_2
  generalize quadraticSymbol D δ q (-1) U = hDist9_2
  generalize quadraticSymbol D δ q b (1 + b) = basis_some
  generalize quadraticSymbol D δ q (-1) b = hULM
  generalize quadraticSymbol D δ q b b = hSymSwap
  generalize logDeriv2 D U = errorTerm16
  generalize logDeriv2 D b = hbMem
  subst hW
  field_simp
  ring

theorem valuation_scaled_error_power_bound {F : Type} [Field F] (w : Valuation F Γ) (b E : F) (s M : Γ)
    (hE : w E ≤ w 2 * s ^ 2) (hs : w b * s ≤ M) : w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  rw [map_mul, map_pow]
  calc w b ^ 2 * w E ≤ w b ^ 2 * (w 2 * s ^ 2) := mul_le_mul_right hE _
    _ = w 2 * (w b * s) ^ 2 := by rw [mul_pow]; exact mul_left_comm _ _ _
    _ ≤ w 2 * M ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _

theorem mul_max_le_of_mul_le (a x y M : Γ) (hx : a * x ≤ M) (hy : a * y ≤ M) :
    a * max x y ≤ M := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem controlled_auxiliary_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b g h : F) (M : Γ)
    (h1 : w (b * halfSymbol D δ g h) ≤ M) (h2 : w (b * logDeriv2 D g) ≤ M) (h3 : w (b * logDeriv2 D h) ≤ M) :
    w b * size D w δ g h ≤ M := by
  unfold size
  rw [map_mul] at h1 h2 h3
  exact mul_max_le_of_mul_le _ _ _ _ h1 (mul_max_le_of_mul_le _ _ _ _ h2 h3)

theorem valuation_two_error_terms_bound {F : Type} [Field F] (w : Valuation F Γ)
    (b e1 e2 e3 hEstimate12 hRelBound hSix2 hSeven hProduct4 : F) (T : Γ)
    (h1 : w (b ^ 2 * e1) ≤ T) (h2 : w (b ^ 2 * e2) ≤ T) (h3 : w (b ^ 2 * e3) ≤ T)
    (h4 : w (b ^ 2 * hEstimate12) ≤ T) (h5 : w (b ^ 2 * hRelBound) ≤ T) (h6 : w (b ^ 2 * hSix2) ≤ T)
    (h7 : w (b ^ 2 * hSeven) ≤ T) (hMulLe33 : w (b ^ 2 * hProduct4) ≤ T) :
    w (b ^ 2 * (e1 + e2 + e3 + hEstimate12 - hRelBound + hSix2 - hSeven + hProduct4)) ≤ T := by
  rw [show b ^ 2 * (e1 + e2 + e3 + hEstimate12 - hRelBound + hSix2 - hSeven + hProduct4) = b ^ 2 * e1 + b ^ 2 * e2
      + b ^ 2 * e3 + b ^ 2 * hEstimate12 - b ^ 2 * hRelBound + b ^ 2 * hSix2 - b ^ 2 * hSeven + b ^ 2 * hProduct4 by ring]
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le
    (w.map_add_le (w.map_add_le h1 h2) h3) h4) h5) h6) h7) hMulLe33

theorem sum_ratio_bound_of_annihilator : LocalSymbolBounds → Val fun D u w δ q => LocalConfiguration D w u →
    w (((u 0 + u 1) / u 3) ^ 2 * ((quadraticSymbol D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) *
        (u 3 / u 2)) - quadraticSymbol D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) -
        quadraticSymbol D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (quadraticSymbol D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - quadraticSymbol D δ q ((u 0 +
          u 1) / u 3) (-u 1 / u 3) - quadraticSymbol D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (quadraticSymbol D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - quadraticSymbol D δ q ((u 0 +
          u 1) / u 3) (u 3 / u 2) - quadraticSymbol D δ q (u 3 / u 2) (u 3 / u 2)) +
      (quadraticSymbol D δ q (u 3 / u 2) (u 3 / u 2) - logDeriv2 D (u 3 / u 2) ^ 2) -
      (quadraticSymbol D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - quadraticSymbol D δ q (1 +
          ((u 0 + u 1) / u 3)) (-u 1 / u 3) - quadraticSymbol D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (quadraticSymbol D δ q (-1) (-u 1 / u 3) - logDeriv2 D (-u 1 / u 3) ^ 2) -
      (quadraticSymbol D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - quadraticSymbol D δ q (1 +
          ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - quadraticSymbol D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (quadraticSymbol D δ q (-1) ((u 0 + u 1) / u 3) - logDeriv2 D ((u 0 + u 1) / u 3) ^ 2))) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 +
          u 1) / u 3 * logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))))) ^ 2 := by
  intro hAlg K F _ _ _ _ _ D u hSolution w δ q hWeightAux4 hap hFrob2 hApproxDist
  obtain ⟨-, hTwoLe, hProbBound, hBSq, hBBound7, -, hTupleAux, hRatioPowEight, -, hFactorNeZero, -⟩ :=
    controlled_sum_div_three_bound K F D u hSolution w δ q hWeightAux4 hap hFrob2 hApproxDist
  obtain ⟨hOneLe2, hCTwoLe, hCLe, hCPowBound, hDBound5, hSixLe, hPowerBound17⟩ :=
    controlled_sum_ratio_power_bound K F D u hSolution w δ q hWeightAux4 hap hFrob2 hApproxDist
  have hL := hAlg.2.1 K F D u hSolution w δ q hWeightAux4 hap hFrob2
  have h3 : u 3 ≠ 0 := hSolution.ne 3
  have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hSolution.off 0 1 (by decide)) h3
  have hb1 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h; rw [h, map_zero] at hTwoLe; exact zero_ne_one hTwoLe
  have hU : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hSolution.ne 1)) h3
  have hW : u 3 / u 2 ≠ 0 := div_ne_zero h3 (hSolution.ne 2)
  have hProdNe3 := mul_ne_zero hb hW
  set M := max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
    (max (w ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) with hM
  have hJInv : w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 3 / u 2) (u 3 / u 2)) ≤ M := by
    simp [halfSymbol, symbol]
  have hS := controlled_auxiliary_max_bound D w δ ((u 0 + u 1) / u 3)
  have hX := mul_max_le_of_mul_le (w ((u 0 + u 1) / u 3))
  have hT := valuation_scaled_error_power_bound w ((u 0 + u 1) / u 3)
  apply valuation_two_error_terms_bound
  · exact hT _ _ _ (hL _ _ _ hU hProdNe3 hW).1
      (hX _ _ _ (hS _ _ _ hSixLe hProbBound hCTwoLe) (hS _ _ _ hPowerBound17 hOneLe2 hCTwoLe))
  · exact hT _ _ _ (hL _ _ _ hb hU hW).1
      (hX _ _ _ (hS _ _ _ hTupleAux hBSq hProbBound) (hS _ _ _ hCLe hOneLe2 hProbBound))
  · exact hT _ _ _ (hL _ _ _ hb hW hW).1
      (hX _ _ _ (hS _ _ _ hDBound5 hBSq hOneLe2) (hS _ _ _ hJInv hOneLe2 hOneLe2))
  · exact hT _ _ _ (hL _ _ _ hW hW hW).2.2.1 (by rw [← map_mul]; exact hOneLe2)
  · exact hT _ _ _ (hL _ _ _ hb1 hU hW).1
      (hX _ _ _ (hS _ _ _ hRatioPowEight hBBound7 hProbBound) (hS _ _ _ hCLe hOneLe2 hProbBound))
  · exact hT _ _ _ (hL _ _ _ hU hU hU).2.1 (by rw [← map_mul]; exact hProbBound)
  · exact hT _ _ _ (hL _ _ _ hb1 hb hW).1
      (hX _ _ _ (hS _ _ _ hFactorNeZero hBBound7 hBSq) (hS _ _ _ hCPowBound hOneLe2 hBSq))
  · exact hT _ _ _ (hL _ _ _ hb hb hb).2.1 (by rw [← map_mul]; exact hBSq)

theorem valuation_error_cross_term_bound {F : Type} [Field F] (w : Valuation F Γ) (b E j o : F) (M : Γ)
    (hE : w E ≤ w 2 * max (w j) (w o) * w o) (hj : w (b * j) ≤ M) (ho : w (b * o) ≤ M) :
    w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  have hm : w b * max (w j) (w o) ≤ M := by
    rcases max_choice (w j) (w o) with h | h <;> rw [h, ← map_mul] <;> assumption
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 2 * E) = w b ^ 2 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 2 * (w 2 * max (w j) (w o) * w o) := mul_le_mul_right hE _
    _ = w 2 * ((w b * max (w j) (w o)) * (w b * w o)) := by simp only [sq]; ac_rfl
    _ ≤ w 2 * (M * M) := mul_le_mul_right (mul_le_mul' hm ho') _
    _ = w 2 * M ^ 2 := by rw [sq]

theorem valuation_error_remainder_bound {F : Type} [Field F] (w : Valuation F Γ) (b E o : F) (M : Γ)
    (hb : w b ≤ 1) (hE : w E ≤ w 2 * w o ^ 2) (ho : w (b * o) ≤ M) :
    w (b ^ 4 * E) ≤ w 2 * M ^ 2 := by
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 4 * E) = w b ^ 4 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 4 * (w 2 * w o ^ 2) := mul_le_mul_right hE _
    _ = w b ^ 2 * (w 2 * (w b * w o) ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ 1 * (w 2 * M ^ 2) :=
        mul_le_mul' (pow_le_one' hb 2) (mul_le_mul_right (pow_le_pow_left' ho' 2) _)
    _ = w 2 * M ^ 2 := one_mul _

theorem ratio_error_bound_of_annihilator : LocalSymbolBounds → Val fun D u w δ q => LocalConfiguration D w u →
    w ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * quadraticSymbol D δ q (-u 1 / u 3) (1 +
        ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) /
        u 3) - ((u 0 + u 1) / u 3) * logDeriv2 D (-u 1 / u 3) * (logDeriv2 D ((u 0 + u 1) / u 3) - logDeriv2 D
        (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * quadraticSymbol D δ q ((u 0 + u 1) / u 3)
          (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * quadraticSymbol D δ q ((u 0 + u 1) / u 3)
          ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * logDeriv2 D ((u 0 + u 1) / u 3) * (logDeriv2 D ((u 0 +
          u 1) / u 3) - logDeriv2 D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (quadraticSymbol D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - logDeriv2 D ((u 0 +
          u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 +
          u 1) / u 3 * logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))))) ^ 2 := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hL, -, -⟩ := hA
  have hEstimates := hL K F D u hu w δ q h2 hap hfr
  obtain ⟨hb1, hb2, hU, hbSq, -, -, -, -, hValBound4, -, hJ6⟩ :=
    controlled_sum_div_three_bound K F D u hu w δ q h2 hap hfr hN
  set b := (u 0 + u 1) / u 3 with hbDef
  set U := -u 1 / u 3 with hUDef2
  set M := max (w (b * halfSymbol D δ (u 1 / u 3) b)) (max (w (b * logDeriv2 D (u 1 / u 3)))
    (w (logDeriv2 D (u 2 / u 3)))) with hMDef
  by_cases hNonneg6 : b = 0
  · rw [hNonneg6]; simp
  have hU3 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hbUpper : w b ≤ 1 := le_of_lt hb1
  have hi := (hEstimates U b U hU3 hNonneg6 hU3).2.2.2 hbUpper hb2
  have hj := (hEstimates b b b hNonneg6 hNonneg6 hNonneg6).2.2.2 hbUpper hb2
  have hk := (hEstimates b b b hNonneg6 hNonneg6 hNonneg6).2.2.1
  have e1 := valuation_error_cross_term_bound w b _ _ _ M hi hValBound4 hU
  have e2 := valuation_error_cross_term_bound w b _ _ _ M hj hJ6 hbSq
  have e3 := valuation_error_remainder_bound w b _ _ M hbUpper hk hbSq
  rw [map_div₀, map_pow, hb2, one_pow, div_one]
  exact Valuation.map_add_le w (Valuation.map_add_le w e1 e2) e3

theorem valuation_square_of_le_one {F : Type} [Field F] (w : Valuation F Γ) (x : F) (hx : w x ≤ 1) :
    w (1 + 2 * x + 3 * x ^ 2 + x ^ 3) ≤ 1 := by
  have e : (1 + 2 * x + 3 * x ^ 2 + x ^ 3 : F) =
      1 + (x + x) + (x ^ 2 + x ^ 2 + x ^ 2) + x ^ 3 := by ring
  have h2 : w (x ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 2
  have h3 : w (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 3
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (le_of_eq w.map_one) ?_) ?_) h3
  · exact w.map_add_le hx hx
  · exact w.map_add_le (w.map_add_le h2 h2) h2

theorem valuation_q_term_bound {F : Type} [Field F] (w : Valuation F Γ) (q : F → F) (g : F)
    (hb : ∀ g, w (q g) ≤ w g ^ 2) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have hpos : 0 < w g ^ 2 := pow_pos ((Valuation.pos_iff w).mpr hg) 2
  rw [map_div₀, map_pow, div_le_iff₀ hpos, one_mul]
  exact hb g

theorem valuation_quadratic_error_bound {F : Type} [Field F] (w : Valuation F Γ)
    (b errorTerm16 hbMem j quotFloor AlgNumbers P A : F) (M : Γ) (hb : w b ≤ 1) (h1b : w (1 + b) = 1)
    (hU : w (b * errorTerm16) ≤ M) (hLogDeriv : w (b * hbMem) ≤ M) (hj : w (b * j) ≤ M)
    (hLogQUpper : w quotFloor ≤ 1) (hQb : w AlgNumbers ≤ 1) (hP : b * (errorTerm16 - hbMem) = -P) (hA : w (P * errorTerm16) = w A) :
    w (-2 * (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * errorTerm16 * (errorTerm16 - hbMem) +
      b ^ 2 * (1 + b) ^ 2 * hbMem ^ 2 + b ^ 3 * (j ^ 2 + quotFloor * hbMem ^ 2 + AlgNumbers * errorTerm16 ^ 2 + errorTerm16 * hbMem)) /
      (1 + b) ^ 2) ≤ w 2 * max (w A) (M ^ 2) := by
  have e : b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * errorTerm16 * (errorTerm16 - hbMem) +
      b ^ 2 * (1 + b) ^ 2 * hbMem ^ 2 + b ^ 3 * (j ^ 2 + quotFloor * hbMem ^ 2 + AlgNumbers * errorTerm16 ^ 2 + errorTerm16 * hbMem) =
      -((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * (P * errorTerm16)) + ((1 + b) ^ 2 * (b * hbMem) ^ 2 +
        (b * (b * j) ^ 2 + b * quotFloor * (b * hbMem) ^ 2 + b * AlgNumbers * (b * errorTerm16) ^ 2 +
          b * (b * errorTerm16) * (b * hbMem))) := by
    linear_combination ((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * errorTerm16) * hP
  have hM2 : ∀ x y : F, w x ≤ M → w y ≤ M → w (x * y) ≤ M ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]; exact mul_le_mul' hx hy
  have hsq : ∀ c : F, w c ≤ M → w (c ^ 2) ≤ M ^ 2 := fun c hc => by
    rw [map_pow]; exact pow_le_pow_left' hc 2
  have hb3 : ∀ c : F, w c ≤ M ^ 2 → w (b * c) ≤ M ^ 2 := fun c hc => by
    rw [map_mul]; exact (mul_le_mul' hb hc).trans (by rw [one_mul])
  have hImage : ∀ Q c : F, w Q ≤ 1 → w c ≤ M → w (b * Q * c ^ 2) ≤ M ^ 2 := fun Q c hQ hc => by
    rw [mul_assoc]; refine hb3 _ ?_
    rw [map_mul]; refine (mul_le_mul' hQ (hsq c hc)).trans ?_
    rw [one_mul]
  have hX : w (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * errorTerm16 * (errorTerm16 - hbMem) +
      b ^ 2 * (1 + b) ^ 2 * hbMem ^ 2 + b ^ 3 * (j ^ 2 + quotFloor * hbMem ^ 2 + AlgNumbers * errorTerm16 ^ 2 + errorTerm16 * hbMem)) ≤
      max (w A) (M ^ 2) := by
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [Valuation.map_neg, map_mul, ← hA]
      exact ((mul_le_mul' (valuation_square_of_le_one w b hb) le_rfl).trans (by rw [one_mul])).trans
        (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine w.map_add_le ?_ ?_
      · rw [map_mul, map_pow, h1b, one_pow, one_mul]
        exact hsq _ hLogDeriv
      · refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
        · exact hb3 _ (hsq _ hj)
        · exact hImage quotFloor _ hLogQUpper hLogDeriv
        · exact hImage AlgNumbers _ hQb hU
        · rw [mul_assoc]; exact hb3 _ (hM2 _ _ hU hLogDeriv)
  rw [map_div₀, map_pow, h1b, one_pow, div_one, map_mul, Valuation.map_neg]
  exact mul_le_mul' le_rfl hX

theorem controlled_neg_two_term_bound : Val fun D u w δ q => LocalConfiguration D w u →
    w (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) /
        u 3) ^ 3) * logDeriv2 D (-u 1 / u 3) * (logDeriv2 D (-u 1 / u 3) - logDeriv2 D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * logDeriv2 D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 +
          u 1) / u 3) ^ 3 * quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * max (w (u 0 / u 3 * logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1)))
        ((max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) /
            u 3 * logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))))) ^ 2) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, hbNe2, hBasicOpenLe, hbSq, -, hValBound4, -⟩ := controlled_sum_div_three_bound K F D u hu w δ q h2 hap hfr hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hPair2 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hU3 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have hNonneg6 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hPair2 h3
  have hP : (u 0 + u 1) / u 3 * (logDeriv2 D (-u 1 / u 3) - logDeriv2 D ((u 0 + u 1) / u 3)) =
      -(u 0 / u 3 * logDeriv2 D (u 0 / u 1)) := by
    unfold logDeriv2
    simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
    field_simp
    ring
  have hA : w (u 0 / u 3 * logDeriv2 D (u 0 / u 1) * logDeriv2 D (-u 1 / u 3)) =
      w (u 0 / u 3 * logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1)) := by
    have hBlockU : logDeriv2 D (-u 1 / u 3) = logDeriv2 D (u 1 / u 3) := by
      unfold logDeriv2; rw [neg_div, map_neg, neg_div_neg_eq]
    rw [hBlockU, mul_right_comm]
  unfold quadraticSymbol
  exact valuation_quadratic_error_bound w _ _ _ _ _ _ _ _ _ hb1.le hbNe2 hBasicOpenLe hbSq hValBound4
    (valuation_q_term_bound w q _ hfr.bound hU3) (valuation_q_term_bound w q _ hfr.bound hNonneg6) hP hA

theorem controlled_block_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) :
    (u 0 + u 1) * logDeriv2 D (u 1 / u 3) = -(u 0 * logDeriv2 D (u 0 / u 1) + u 2 * logDeriv2 D (u 2 / u 3)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    field_simp
    linear_combination e
  have hD : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    have e := congrArg D hs
    rwa [D.map_add, D.map_add, D.map_neg, D.map_one_eq_zero, neg_zero] at e
  have hl := D.leibniz (u 0 / u 1) (u 1 / u 3)
  rw [show u 0 / u 1 * (u 1 / u 3) = u 0 / u 3 by field_simp, smul_eq_mul, smul_eq_mul] at hl
  have he : D (u 0 / u 1) = (D (u 0 / u 3) - u 0 / u 1 * D (u 1 / u 3)) * (u 3 / u 1) := by
    rw [hl]
    field_simp
    ring
  have key : (u 0 + u 1) * logDeriv2 D (u 1 / u 3) + (u 0 * logDeriv2 D (u 0 / u 1) + u 2 * logDeriv2 D (u 2 / u 3)) =
      u 3 * (D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3)) := by
    unfold ArithmeticCore.DiophantineExamples.logDeriv2
    rw [he]
    field_simp
    ring
  rw [hD, mul_zero] at key
  linear_combination key

theorem valuation_mul_of_factor_bound {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (hb : w b = 1) :
    w (a * b) = w a := by
  rw [map_mul, hb, mul_one]

theorem controlled_coordinate_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k : Fin 4) (hk : n746359 w u = w (u k)) :
    pp D w u i j = w (u i * u j * logDeriv2 D (u i / u j) ^ 7 / u k ^ 2) := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [hk, map_div₀, map_pow]

theorem controlled_nu_zero_ratio_bound : Val fun D u w δ _ => LocalConfiguration D w u →
    nu2 w u (u 0 / u 3 * logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) / u 0) ≤ localValuationBound D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hN
  obtain ⟨-, hb1, hBBound⟩ := hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hNonzero : ∀ i, w (u i) ≠ 0 := fun i h => hu.ne i ((Valuation.zero_iff w).1 h)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hPair2 : w (u 0) = w (u 1) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 1) (y := u 0 + u 1)
      (by rwa [Valuation.map_neg])
    rwa [show -u 1 + (u 0 + u 1) = u 0 by ring, Valuation.map_neg] at e
  have hSum23Eq : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have h23 : w (u 2) = w (u 3) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 3) (y := u 2 + u 3)
      (by rwa [Valuation.map_neg, hSum23Eq, Valuation.map_neg])
    rwa [show -u 3 + (u 2 + u 3) = u 2 by ring, Valuation.map_neg] at e
  have hQPowerBound : w (u 1 / u 0) = 1 := by rw [map_div₀, hPair2, div_self (hNonzero 1)]
  have hCombo23Scaled : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self (hNonzero 3)]
  have hnA : n746359 w u = max (w (u 1)) (w (u 3)) := by
    apply le_antisymm
    · unfold ArithmeticCore.ValuationComplexes.n746359
      refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hPair2, h23]
    · exact max_le (valuation_le_coord_max2 w u 1) (valuation_le_coord_max2 w u 3)
  have hep : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j => by
    unfold ArithmeticCore.DiophantineExamples.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hLt : (f670928 D w u * o153732 D w u) ^ 7 ≤ localValuationBound D w δ u := by
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7 ≤
      localValuationBound D w δ u := by
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hX : nu2 w u (u 0 / u 3 * logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) / u 0) =
      w ((u 0 * logDeriv2 D (u 0 / u 1)) ^ 7 *
        (u 1 ^ 2 * u 2 ^ 2 * logDeriv2 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.nu2
    rw [Fin.prod_univ_four]
    congr 2
    field_simp
  rw [hX]
  rcases le_or_gt (w (u 1)) (w (u 3)) with haAux | hga
  · have hk : n746359 w u = w (u 3) := by rw [hnA, max_eq_right haAux]
    refine le_trans (pow_le_pow_left'      ?_ 7) hLt
    calc w ((u 0 * logDeriv2 D (u 0 / u 1)) ^ 7 *
          (u 1 ^ 2 * u 2 ^ 2 * logDeriv2 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
        = w (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 3 ^ 2 *
          (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7 / u 3 ^ 2) * (u 2 / u 3) ^ 2) := by
          congr 1
          field_simp
      _ = pp D w u 1 3 * pp D w u 0 1      := by
          rw [valuation_mul_of_factor_bound w _ ((u              2 / u 3) ^ 2) (by rw [map_pow, hCombo23Scaled, one_pow]),
            controlled_coordinate_ratio_bound D w u 1                3 3 hk, controlled_coordinate_ratio_bound D w u 0 1 3 hk, ← map_mul]
      _ ≤ f670928 D w u * o153732 D w u := mul_le_mul' (hep 1 3) (le_max_left _ _)
  · have hk : n746359 w u = w (u 1) := by rw [hnA, max_eq_left hga.le]
    have hFourK : pairMaxRatio w u = w (u 3 / u 1) := by
      unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
      rw [hPair2, h23, max_self, max_self, min_eq_right hga.le, hk, map_div₀]
    have auxiliaryBlockCompatibility := controlled_block_ratio_bound D u            hu
    rcases le_or_gt (w (u 0 * logDeriv2 D (u 0 / u 1))) (w (u 2 * logDeriv2 D (u 2 / u 3))) with hle | hlt
    · refine le_trans (pow_le_pow_left'    ?_ 7) hLt
      have hUpper : w (u 3 / u 1) ≤ 1     := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2  (hNonzero 1))).2 hga.le
      calc w ((u 0 * logDeriv2 D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * logDeriv2 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w ((u 0 * logDeriv2 D (u 0 / u 1)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * logDeriv2 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := map_mul _ _ _
        _ ≤ w ((u 2 * logDeriv2 D (u 2 / u 3)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * logDeriv2 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := by
            refine mul_le_mul' ?_ le_rfl
            rw [map_pow, map_pow]
            exact pow_le_pow_left' hle     7
        _ = w ((u 2 * logDeriv2 D (u 2 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * logDeriv2 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) :=
            (map_mul _ _ _).symm
        _ = w (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
            ((u 1 / u 0) ^ 6 * (u 2 /      u 3) ^ 8) * (u 3 / u 1)) := by
            congr 1
            field_simp
        _ = w (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 1 ^ 2)) * w (u 3 / u 1) := by
            rw [map_mul w (u 1 * u 3 *     logDeriv2 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
              (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
              ((u 1 / u 0) ^ 6 * (u 2      / u 3) ^ 8)) (u 3 / u 1)]
            rw [valuation_mul_of_factor_bound w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 8)
              (by rw [map_mul, map_pow,    map_pow, hQPowerBound, hCombo23Scaled, one_pow, one_pow, one_mul])]
        _ ≤ w (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 1 ^ 2)) := mul_le_of_le_one_right' hUpper
        _ = pp D w u 1 3 * pp D w u 2      3 := by
            rw [controlled_coordinate_ratio_bound D w                u 1 3 1 hk,
                controlled_coordinate_ratio_bound D w u 2 3 1 hk, ← map_mul]
        _ ≤ f670928 D w u * o153732 D w u := mul_le_mul' (hep 1 3) (le_max_right _ _)
    · have hValIff : w ((u 0 + u 1) * logDeriv2 D (u 1 / u 3)) = w (u 0 * logDeriv2 D (u 0 / u 1)) := by
        rw [auxiliaryBlockCompatibility, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w hlt]
      refine le_trans (pow_le_pow_left'    ?_ 7) hz2
      calc w ((u 0 * logDeriv2 D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * logDeriv2 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w (((u 0 + u 1) * logDeriv2 D (u 1 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * logDeriv2 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) := by
            rw [map_mul, map_mul, map_pow, map_pow, hValIff]
        _ = w (((u 0 + u 1) / u 1) ^ 7     * (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 1 ^ 2) ^ 2 /
            (u 3 / u 1) ^ 5 * ((u 1 /      u 0) ^ 6 * (u 2 / u 3) ^ 2)) := by
            congr 1
            field_simp
        _ = (w (u 0 + u 1) / n746359 w u) ^ 7 * pp D w u 1 3 ^ 2 / pairMaxRatio w u ^ 5 := by
            rw [valuation_mul_of_factor_bound w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 2)
              (by rw [map_mul, map_pow,    map_pow, hQPowerBound, hCombo23Scaled, one_pow, one_pow, one_mul]),
              controlled_coordinate_ratio_bound D w u                1 3 1 hk, hFourK, hk]
            simp only [map_div₀, map_mul,  map_pow]
        _ ≤ (w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5 := by
            simp only [div_eq_mul_inv]
            exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (hep 1 3) 2)) le_rfl

theorem controlled_nu_sum_ratio_bound : Val fun D u w δ _ => LocalConfiguration D w u →
    nu2 w u (((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 / u 0) ≤
      localValuationBound D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hPair2 : w (u 0) = w (u 1) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    calc w (u 0) = w ((u 0 + u 1) + -u 1) := congrArg w e
      _ = w (-u 1) := Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg]; exact hN.2.1)
      _ = w (u 1) := Valuation.map_neg _ _
  have hz : symbolOrMinorSize D w δ u ^ 14 ≤ localValuationBound D w δ u := by
    unfold localValuationBound
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine le_trans ?_ hz
  simp only [symbolOrMinorSize, hN, ↓reduceIte]
  have hE : (∏ i, u i) ^ 2 * (((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 /
      u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * scaledPairSumHalfSymbol D δ u ^ 14 * (u 1 ^ 14 / u 0 ^ 8) := by
    unfold scaledPairSumHalfSymbol
    field_simp
  have ha : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr hu0
  have h6 : w (u 1) ^ 14 / w (u 0) ^ 8 = w (u 0) ^ 6 := by
    rw [← hPair2, show (14 : ℕ) = 6 + 8 from rfl, pow_add, mul_div_assoc,
      div_self (pow_ne_zero _ ha), mul_one]
  unfold nu2
  rw [hE, map_mul, map_mul, map_div₀, map_pow, map_pow, map_pow, map_pow, h6, map_mul, map_pow]
  have hle : w (u 0) ^ 6 ≤ n746359 w u ^ 6 := pow_le_pow_left' (valuation_le_coord_max2 w u 0) 6
  calc (w (∏ i, u i) ^ 2 * w (scaledPairSumHalfSymbol D δ u) ^ 14 * w (u 0) ^ 6) ^ 7
      ≤ (w (∏ i, u i) ^ 2 * w (scaledPairSumHalfSymbol D δ u) ^ 14 * n746359 w u ^ 6) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right hle _) 7
    _ = (w (∏ i, u i) * w (scaledPairSumHalfSymbol D δ u) ^ 7 * n746359 w u ^ 3) ^ 14 := by
        simp only [mul_pow, ← pow_mul]

theorem seventh_mul_max_bound (a c e : Γ) (heProp : e ≤ a) (hec : e ≤ c) :
    e ^ 7 * max a c ^ 6 * min a c ^ 5 ≤ a ^ 6 * c ^ 12 := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, min_eq_left h]
    have h7 : e ^ 7 ≤ a * c ^ 6 := by
      rw [pow_succ']
      exact (mul_le_mul_left heProp _).trans (mul_le_mul_right (pow_le_pow_left' hec 6) _)
    calc e ^ 7 * c ^ 6 * a ^ 5 ≤ a * c ^ 6 * c ^ 6 * a ^ 5 :=
          mul_le_mul_left (mul_le_mul_left h7 _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · rw [max_eq_left h, min_eq_right h]
    calc e ^ 7 * a ^ 6 * c ^ 5 ≤ c ^ 7 * a ^ 6 * c ^ 5 :=
          mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hec 7) _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem seventh_ratio_max_bound (a c e l : Γ) (ha : a ≠ 0) (hc : c ≠ 0) (heProp : e ≤ a)
    (hec : e ≤ c) :
    (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a ≤
      (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 := by
  rcases eq_or_ne l 0 with hl | hl
  · simp [hl]
  rcases eq_or_ne e 0 with he | he
  · simp [he]
  have hN : max a c ≠ 0 := by rcases max_choice a c with h | h <;> rw [h] <;> assumption
  have hm : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have e1 : (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a =
      e ^ 14 * l ^ 14 / (a ^ 4 * c ^ 10) := by
    field_simp
  have e2 : (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 =
      e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 / (max a c ^ 6 * min a c ^ 5) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (zero_lt_iff.2 (by simp [ha, hc]))
    (zero_lt_iff.2 (by simp [hN, hm]))]
  calc e ^ 14 * l ^ 14 * (max a c ^ 6 * min a c ^ 5)
      = e ^ 7 * l ^ 14 * (e ^ 7 * max a c ^ 6 * min a c ^ 5) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ e ^ 7 * l ^ 14 * (a ^ 6 * c ^ 12) := mul_le_mul_right (seventh_mul_max_bound a c e heProp hec) _
    _ = e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 * (a ^ 4 * c ^ 10) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem controlled_nu_scaled_ratio_bound : Val fun D u w δ _ => LocalConfiguration D w u →
    nu2 w u (((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3)) ^ 2 / u 0) ≤ localValuationBound D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hPair2, hLt03⟩ := hN
  have hSqrtLe4 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hEntry01 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w hPair2]
  have hPP23Eq : w (u 2) = w (u 3) := by
    have : u 2 = (u 2 + u 3) - u 3 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w (by rw [hSqrtLe4, Valuation.map_neg]; exact hLt03)]
  have hnA : ArithmeticCore.ValuationComplexes.n746359 w u = max (w (u 1)) (w (u 3)) := by
    unfold ArithmeticCore.ValuationComplexes.n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hEntry01, hPP23Eq]
    · exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have hFourK : ArithmeticCore.ValuationComplexes.pairMaxRatio w u = min (w (u 1)) (w (u 3)) /
      ArithmeticCore.ValuationComplexes.n746359 w u := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [hEntry01, hPP23Eq, max_self, max_self]
  have hep : ArithmeticCore.DiophantineExamples.pp D w u 1 3 ≤ ArithmeticCore.DiophantineExamples.f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  unfold ArithmeticCore.DiophantineExamples.pp at hep
  unfold nu2 ArithmeticCore.DiophantineExamples.localValuationBound
  refine le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' ?_ 7))
  have hScaleEstimate13 : w (u 1) * w (u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7 / max (w (u 1)) (w (u 3)) ^ 2 ≤
      ArithmeticCore.DiophantineExamples.f670928 D w u := by
    rw [← hnA]
    simpa only [map_mul, map_pow] using hep
  rw [hFourK, hnA]
  calc _ = (w (u 1) * w (u 1) * w (u 3) * w (u 3)) ^ 2 *
        ((w (u 0 + u 1) / w (u 3) * w (logDeriv2 D (u 1 / u 3))) ^ 2 / w (u 1)) ^ 7 / w (u 1) := by
        simp only [Fin.prod_univ_four, map_mul, map_div₀, map_pow, hEntry01, hPP23Eq]
    _ ≤ _ := seventh_ratio_max_bound _ _ _ _ ((map_ne_zero w).2 (hu.ne 1))
        ((map_ne_zero w).2 (hu.ne 3))
        hPair2.le hLt03.le
    _ ≤ _ := by
        simp only [div_eq_mul_inv]
        have h2 := pow_le_pow_left' (by simpa only [div_eq_mul_inv] using hScaleEstimate13) 2
        exact mul_le_mul_left (mul_le_mul_right h2 _) _

theorem nu_bound_of_coordinate_estimate {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hAux2 : w (u 1) = w (u 0)) (h23 : w (u 2) = w (u 3)) :
    n746359 w u = max (w (u 0)) (w (u 3)) := by
  apply le_antisymm
  · unfold n746359
    refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [hAux2, h23]
  · unfold n746359
    exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))

theorem controlled_block_vector_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (h0 : u 0 ≠ 0)
    (h1 : u 1 ≠ 0) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0) :
    -u 2 * logDeriv2 D (u 2 / u 3) = (u 0 + u 1) * logDeriv2 D (u 1 / u 3) + u 0 * logDeriv2 D (u 0 / u 1) := by
  have e : u 2 / u 3 = -1 - u 1 / u 3 - u 0 / u 1 * (u 1 / u 3) := by
    field_simp
    linear_combination hs
  have hD : D (u 2 / u 3) =
      -D (u 1 / u 3) - (u 0 / u 1 * D (u 1 / u 3) + u 1 / u 3 * D (u 0 / u 1)) := by
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring
  unfold logDeriv2
  rw [hD]
  field_simp
  ring

theorem controlled_nu_block_vector_bound : Val fun D u w δ _ => LocalConfiguration D w u →
    nu2 w u (logDeriv2 D (u 2 / u 3) ^ 2 / u 0) ≤ localValuationBound D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hb1, hBBound⟩ := hN
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hNonzero := hu.ne
  have hAux2 : w (u 1) = w (u 0) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rw [add_sub_cancel_right] at this
    exact this.symm
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = -(u 0 + u 1) - u 3 by linear_combination hs]
    exact Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])
  have hWNeZero2 : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hNonzero i)
  have hA := nu_bound_of_coordinate_estimate w u hAux2 h23
  have hLt : (f670928 D w u * o153732 D w u) ^ 7 ≤ localValuationBound D w δ u := by
    unfold localValuationBound
    exact le_max_of_le_left (le_max_left _ _)
  have hep : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  unfold nu2
  rw [Fin.prod_univ_four]
  rcases le_or_gt (w (u 3)) (w (u 0)) with hle | hlt
  · have hA' : n746359 w u = w (u 0) := by rw [hA, max_eq_left hle]
    have e : (u 0 * u 1 * u 2 * u 3) ^      2 * (logDeriv2 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
        (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 * (u 1 / u 0) ^ 2 := by
      field_simp [hNonzero 0]
    have hp : w (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      unfold pp
      rw [hA', Valuation.map_div, Valuation.map_pow]
    have h1 : w (u 1 / u 0) = 1 := by rw    [Valuation.map_div, hAux2, div_self (hWNeZero2 0)]
    rw [e, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hp, h1, one_pow, mul_one]
    refine le_trans (pow_le_pow_left' ?_    7) hLt
    rw [sq]
    exact mul_le_mul' (hep 2 3) (le_max_right _ _)
  · have hA' : n746359 w u = w (u 3) := by rw [hA, max_eq_right hlt.le]
    by_cases ho : logDeriv2 D (u 2 / u 3) = 0
    · rw [ho]
      simp
    have auxiliaryBlockCompatibility := controlled_block_vector_estimate D u hs          (hNonzero 0) (hNonzero 1)
        (hNonzero 2) (hNonzero 3)
    have hBounded3 : w (u 2 * logDeriv2 D (u 2 / u 3)) ≤
        max (w ((u 0 + u 1) * logDeriv2 D (u 1 / u 3))) (w (u 0 * logDeriv2 D (u 0 / u 1))) := by
      rw [← Valuation.map_neg, ← neg_mul,   auxiliaryBlockCompatibility]
      exact Valuation.map_add w _ _
    have hpos : w (u 2 * logDeriv2 D (u 2 / u 3)) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (mul_ne_zero (hNonzero 2) ho)
    have hPos4 : 0 < w (u 2 * logDeriv2 D (u 2 / u 3)) := lt_of_le_of_ne zero_le (Ne.symm hpos)
    have h32 : w (u 3 / u 2) = 1 := by      rw [Valuation.map_div, h23, div_self (hWNeZero2 3)]
    have hPowBound : 0 < w (u 3) := lt_of_le_of_ne zero_le (Ne.symm (hWNeZero2 3))
    rcases le_max_iff.1 hBounded3 with hc | hc
    · have hL : logDeriv2 D (u 1 / u 3) ≠ 0 := by
        rintro hL
        rw [hL, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have hPair2 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (logDeriv2 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          ((u 0 + u 1) / u 3) ^ 7 * (u      1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5 *
          (u 2 * logDeriv2 D (u 2 / u 3) / ((u 0 + u 1) * logDeriv2 D (u 1 / u 3))) ^ 14 *
          ((u 0 + u 1) / u 3) ^ 6 * ((u     0 + u 1) / u 0) * (u 3 / u 2) ^ 12 := by
        field_simp [hNonzero 0, hNonzero 1, hNonzero 2, hNonzero 3]
      have weight_const_eq_mul_sum : w (u 2 * logDeriv2 D (u 2 / u 3) / ((u 0 + u 1) * logDeriv2 D (u 1 / u 3))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  hPos4 hc)).2 hc
      have slack : w ((u 0 + u 1) / u 3) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ hPowBound).2 hBBound.le
      have hSubstEval : w ((u 0 + u 1) / u 0) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_le_of_ne  zero_le (Ne.symm (hWNeZero2 0)))).2
          ((Valuation.map_add w _ _).trans  (by rw [hAux2, max_self]))
      have hY : w (((u 0 + u 1) / u 3)      ^ 7 * (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5) =
          (w (u 0 + u 1) / n746359 w u) ^ 7 * pp D w u 1 3 ^ 2 / (w (u 0) / w (u 3)) ^ 5 := by
        unfold pp
        rw [hA']
        simp only [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
      have hFourK : pairMaxRatio w u = w (u 0) / w (u 3) := by
        unfold pairMaxRatio
        rw [hAux2, h23, max_self, max_self, min_eq_left hlt.le, hA']
      have htLower : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7 ≤
          localValuationBound D w δ u := by
        unfold localValuationBound
        exact le_max_of_le_left (le_max_right _ _)
      refine le_trans (pow_le_pow_left'     ?_ 7) htLower
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hY, hFourK]
      refine le_trans (mul_le_one' (mul_le_one' (mul_le_one' le_rfl (pow_le_one' weight_const_eq_mul_sum 14))
        (pow_le_one' slack 6)) hSubstEval) ?_
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hep 1 3) 2) _) _
    · have hO : logDeriv2 D (u 0 / u 1) ≠ 0 := by
        rintro hO
        rw [hO, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (logDeriv2 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 3 ^ 2 *
            (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7 / u 3 ^ 2) *
          (u 2 * logDeriv2 D (u 2 / u 3) / (u 0 * logDeriv2 D (u 0 / u 1))) ^ 7 *
          (u 1 / u 3) * (u 3 / u 2) ^ 6     := by
        field_simp [hNonzero 0, hNonzero 1, hNonzero 2, hNonzero 3]
      have weight_const_eq_mul_sum : w (u 2 * logDeriv2 D (u 2 / u 3) / (u 0 * logDeriv2 D (u 0 / u 1))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  hPos4 hc)).2 hc
      have hWPair13 : w (u 1 / u 3) ≤ 1 := by
        rw [Valuation.map_div, hAux2]
        exact (div_le_one₀ hPowBound).2 hlt.le
      have hPair23 : w (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 / u 3 ^ 2) = pp D w u 2 3 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      have hPair01 : w (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7 / u 3 ^ 2) = pp D w u 0 1 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      refine le_trans (pow_le_pow_left'     ?_ 7) hLt
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hPair23, hPair01]
      refine le_trans (mul_le_one' (mul_le_one' le_rfl (pow_le_one' weight_const_eq_mul_sum 7)) hWPair13) ?_
      exact mul_le_mul' (hep 2 3) (le_max_left _ _)

end controlled_approx_estimate

theorem controlled_auxiliary_value_bound : LocalSymbolBounds → Val fun D u w δ q => LocalConfiguration D w u →
    w (hAConditions D δ q u - hAConditions D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * max
      (w (u 0 / u 3 * logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1)))
      (max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ^ 2) := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  rw [controlled_approx_estimate.approximable_family_of_ratio_bounds K F D u hu δ q]
  have hE := controlled_approx_estimate.sum_ratio_bound_of_annihilator hA K F D u hu w δ q h2 hap hfr hN
  have hF := controlled_approx_estimate.ratio_error_bound_of_annihilator hA K F D u hu w δ q h2 hap hfr hN
  have hG := controlled_approx_estimate.controlled_neg_two_term_bound K F D u hu w δ q h2 hap hfr hN
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) hG)
  · rw [Valuation.map_neg]
    exact hE.trans (mul_le_mul_right (le_max_right _ _) _)
  · exact hF.trans (mul_le_mul_right (le_max_right _ _) _)


theorem controlled_approx_estimate : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q => LocalConfiguration D w u →
    nu2 w u (hAConditions D δ q u / u 0 - hAConditions D δ q (u ∘ Equiv.swap 2 3) / u 0) ≤ w 2 ^ 49 * localValuationBound D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hΔ := controlled_auxiliary_value_bound hA K F D u hu w δ q h2 hap hfr hN
  rw [← sub_div]
  have key : ∀ m : F, w (hAConditions D δ q u - hAConditions D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * w m →
      nu2 w u (m / u 0) ≤ localValuationBound D w δ u →
      nu2 w u ((hAConditions D δ q u - hAConditions D δ q (u ∘ Equiv.swap 2 3)) / u 0) ≤ w 2 ^ 49 * localValuationBound D w δ u :=
    fun m h1 h3 => (coordinate_perturbation_bound w u _ m h1).trans (mul_le_mul_right h3 _)
  rcases le_total (max (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ^ 2)
      (w (u 0 / u 3 * logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1))) with hx | hx
  · rw [max_eq_left hx] at hΔ
    exact key _ hΔ (controlled_approx_estimate.controlled_nu_zero_ratio_bound K F D u hu w δ q h2 hap hfr hN)
  · rw [max_eq_right hx] at hΔ
    rcases max_choice (w ((u 0 + u 1) / u 3 * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) with hj | hj
    · rw [hj, ← map_pow] at hΔ
      exact key _ hΔ (controlled_approx_estimate.controlled_nu_sum_ratio_bound K F D u hu w δ q h2 hap hfr hN)
    · rw [hj] at hΔ
      rcases max_choice (w ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))
        with hc | hc
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (controlled_approx_estimate.controlled_nu_scaled_ratio_bound K F D u hu w δ q h2 hap hfr hN)
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (controlled_approx_estimate.controlled_nu_block_vector_bound K F D u hu w δ q h2 hap hfr hN)

theorem approximation_bound_of_conditions {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (map_eq_zero w).1 (le_antisymm h zero_le)

theorem approximation_error_of_conditions {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at h
    rwa [sub_self, zero_sub, Valuation.map_neg] at h
  refine ⟨h1, ?_⟩
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, map_one, max_self, mul_one] at h
  rw [show δ (-1) = -(δ 0 - δ 1 - δ (-1)) - δ 1 by rw [approximation_bound_of_conditions hap]; ring]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem char_zero_scalar_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (show (2 : K) ≠ 0 from two_ne_zero)
  rwa [map_ofNat, map_zero] at h

theorem pairing_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold ArithmeticCore.DiophantineExamples.logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem pairing_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) : logDeriv2 D 1 = 0 := by
  unfold ArithmeticCore.DiophantineExamples.logDeriv2
  rw [Derivation.map_one_eq_zero, zero_div]

theorem pairing_product_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : logDeriv2 D (1 / g) = -logDeriv2 D g := by
  have h := D.leibniz g (1 / g)
  rw [mul_one_div_cancel hg, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold ArithmeticCore.DiophantineExamples.logDeriv2
  rw [div_div_eq_mul_div, div_one]
  linear_combination (-1 : F) * h

theorem pairing_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : halfSymbol D δ h g = -halfSymbol D δ g h := by
  unfold ArithmeticCore.DiophantineExamples.halfSymbol ArithmeticCore.ValuationComplexes.symbol
  ring

theorem pairing_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : halfSymbol D δ g g = 0 := by
  unfold ArithmeticCore.DiophantineExamples.halfSymbol ArithmeticCore.ValuationComplexes.symbol
  simp

theorem pairing_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold ArithmeticCore.DiophantineExamples.quadraticSymbol
  rw [pairing_ratio_identity D δ g h]
  ring

theorem div_product_bound_of_le_mul {x y c d : Γ} (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≤ d * c) :
    x * y / c / d ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.2 hd), div_le_iff₀ (zero_lt_iff.2 hc)]
  calc x * y ≤ d * c * y := mul_le_mul_left hx y
    _ = y * d * c := by rw [mul_comm, ← mul_assoc]

theorem pairing_div_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hTwoNe2 : (2 : F) ≠ 0) (c h : F)
    (hc : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (halfSymbol D δ c h) ≤ w (logDeriv2 D h) := by
  have e : halfSymbol D δ c h = δ c * logDeriv2 D h / c / 2 := by
    unfold ArithmeticCore.DiophantineExamples.halfSymbol ArithmeticCore.ValuationComplexes.symbol
        ArithmeticCore.DiophantineExamples.logDeriv2
    simp only [hc, mul_zero, sub_zero]
    ring
  rw [e, map_div₀, map_div₀, map_mul, hwc]
  exact div_product_bound_of_le_mul one_ne_zero ((Valuation.ne_zero_iff w).2 hTwoNe2) (by rwa [mul_one])

theorem pairing_normalization_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (hTwoNe2 : (2 : F) ≠ 0) (g g' h : F) (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) ≤ w (logDeriv2 D h) := by
  have e : halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) * logDeriv2 D h / (g * g') / 2 := by
    unfold ArithmeticCore.DiophantineExamples.halfSymbol ArithmeticCore.ValuationComplexes.symbol
        ArithmeticCore.DiophantineExamples.logDeriv2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_div₀, map_mul]
  exact div_product_bound_of_le_mul ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    ((Valuation.ne_zero_iff w).2 hTwoNe2) (by rw [map_mul]; exact hap.mul g g')

theorem valuation_three_term_sum_bound {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hy : w y ≤ T) (hz : w z ≤ T) : w x ≤ T := by
  rw [show x = x - y - z + y + z by ring]
  exact Valuation.map_add_le w (Valuation.map_add_le w h hy) hz

theorem valuation_three_term_sub_bound {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hx : w x ≤ T) (hy : w y ≤ T) : w z ≤ T := by
  rw [show z = x - y - (x - y - z) by ring]
  exact Valuation.map_sub_le w (Valuation.map_sub_le w hx hy) h

theorem pairing_three_term_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticCorrectionBounds w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) : w (quadraticSymbol D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hj : w (halfSymbol D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hg' : w (logDeriv2 D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (logDeriv2 D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow,
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx))), one_mul]
    exact hfr.bound x
  unfold ArithmeticCore.DiophantineExamples.quadraticSymbol
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq g hg)) (pow_le_pow_left' hh' 2)
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq h hh)) (pow_le_pow_left' hg' 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hg' hh'

theorem pairing_permuted_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {g h : F} {T : Γ}
    (hj : w (halfSymbol D δ g h) ≤ T) (hg : w (logDeriv2 D g) ≤ T) (hh : w (logDeriv2 D h) ≤ T) :
    size D w δ g h ≤ T :=
  max_le hj (max_le hg hh)

theorem pairing_bound_over_alg_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
        (hL : QuadraticSymbolBounds)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    w (quadraticSymbol D δ q (-a / b) (-1 / b) - quadraticSymbol D δ q (-a) (-b)) ≤
      w 2 * max (w (halfSymbol D δ a b)) (max (w (logDeriv2 D a)) (w (logDeriv2 D b))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hap hfr
  have hTwoNe2 : (2 : F) ≠ 0 := char_zero_scalar_estimate (K := K)
  have hTChar : w (halfSymbol D δ a b) ≤ max (w (halfSymbol D δ a b)) (max (w (logDeriv2 D a)) (w (logDeriv2 D b))) :=
    le_max_left _ _
  have hTPowA : w (logDeriv2 D a) ≤ max (w (halfSymbol D δ a b)) (max (w (logDeriv2 D a)) (w (logDeriv2 D b))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hBoundAux4 : w (logDeriv2 D b) ≤ max (w (halfSymbol D δ a b)) (max (w (logDeriv2 D a)) (w (logDeriv2 D b))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  generalize max (w (halfSymbol D δ a b)) (max (w (logDeriv2 D a)) (w (logDeriv2 D b))) = T at hTChar hTPowA hBoundAux4 ⊢
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have hm : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hA : -a ≠ 0 := neg_ne_zero.2 ha
  have hB : -b ≠ 0 := neg_ne_zero.2 hb
  have hDataZ : -1 / b ≠ 0 := div_ne_zero hm hb
  have hNAux5 : -(-1 / b) ≠ 0 := neg_ne_zero.2 hDataZ
  have hz : ∀ x : F, logDeriv2 D x = 0 → w (logDeriv2 D x) ≤ T := fun x hx => by
    rw [hx, map_zero]
    exact zero_le
  have hOpen : w (logDeriv2 D (-a)) ≤ T := by rw [pairing_difference_identity]; exact hTPowA
  have hBlockBVal : w (logDeriv2 D (-b)) ≤ T := by rw [pairing_difference_identity]; exact hBoundAux4
  have hBlockInvB : w (logDeriv2 D (-1 / b)) ≤ T := by
    rw [neg_div, pairing_difference_identity, pairing_product_identity D b hb, Valuation.map_neg]
    exact hBoundAux4
  have hLowBound : w (logDeriv2 D (-(-1 / b))) ≤ T := by rw [pairing_difference_identity]; exact hBlockInvB
  have one_le_I_one : logDeriv2 D 1 = 0 := pairing_sum_identity D
  have hBlockUnitZero : logDeriv2 D (-1) = 0 := by rw [pairing_difference_identity]; exact one_le_I_one
  obtain ⟨d1, one_dominated⟩ := approximation_error_of_conditions hap
  have exists_unit_tuple_of_gradient_det : ∀ x, w (halfSymbol D δ 1 x) ≤ w (logDeriv2 D x) := fun x =>
    pairing_div_product_bound D w δ hTwoNe2 1 x (Derivation.map_one_eq_zero D) (map_one w) d1
  have hNegOneLe : ∀ x, w (halfSymbol D δ (-1) x) ≤ w (logDeriv2 D x) := fun x =>
    pairing_div_product_bound D w δ hTwoNe2 (-1) x (by rw [map_neg, Derivation.map_one_eq_zero, neg_zero])
      (by rw [Valuation.map_neg, map_one]) one_dominated
  have hNegBA : w (halfSymbol D δ (-b) a) ≤ T := by
    have e := pairing_normalization_bound D w δ hap hTwoNe2 (-1) b a hm hb ha
    rw [neg_one_mul] at e
    refine valuation_three_term_sum_bound w (le_trans e hTPowA) (le_trans (hNegOneLe a) hTPowA) ?_
    rw [pairing_ratio_identity, Valuation.map_neg]
    exact hTChar
  have hNegANegB : w (halfSymbol D δ (-a) (-b)) ≤ T := by
    have e := pairing_normalization_bound D w δ hap hTwoNe2 (-1) a (-b) hm ha hB
    rw [neg_one_mul] at e
    refine valuation_three_term_sum_bound w (le_trans e hBlockBVal) (le_trans (hNegOneLe (-b)) hBlockBVal) ?_
    rw [pairing_ratio_identity, Valuation.map_neg]
    exact hNegBA
  have hNegBNegA : w (halfSymbol D δ (-b) (-a)) ≤ T := by
    rw [pairing_ratio_identity, Valuation.map_neg]
    exact hNegANegB
  have hInvBNegA : w (halfSymbol D δ (-1 / b) (-a)) ≤ T := by
    have e := pairing_normalization_bound D w δ hap hTwoNe2 (-b) (-1 / b) (-a) hB hDataZ hA
    rw [show -b * (-1 / b) = 1 by field_simp] at e
    exact valuation_three_term_sub_bound w (le_trans e hOpen) (le_trans (exists_unit_tuple_of_gradient_det (-a)) hOpen) hNegBNegA
  have hNegAInvB : w (halfSymbol D δ (-a) (-1 / b)) ≤ T := by
    rw [pairing_ratio_identity, Valuation.map_neg]
    exact hInvBNegA
  have hInvBInvB : w (halfSymbol D δ (-1 / b) (-1 / b)) ≤ T := by
    rw [pairing_coordinate_estimate, map_zero]
    exact zero_le
  have hNegInvB : w (halfSymbol D δ (-(-1 / b)) (-1 / b)) ≤ T := by
    have e := pairing_normalization_bound D w δ hap hTwoNe2 (-1) (-1 / b) (-1 / b) hm hDataZ hDataZ
    rw [neg_one_mul] at e
    exact valuation_three_term_sum_bound w (le_trans e hBlockInvB) (le_trans (hNegOneLe _) hBlockInvB) hInvBInvB
  have s1 := pairing_permuted_difference_bound D w δ hNegAInvB hOpen hBlockInvB
  have s2 := pairing_permuted_difference_bound D w δ hNegInvB hLowBound hBlockInvB
  have hSumEstimate3 := pairing_permuted_difference_bound D w δ (le_trans (hNegOneLe _) hBlockInvB) (hz _ hBlockUnitZero) hBlockInvB
  have hFrame6 := pairing_permuted_difference_bound D w δ hInvBInvB hBlockInvB hBlockInvB
  have hFrame7 := pairing_permuted_difference_bound D w δ hNegBNegA hBlockBVal hOpen
  have hFrame8 := pairing_permuted_difference_bound D w δ hInvBNegA hBlockInvB hOpen
  have inv_seven_mem_valuation_subring := pairing_permuted_difference_bound D w δ (le_trans
      (exists_unit_tuple_of_gradient_det _) hOpen) (hz _ one_le_I_one) hOpen
  have hYNonneg4 := pairing_permuted_difference_bound D w δ hNegANegB hOpen hBlockBVal
  have hR : ∀ {x y : Γ}, x ≤ T → y ≤ T → w 2 * max x y ^ 2 ≤ w 2 * T ^ 2 := fun hx hy =>
    mul_le_mul_right (pow_le_pow_left' (max_le hx hy) 2) _
  have hO : w 2 * w (logDeriv2 D (-1 / b)) ^ 2 ≤ w 2 * T ^ 2 :=
    mul_le_mul_right (pow_le_pow_left' hBlockInvB 2) _
  have e1 := (hL' (-a) (-1 / b) (-(-1 / b)) hA hDataZ hNAux5).1
  rw [show -a * -(-1 / b) = -a / b by ring] at e1
  have e2 := (hL' (-1) (-1 / b) (-1 / b) hm hDataZ hDataZ).1
  rw [show (-1 : F) * (-1 / b) = -(-1 / b) by ring] at e2
  have hMaxCases := (hL' 1 (-1 / b) 1 h1 hDataZ h1).2
  have hRelBound := (hL' (-b) (-a) (-1 / b) hB hA hDataZ).1
  rw [show -b * (-1 / b) = 1 by field_simp] at hRelBound
  have hSix2 := (hL' 1 (-a) 1 h1 hA h1).1
  rw [mul_one] at hSix2
  have key : quadraticSymbol D δ q (-a / b) (-1 / b) - quadraticSymbol D δ q (-a) (-b) =
      (quadraticSymbol D δ q (-a / b) (-1 / b) - quadraticSymbol D δ q (-a) (-1 / b) -
        quadraticSymbol D δ q (-(-1 / b)) (-1 / b)) +
      (quadraticSymbol D δ q (-(-1 / b)) (-1 / b) - quadraticSymbol D δ q (-1) (-1 / b) -
        quadraticSymbol D δ q (-1 / b) (-1 / b)) +
      (quadraticSymbol D δ q (-1) (-1 / b) - logDeriv2 D (-1 / b) ^ 2) +
      (quadraticSymbol D δ q (-1 / b) (-1 / b) - logDeriv2 D (-1 / b) ^ 2) + 2 * logDeriv2 D (-1 / b) ^ 2 -
      (quadraticSymbol D δ q 1 (-a) - quadraticSymbol D δ q (-b) (-a) - quadraticSymbol D δ q (-1 / b) (-a)) -
      (quadraticSymbol D δ q 1 (-a) - quadraticSymbol D δ q 1 (-a) - quadraticSymbol D δ q 1 (-a)) -
      2 * quadraticSymbol D δ q (-a) (-b) := by
    rw [pairing_difference_estimate D δ q (-b) (-a), pairing_difference_estimate D δ q (-1 / b) (-a)]
    ring
  rw [key]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact le_trans e1 (hR s1 s2)
  · exact le_trans e2 (hR hSumEstimate3 hFrame6)
  · exact le_trans hMaxCases.1 hO
  · exact le_trans hMaxCases.2.1 hO
  · rw [map_mul, map_pow]
    exact hO
  · exact le_trans hRelBound (hR hFrame7 hFrame8)
  · exact le_trans hSix2 (hR inv_seven_mem_valuation_subring inv_seven_mem_valuation_subring)
  · rw [map_mul]
    exact mul_le_mul_right (le_trans (pairing_three_term_bound D w δ q hfr _ _ hA hB)
      (pow_le_pow_left' hYNonneg4 2)) _

theorem perm_fix_zero_cases : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = swap 1 2 ∨
    σ = swap 2 3 ∨ σ = swap 1 3 ∨ σ = swap 1 2 * swap 2 3 ∨ σ = swap 2 3 * swap 1 2 := by
  decide

theorem permuted_pairing_bound_over_alg_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
        (hL : QuadraticSymbolBounds)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    w (auxiliaryExpression D δ q u - auxiliaryExpression D δ q (u ∘ σ)) ≤ w 2 * max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) ^ 2 := by
  have n1 := hu.ne 1
  have hFirstBound4 := hu.ne 2
  have sampleDegrees := hu.ne 3
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero n1 sampleDegrees
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero hFirstBound4 sampleDegrees
  have hOneLe11 := pairing_bound_over_alg_closed D u hu w δ q h2 hap hfr hL _ _ ha hb
  have G2 := pairing_bound_over_alg_closed D u hu w δ q h2 hap hfr hL _ _ hb ha
  rw [pairing_ratio_identity, Valuation.map_neg, max_comm (w (logDeriv2 D (u 2 / u 3))),
    pairing_difference_estimate D δ q (-(u 2 / u 3))] at G2
  have h0 : auxiliaryExpression D δ q u = quadraticSymbol D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by
    show quadraticSymbol D δ q (-u 1 / u 3) (-u 2 / u 3) = _
    rw [neg_div, neg_div]
  have hc : auxiliaryExpression D δ q (u ∘ σ) = quadraticSymbol D δ q (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) := rfl
  have A1 : quadraticSymbol D δ q (-u 1 / u 2) (-u 3 / u 2) =
      quadraticSymbol D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-1 / (u 2 / u 3)) := by
    congr 1 <;> field_simp
  have A2 : quadraticSymbol D δ q (-u 2 / u 1) (-u 3 / u 1) =
      quadraticSymbol D δ q (-(u 2 / u 3) / (u 1 / u 3)) (-1 / (u 1 / u 3)) := by
    congr 1 <;> field_simp
  rw [hc, h0]
  rcases perm_fix_zero_cases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (1 : Equiv.Perm (Fin 4)) 1 = 1 from rfl, show (1 : Equiv.Perm (Fin 4)) 2 = 2 from rfl,
      show (1 : Equiv.Perm (Fin 4)) 3 = 3 from rfl, ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide, pairing_difference_estimate D δ q (-u 2 / u 3),
      ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide, A1, ← neg_sub, Valuation.map_neg]
    exact hOneLe11
  · rw [show (swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide, pairing_difference_estimate D δ q (-u 3 / u 1),
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
      pairing_difference_estimate D δ q (-u 3 / u 2), A1, ← neg_sub, Valuation.map_neg]
    exact hOneLe11

theorem exists_swap_matching_one : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∃ j : Fin 3,
    τ 1 = swap 1 j.succ 1 ∧ ((τ 2 = swap 1 j.succ 2 ∧ τ 3 = swap 1 j.succ 3) ∨
      (τ 2 = swap 1 j.succ 3 ∧ τ 3 = swap 1 j.succ 2)) := by
  decide

theorem fine_pairing_perm_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [show u j / u i = 1 / (u i / u j) by rw [one_div_div],
    pairing_product_identity D _ (div_ne_zero (hu i) (hu j)), Odd.neg_pow (show Odd 7 from ⟨3, rfl⟩),
    mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem fine_pairing_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0) : ∃ j, o153732 D w (u ∘ τ) = o153732 D w (permutePairing j u) := by
  obtain ⟨j, h1, h23⟩ := exists_swap_matching_one τ hτ
  refine ⟨j, ?_⟩
  have h0 : (swap 1 j.succ : Equiv.Perm (Fin 4)) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm
  show o153732 D w (u ∘ τ) = o153732 D w (u ∘ (swap 1 j.succ : Equiv.Perm (Fin 4)))
  unfold ArithmeticCore.DiophantineExamples.o153732
  rw [pp_comp_perm3, pp_comp_perm3, pp_comp_perm3, pp_comp_perm3, hτ, h0, h1]
  rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3]
  · rw [h2, h3, fine_pairing_perm_estimate D w u hu (swap 1 j.succ 3)]

theorem fine_pairing_seventh_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hz : ¬ HasSubmaximalPairing D w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ LocalConfiguration D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, hi⟩ := product_compatibility_fine_coordinates D w (u ∘ σ) hN
  apply hz
  have hτ : (σ * swap 1 i.succ) 0 = 0 := by
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
  obtain ⟨j, hj⟩ := fine_pairing_max_estimate D w u hu _ hτ
  refine ⟨j, ?_⟩
  rw [← hj, ← pair_max_comp_perm4 D w u σ]
  exact hi

theorem product_seventh_bound_of_comparison {x y z v t M N : Γ} (hp : x * y * t ^ 7 ≤ M * N ^ 2) (hz : z ≤ N)
    (hWitness : v ≤ N) : t ^ 7 * (x * y * (z * v)) ≤ M * N ^ 4 := by
  calc t ^ 7 * (x * y * (z * v)) = x * y * t ^ 7 * (z * v) := by ac_rfl
    _ ≤ M * N ^ 2 * (N * N) := mul_le_mul' hp (mul_le_mul' hz hWitness)
    _ = M * N ^ 4 := by rw [mul_assoc, ← sq, ← pow_add]

theorem pairing_seventh_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : n746359 w u ≠ 0) :
    max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3))) (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))))
      ^ 7 * w (∏ i, u i) ≤ max (f670928 D w u)
        (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) * n746359 w u ^ 4 := by
  have hNBound : 0 < n746359 w u := zero_lt_iff.2 hN
  generalize hM : max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) = M
  have hjk : normalizedRankWeight D w δ u ≤ M := by
    rw [← hM]
    refine le_trans ?_ (le_max_right _ _)
    simpa using Finset.le_sup (f := fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  have hpp : ∀ i j, pp D w u i j ≤ M := fun i j => by
    rw [← hM]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  have hP : w (∏ i, u i) = w (u 0) * w (u 1) * w (u 2) * w (u 3) := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul]
  have mul_eq_add_pred_mul : w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * n746359 w u ^ 4 := by
    unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight at hjk
    rw [div_le_iff₀ (pow_pos hNBound 4), map_mul, map_pow, mul_comm] at hjk
    exact hjk
  have hRatio11 : w (logDeriv2 D (u 1 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * n746359 w u ^ 4 := by
    have h := hpp 1 3
    unfold ArithmeticCore.DiophantineExamples.pp at h
    rw [div_le_iff₀ (pow_pos hNBound 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 1) * w (u 3) * (w (u 0) * w (u 2)) by ac_rfl]
    exact product_seventh_bound_of_comparison h (valuation_le_coord_max2 w u 0) (valuation_le_coord_max2 w u 2)
  have hKey23 : w (logDeriv2 D (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * n746359 w u ^ 4 := by
    have h := hpp 2 3
    unfold ArithmeticCore.DiophantineExamples.pp at h
    rw [div_le_iff₀ (pow_pos hNBound 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 2) * w (u 3) * (w (u 0) * w (u 1)) by ac_rfl]
    exact product_seventh_bound_of_comparison h (valuation_le_coord_max2 w u 0) (valuation_le_coord_max2 w u 1)
  rcases max_choice (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
    (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact mul_eq_add_pred_mul
  · rcases max_choice (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hRatio11
    · exact hKey23

theorem scaled_seventh_bound_of_sq_bound {P N d T M t : Γ} (hN : N ≠ 0) (hd : d ≤ t * T ^ 2)
    (hk : T ^ 7 * P ≤ M * N ^ 4) : (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ t ^ 49 * M ^ 14 := by
  have hNBound : 0 < N := zero_lt_iff.2 hN
  calc (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ (t ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' ?_ 7
    _ = t ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [div_le_iff₀ hNBound, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hNBound 7)]
  calc P ^ 2 * d ^ 7 ≤ P ^ 2 * (t * T ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) _
    _ = t ^ 7 * (T ^ 7 * P) ^ 2 := by
      have e : (T ^ 2) ^ 7 = (T ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      rw [mul_pow, e, mul_pow, mul_left_comm, mul_comm (P ^ 2)]
    _ ≤ t ^ 7 * (M * N ^ 4) ^ 2 := mul_le_mul_right (pow_le_pow_left' hk 2) _
    _ = t ^ 7 * M ^ 2 * N * N ^ 7 := by
      have e : (N ^ 4) ^ 2 = N * N ^ 7 := by rw [← pow_mul, ← pow_succ']
      rw [mul_pow, e, ← mul_assoc, ← mul_assoc]

theorem initial_bound_of_no_submaximal_pair : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q =>
    ¬ HasSubmaximalPairing D w u → w (u 0) = n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → IsAdmissibleAuxiliaryValue D w δ q u E → IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E' →
      nu2 w u (E - E') ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘
          Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hEPrime
  have hENonneg : E = auxiliaryExpression D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd (product_compatibility_fine_coordinates D w u hN) hz
    · exact h
    · exact absurd h0 (ne_of_lt hlt)
  have e0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have hEAux4 : E' = auxiliaryExpression D δ q (u ∘ σ) / u 0 := by
    rcases hEPrime with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd hN (fine_pairing_seventh_estimate D w u hu.ne hz σ hσ)
    · rw [h, e0]
    · rw [e0, coord_max_comp_perm6, h0] at hlt
      exact absurd hlt (lt_irrefl _)
  subst hENonneg hEAux4
  rw [← sub_div]
  have hN : n746359 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  have hd := permuted_pairing_bound_over_alg_closed D u hu w δ q h2 hap hfr hA.2.1 σ hσ
  have hk := pairing_seventh_product_bound D w δ u hN
  unfold ArithmeticCore.DiophantineExamples.nu2
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, h0]
  exact scaled_seventh_bound_of_sq_bound hN hd hk

theorem exists_swap_image_one : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ i : Fin 3,
    σ 1 = Equiv.swap (1 : Fin 4) i.succ 1 ∧
    ((σ 2 = Equiv.swap (1 : Fin 4) i.succ 2 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 3) ∨
      (σ 2 = Equiv.swap (1 : Fin 4) i.succ 3 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 2)) := by
  decide

theorem fix_one_of_two_three_ne_one : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 2 ≠ 1 → σ 3 ≠ 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem pairing_fix_zero_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D g⁻¹ = - logDeriv2 D g := by
  unfold ArithmeticCore.DiophantineExamples.logDeriv2
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pairing_swap_one_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    ArithmeticCore.DiophantineExamples.pp D w u i j = ArithmeticCore.DiophantineExamples.pp D w u j i := by
  unfold ArithmeticCore.DiophantineExamples.pp
  have h : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [h, pairing_fix_zero_estimate, mul_comm (u j) (u i)]
  congr 1
  rw [show (-logDeriv2 D (u i / u j)) ^ 7 = -(logDeriv2 D (u i / u j) ^ 7) by ring, mul_neg, Valuation.map_neg]

theorem pairing_swap_two_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.o153732 D w (u ∘ σ) =
      max (ArithmeticCore.DiophantineExamples.pp D w u (σ 0) (σ 1)) (ArithmeticCore.DiophantineExamples.pp D w u (σ 2) (σ 3)) := by
  unfold ArithmeticCore.DiophantineExamples.o153732
  rw [pp_comp_perm3, pp_comp_perm3]

theorem pairing_swap_three_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ HasSubmaximalPairing D w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ LocalConfiguration D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, h1, h23⟩ := exists_swap_image_one σ hσ
  apply hz
  refine ⟨i, ?_⟩
  have hl := hN.1
  rw [pair_max_comp_perm4, pairing_swap_two_estimate] at hl
  have e : ArithmeticCore.DiophantineExamples.o153732 D w (permutePairing i u) =
      ArithmeticCore.DiophantineExamples.o153732 D w (u ∘ σ) := by
    unfold permutePairing
    rw [pairing_swap_two_estimate, pairing_swap_two_estimate]
    have s0 : Equiv.swap (1 : Fin 4) i.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm
    rw [s0, hσ, h1]
    rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, pairing_swap_one_estimate D w u (Equiv.swap (1 : Fin 4) i.succ 3)]
  rw [e, pairing_swap_two_estimate]
  exact hl

theorem pairing_perm_cases_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ HasSubmaximalPairing D w u) (h0 : w (u 0) < n746359 w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) (hE : IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E) :
    w (u (σ 2)) = n746359 w u ∧ w (u (σ 3)) = n746359 w u ∧
      E = (u ∘ σ) 0 * auxiliaryExpression D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2 := by
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h2, h3, rfl⟩⟩
  · exact absurd hN (pairing_swap_three_estimate D w u hz σ hσ)
  · rw [coord_max_comp_perm6] at h
    simp only [Function.comp_apply, hσ] at h
    exact absurd h (ne_of_lt h0)
  · rw [coord_max_comp_perm6] at h2 h3
    exact ⟨h2, h3, rfl⟩

theorem pairing_perm_uniform_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ HasSubmaximalPairing D w u) (h0 : w (u 0) < n746359 w u) (E : F) (hE : IsAdmissibleAuxiliaryValue D w δ q u E) :
    w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u ∧
      E = u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2 :=
  pairing_perm_cases_bound D w δ q u hz h0 1 rfl E hE

theorem reduction_by_submaximal_pairing
    (ha : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q => ¬ HasSubmaximalPairing D w u → w (u 0) < n746359 w u →
      w (u 2) = n746359 w u → w (u 3) = n746359 w u →
      nu2 w u ((u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) -
        ((u ∘ Equiv.swap 2 3) 0 * auxiliaryExpression D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
          (u ∘ Equiv.swap 2 3) 2 ^ 2 + logDeriv2 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
            sumLogDerivRatios D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
        w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14)
    (hb : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q => ¬ HasSubmaximalPairing D w u → w (u 0) < n746359 w u →
      w (u 1) = n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
      ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
      nu2 w u ((u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) -
        ((u ∘ σ) 0 * auxiliaryExpression D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
          logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2)) ≤
        w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14) :
    LocalSymbolBounds → RadiusProperties → Val fun D u w δ q => ¬ HasSubmaximalPairing D w u → w (u 0) < n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → IsAdmissibleAuxiliaryValue D w δ q u E → IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E' →
      nu2 w u (E - E') ≤ w 2 ^ 49 *
        max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hEPrime
  obtain ⟨h2u, huBound6, rfl⟩ := pairing_perm_uniform_estimate D w δ q u hz h0 E hE
  obtain ⟨h2s, h3s, rfl⟩ := pairing_perm_cases_bound D w δ q u hz h0 σ hσ E' hEPrime
  by_cases h1 : w (u 1) = n746359 w u
  · exact hb hA hS K F D u hu w δ q h2 hap hfr hz h0 h1 h2u huBound6 σ hσ
  · have hFirstBound4 : σ 2 ≠ 1 := fun e => h1 (by rw [← e]; exact h2s)
    have sampleDegrees : σ 3 ≠ 1 := fun e => h1 (by rw [← e]; exact h3s)
    rcases fix_one_of_two_three_ne_one σ hσ hFirstBound4 sampleDegrees with rfl | rfl
    · have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
      rw [e1, sub_self, nu_zero2]
      exact zero_le
    · exact ha hA hS K F D u hu w δ q h2 hap hfr hz h0 h2u huBound6

def blockPairExpression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2

def blockTripleExpression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2)))
    (max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (halfSymbol D δ (u 0 / u 3) (u 2 / u 3))) (w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)))))

namespace estimate_of_no_submaximal_pairing

theorem block_pair_expression_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (E c k : F) (hc : c ≠ 0) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) (hE : w E ≤ w 2 * w c) : w (E * D k / (c * k * 2)) ≤ w (logDeriv2 D k) := by
  have heq : E * D k / (c * k * 2) * (c * 2) = E * logDeriv2 D k := by
    unfold logDeriv2; field_simp
  have hw := congrArg w heq
  simp only [map_mul] at hw
  have hpos : (0 : Γ) < w c * w 2 :=
    zero_lt_iff.2 (mul_ne_zero ((Valuation.ne_zero_iff w).2 hc) ((Valuation.ne_zero_iff w).2 h2))
  refine (mul_le_mul_iff_left₀ hpos).1 ?_
  rw [hw]
  calc w E * w (logDeriv2 D k) ≤ w 2 * w c * w (logDeriv2 D k) := mul_le_mul_left hE _
    _ = w (logDeriv2 D k) * (w c * w 2) := by rw [mul_comm (w 2) (w c)]; exact mul_comm _ _

theorem block_triple_expression_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (g g' k : F) (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ (g * g') k - halfSymbol D δ g k - halfSymbol D δ g' k) ≤ w (logDeriv2 D k) ∧
      w (halfSymbol D δ (-1) k) ≤ w (logDeriv2 D k) ∧ w (halfSymbol D δ 1 k) ≤ w (logDeriv2 D k) ∧
      halfSymbol D δ g k = -halfSymbol D δ k g := by
  by_cases h2 : (2 : F) = 0
  · have hz : ∀ a b, halfSymbol D δ a b = 0 := fun a b => by simp [halfSymbol, h2]
    simp [hz]
  have hp : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, sub_self, zero_sub, Valuation.map_neg, map_zero, max_self,
      mul_zero, le_zero_iff, Valuation.zero_iff] at h
    exact h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, hp] at h
    exact h
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    simp only [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, hp] at h
    have he : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [he]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h) h1
  have hD1 : D (-1) = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : halfSymbol D δ (g * g') k - halfSymbol D δ g k - halfSymbol D δ g' k =
        (δ (g * g') - g * δ g' - g' * δ g) * D k / (g * g' * k * 2) := by
      unfold halfSymbol symbol
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [he]
    refine block_pair_expression_identity D w _ _ k (mul_ne_zero hg hg') hk h2 ?_
    have h := hap.mul g g'
    rw [hp] at h
    rw [map_mul]
    exact h
  · have he : halfSymbol D δ (-1) k = δ (-1) * D k / (-1 * k * 2) := by
      unfold halfSymbol symbol
      rw [hD1, mul_zero, sub_zero]
      field_simp
    rw [he]
    refine block_pair_expression_identity D w _ _ k (by norm_num) hk h2 ?_
    simpa using hm1
  · have he : halfSymbol D δ 1 k = δ 1 * D k / (1 * k * 2) := by
      unfold halfSymbol symbol
      rw [Derivation.map_one_eq_zero]
      ring
    rw [he]
    refine block_pair_expression_identity D w _ _ k one_ne_zero hk h2 ?_
    simpa using h1
  · unfold halfSymbol symbol
    ring

theorem mul_le_sq_of_le {a b B : Γ} (ha : a ≤ B) (hb : b ≤ B) : a * b ≤ B ^ 2 := by
  rw [sq]; exact mul_le_mul' ha hb

theorem sq_le_sq_of_le {a B : Γ} (ha : a ≤ B) : a ^ 2 ≤ B ^ 2 := by
  rw [sq]; exact mul_le_sq_of_le ha ha

theorem block_pair_expression_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticCorrectionBounds w δ q) (x k : F)
    (B : Γ) (hx : x ≠ 0) (hk : k ≠ 0) (hj : w (halfSymbol D δ x k) ≤ B) (hxBound6 : w (logDeriv2 D x) ≤ B)
    (hValid : w (logDeriv2 D k) ≤ B) : w (quadraticSymbol D δ q x k) ≤ B ^ 2 := by
  have hq : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := by
    intro y hy
    calc w (q y / y ^ 2) = w (q y) * (w y ^ 2)⁻¹ := by rw [map_div₀, map_pow, div_eq_mul_inv]
      _ ≤ w y ^ 2 * (w y ^ 2)⁻¹ := mul_le_mul_left (hfr.bound y) _
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hy))
  unfold ArithmeticCore.DiophantineExamples.quadraticSymbol
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact sq_le_sq_of_le hj
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq x hx) (sq_le_sq_of_le hValid)
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq k hk) (sq_le_sq_of_le hxBound6)
  · rw [map_mul]; exact mul_le_sq_of_le hxBound6 hValid

theorem pair_bound_of_box_estimates : QuadraticSymbolBounds → Val fun {_ F} _ _ _ D _ w δ q => ∀ (g k : F) (B : Γ), g ≠ 0 →
    k ≠ 0 → w (logDeriv2 D g) ≤ B → w (logDeriv2 D k) ≤ B → w (halfSymbol D δ g k) ≤ B → w (halfSymbol D δ g⁻¹ k) ≤ B →
    w (halfSymbol D δ 1 k) ≤ B → w (halfSymbol D δ (-1) k) ≤ B →
    quadraticSymbol D δ q g k = quadraticSymbol D δ q k g ∧ w (quadraticSymbol D δ q g k) ≤ B ^ 2 ∧
      w (quadraticSymbol D δ q g⁻¹ k - quadraticSymbol D δ q g k) ≤ w 2 * B ^ 2 ∧
      w (quadraticSymbol D δ q (-g) k - quadraticSymbol D δ q g k - logDeriv2 D k ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr g k B hg hk hBlockInv hValid hNotMem3 hInvMem35 hj1 hPrevRange
  have hMulLe24 := hL K F D u hu w δ q h2 hap hfr
  have hom1 : logDeriv2 D (1 : F) = 0 := by simp [ArithmeticCore.DiophantineExamples.logDeriv2]
  have hBlockNegOne : logDeriv2 D (-1 : F) = 0 := by simp [ArithmeticCore.DiophantineExamples.logDeriv2]
  have hInvLe10 : w (logDeriv2 D g⁻¹) ≤ B := by rw [pairing_fix_zero_estimate, Valuation.map_neg]; exact hBlockInv
  have hZeroCase4 : w (0 : F) ≤ B := by rw [map_zero]; exact zero_le
  have hAtomCount2 : ∀ x, w (halfSymbol D δ x k) ≤ B → w (logDeriv2 D x) ≤ B → size D w δ x k ≤ B := by
    intro x h1 hFirst
    unfold ArithmeticCore.DiophantineExamples.size
    exact max_le h1 (max_le hFirst hValid)
  have hmax : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul_right (sq_le_sq_of_le (max_le ha hb)) _
  have hfg := block_pair_expression_bound D w δ q hfr g k B hg hk hNotMem3 hBlockInv hValid
  refine ⟨?_, hfg, ?_, ?_⟩
  · unfold ArithmeticCore.DiophantineExamples.quadraticSymbol ArithmeticCore.DiophantineExamples.halfSymbol
      ArithmeticCore.ValuationComplexes.symbol
    ring
  · have e1 := (hMulLe24 g k g⁻¹ hg hk (inv_ne_zero hg)).1
    rw [mul_inv_cancel₀ hg] at e1
    have e2 := (hMulLe24 1 k 1 one_ne_zero hk one_ne_zero).1
    rw [mul_one] at e2
    have hs1 : size D w δ 1 k ≤ B := hAtomCount2 1 hj1 (by rw [hom1]; exact hZeroCase4)
    have hf1 : w (quadraticSymbol D δ q 1 k) ≤ w 2 * B ^ 2 := by
      have he : quadraticSymbol D δ q 1 k - quadraticSymbol D δ q 1 k - quadraticSymbol D δ q 1 k = -quadraticSymbol D δ q 1 k := by ring
      rw [he, Valuation.map_neg] at e2
      exact e2.trans (hmax _ _ hs1 hs1)
    have e1_2 := e1.trans (hmax _ _ (hAtomCount2 g hNotMem3 hBlockInv) (hAtomCount2 g⁻¹ hInvMem35 hInvLe10))
    have hf2 : w (2 * quadraticSymbol D δ q g k) ≤ w 2 * B ^ 2 := by
      rw [map_mul]; exact mul_le_mul_right hfg _
    have he : quadraticSymbol D δ q g⁻¹ k - quadraticSymbol D δ q g k = quadraticSymbol D δ q 1 k - 2 * quadraticSymbol D δ q g k -
        (quadraticSymbol D δ q 1 k - quadraticSymbol D δ q g k - quadraticSymbol D δ q g⁻¹ k) := by ring
    rw [he]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w hf1 hf2) e1_2
  · have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have e3 := (hMulLe24 (-1) k g hm1 hk hg).1
    rw [neg_one_mul] at e3
    have hEstimate12 := (hMulLe24 (-1) k g hm1 hk hg).2.1
    have he : quadraticSymbol D δ q (-g) k - quadraticSymbol D δ q g k - logDeriv2 D k ^ 2 =
        (quadraticSymbol D δ q (-g) k - quadraticSymbol D δ q (-1) k - quadraticSymbol D δ q g k) +
          (quadraticSymbol D δ q (-1) k - logDeriv2 D k ^ 2) := by ring
    rw [he]
    refine Valuation.map_add_le w
      (e3.trans (hmax _ _ (hAtomCount2 (-1) hPrevRange (by rw [hBlockNegOne]; exact hZeroCase4)) (hAtomCount2 g hNotMem3 hBlockInv))) ?_
    exact hEstimate12.trans (mul_le_mul_right (sq_le_sq_of_le hValid) _)

theorem block_pair_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem block_pair_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  have h := block_pair_expansion D g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h
  have h1 : logDeriv2 D (1 : F) = 0 := by simp [logDeriv2]
  rw [h1] at h
  linear_combination -h

theorem block_pair_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem block_triple_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  rw [div_eq_mul_inv, block_pair_expansion D g h⁻¹ hg (inv_ne_zero hh),
    block_pair_difference_identity D h hh]
  ring

theorem block_triple_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (B : Γ) (s : Set Fˣ)
    (hs : ∀ a ∈ s, w (logDeriv2 D (a : F)) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (logDeriv2 D (a : F)) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · simp [logDeriv2]
    · exact hs x hx
  | one => simp [logDeriv2]
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul, block_pair_expansion D _ _ x.ne_zero y.ne_zero]
    exact Valuation.map_add_le w ihx ihy
  | inv x _ ih =>
    rw [Units.val_inv_eq_inv_val, block_pair_difference_identity D _ x.ne_zero, Valuation.map_neg]
    exact ih

theorem block_triple_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (B : Γ) (k : F)
    (hk : k ≠ 0) (hCancels3 : w (logDeriv2 D k) ≤ B) (s : Set Fˣ) (hs : ∀ a ∈ s, w (halfSymbol D δ (a : F) k) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (halfSymbol D δ (a : F) k) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · have h := (block_triple_expression_identity D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.1
      simpa using h.trans hCancels3
    · exact hs x hx
  | one =>
    have h := (block_triple_expression_identity D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    simpa using h.trans hCancels3
  | mul x y _ _ ihx ihy =>
    have h := (block_triple_expression_identity D w δ hap _ _ k x.ne_zero y.ne_zero hk).1
    have e : halfSymbol D δ ((x : F) * y) k =
        (halfSymbol D δ ((x : F) * y) k - halfSymbol D δ x k - halfSymbol D δ y k) + halfSymbol D δ x k + halfSymbol D δ y k := by ring
    rw [Units.val_mul, e]
    exact Valuation.map_add_le w (Valuation.map_add_le w (h.trans hCancels3) ihx) ihy
  | inv x _ ih =>
    have hx : (x : F) ≠ 0 := x.ne_zero
    have h := (block_triple_expression_identity D w δ hap _ _ k hx (inv_ne_zero hx) hk).1
    have h1 := (block_triple_expression_identity D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    have e : halfSymbol D δ (x : F)⁻¹ k =
        halfSymbol D δ 1 k - (halfSymbol D δ ((x : F) * (x : F)⁻¹) k - halfSymbol D δ x k - halfSymbol D δ (x : F)⁻¹ k) -
          halfSymbol D δ x k := by
      rw [mul_inv_cancel₀ hx]
      ring
    rw [Units.val_inv_eq_inv_val, e]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (h1.trans hCancels3) (h.trans hCancels3)) ih

theorem block_triple_product_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (B : Γ)
    (s : Set Fˣ) (hO : ∀ a ∈ s, w (logDeriv2 D (a : F)) ≤ B)
    (hIndexJ : ∀ a ∈ s, ∀ b ∈ s, w (halfSymbol D δ (a : F) b) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), ∀ b ∈ Subgroup.closure (insert (-1) s),
      w (halfSymbol D δ (a : F) b) ≤ B := by
  intro a ha b hb
  have h1 : ∀ c ∈ s, w (halfSymbol D δ (b : F) c) ≤ B := fun c hc =>
    block_triple_sum_identity D w δ hap B c c.ne_zero (hO c hc) s (fun x hx => hIndexJ x hx c hc) b hb
  have h2 : ∀ c ∈ s, w (halfSymbol D δ (c : F) b) ≤ B := by
    intro c hc
    rw [(block_triple_expression_identity D w δ hap _ _ _ c.ne_zero c.ne_zero b.ne_zero).2.2.2, Valuation.map_neg]
    exact h1 c hc
  exact block_triple_sum_identity D w δ hap B b b.ne_zero (block_triple_difference_identity D w B s hO b hb) s h2
    a ha

theorem block_triple_reduction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : IsApproximateDerivation2 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) : quadraticSymbol D δ q g k = quadraticSymbol D δ q k g := by
  unfold quadraticSymbol
  rw [(block_triple_expression_identity D w δ hap g g k hg hg hk).2.2.2]
  ring

theorem block_triple_char_zero_identity {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (g : F)
    (hg : g ≠ 0) : halfSymbol D δ g g = 0 := by
  have h := (block_triple_expression_identity D w δ hap g g g hg hg hg).2.2.2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at this
  have h3 : (2 : F) * halfSymbol D δ g g = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left h2

theorem triple_bound_of_box_estimates : QuadraticSymbolBounds → Val fun {_ F} _ _ _ D _ w δ q => ∀ (x y z : F) (B : Γ), x ≠ 0 →
    y ≠ 0 → z ≠ 0 → w (logDeriv2 D x) ≤ B → w (logDeriv2 D y) ≤ B → w (logDeriv2 D z) ≤ B → w (halfSymbol D δ x y) ≤ B →
    w (halfSymbol D δ x z) ≤ B → w (halfSymbol D δ z y) ≤ B →
    w (quadraticSymbol D δ q (-x / z) (-y / z) - quadraticSymbol D δ q (-x) (-y) - quadraticSymbol D δ q (-x) (-z) -
      quadraticSymbol D δ q (-z) (-y) - logDeriv2 D (x / z) ^ 2 - logDeriv2 D (y / z) ^ 2 - logDeriv2 D z ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y z B hx hy hz hxBound6 hyBound hOrderAux7 hxy hxz hzy
  have hLocal34 := hL K F D u hu w δ q h2 hap hfr
  have hB := pair_bound_of_box_estimates hL K F D u hu w δ q h2 hap hfr
  have hsMem : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (logDeriv2 D (a : F)) ≤ B := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have alt : ∀ g k : F, g ≠ 0 → k ≠ 0 → halfSymbol D δ g k = -halfSymbol D δ k g := fun g k hg hk =>
    (block_triple_expression_identity D w δ hap g g k hg hg hk).2.2.2
  have dg : ∀ g : F, g ≠ 0 → w (halfSymbol D δ g g) ≤ B := fun g hg => by
    rw [block_triple_char_zero_identity D w δ hap g hg, Valuation.map_zero]
    exact zero_le
  have hsBound : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      ∀ b ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (halfSymbol D δ (a : F) b) ≤ B := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Units.val_mk0]
    · exact dg x hx
    · exact hxy
    · exact hxz
    · rw [alt y x hy hx, Valuation.map_neg]; exact hxy
    · exact dg y hy
    · rw [alt y z hy hz, Valuation.map_neg]; exact hzy
    · rw [alt z x hz hx, Valuation.map_neg]; exact hxz
    · exact hzy
    · exact dg z hz
  have hIndexJ := block_triple_product_identity D w δ hap B _ hsMem hsBound
  have hO := block_triple_difference_identity D w B _ hsMem
  have m1 : (-1 : Fˣ) ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hMax2 : Units.mk0 x hx ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have my : Units.mk0 y hy ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have hMemSet : Units.mk0 z hz ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have measurableSpace2 := Subgroup.mul_mem _ m1 hMax2
  have hDigitSumMem := Subgroup.mul_mem _ m1 my
  have hInvSub := Subgroup.inv_mem _ hMemSet
  have hMulSub := Subgroup.mul_mem _ hDigitSumMem hInvSub
  have normExponent := Subgroup.one_mem (Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)))
  have hBase5 : ((-1 * Units.mk0 x hx : Fˣ) : F) = -x := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have hFixedCone : ((-1 * Units.mk0 y hy : Fˣ) : F) = -y := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have hUnitInv : (((Units.mk0 z hz)⁻¹ : Fˣ) : F) = z⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  have hUnitQuot : ((-1 * Units.mk0 y hy * (Units.mk0 z hz)⁻¹ : Fˣ) : F) = -y / z := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    ring
  have matrixCentralizer : ((Units.mk0 z hz : Fˣ) : F) = z := Units.val_mk0 hz
  have c1 : ((1 : Fˣ) : F) = 1 := Units.val_one
  have complexInvariant_minPrime : ((-1 : Fˣ) : F) = -1 := by simp
  have analyticDeriv : ∀ (a b : Fˣ) (g k : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      b ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → (b : F) = k → w (halfSymbol D δ g k) ≤ B := by
    rintro a b g k ha hb rfl rfl
    exact hIndexJ a ha b hb
  have Ocomap : ∀ (a : Fˣ) (g : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → w (logDeriv2 D g) ≤ B := by
    rintro a g ha rfl
    exact hO a ha
  have hX : -x ≠ 0 := neg_ne_zero.2 hx
  have hY : -y ≠ 0 := neg_ne_zero.2 hy
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hNegQuotNe : -y / z ≠ 0 := div_ne_zero hY hz
  have hSubsetX := Ocomap _ _ measurableSpace2 hBase5
  have hYOrder := Ocomap _ _ hDigitSumMem hFixedCone
  have hComapInv2 := Ocomap _ _ hInvSub hUnitInv
  have hComapQuot := Ocomap _ _ hMulSub hUnitQuot
  have sz : ∀ g k : F, w (halfSymbol D δ g k) ≤ B → w (logDeriv2 D g) ≤ B → w (logDeriv2 D k) ≤ B →
      size D w δ g k ≤ B := fun g k h1 h2 h3 => max_le h1 (max_le h2 h3)
  have syzygy_matrix_inr_row_sum : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have e1 := ((hLocal34 (-x) (-y / z) z⁻¹ hX hNegQuotNe hzi).1).trans (syzygy_matrix_inr_row_sum _ _
    (sz _ _ (analyticDeriv _ _ _ _ measurableSpace2 hMulSub hBase5 hUnitQuot) hSubsetX hComapQuot)
        (sz _ _ (analyticDeriv _ _ _ _ hInvSub hMulSub hUnitInv hUnitQuot) hComapInv2 hComapQuot))
  have e2 := ((hLocal34 (-y) (-x) z⁻¹ hY hX hzi).1).trans (syzygy_matrix_inr_row_sum _ _
    (sz _ _ (analyticDeriv _ _ _ _ hDigitSumMem measurableSpace2 hFixedCone hBase5) hYOrder hSubsetX)
        (sz _ _ (analyticDeriv _ _ _ _ hInvSub measurableSpace2 hUnitInv hBase5) hComapInv2 hSubsetX))
  have e3 := ((hLocal34 (-y) z⁻¹ z⁻¹ hY hzi hzi).1).trans (syzygy_matrix_inr_row_sum _ _
    (sz _ _ (analyticDeriv _ _ _ _ hDigitSumMem hInvSub hFixedCone hUnitInv) hYOrder hComapInv2)
        (sz _ _ (analyticDeriv _ _ _ _ hInvSub hInvSub hUnitInv hUnitInv) hComapInv2 hComapInv2))
  have hEstimate12 := ((hLocal34 z⁻¹ z⁻¹ z⁻¹ hzi hzi hzi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' hComapInv2 2))
  have bounded_X7 := hB z (-x) B hz hX hOrderAux7 hSubsetX (analyticDeriv _ _ _ _ hMemSet measurableSpace2
      matrixCentralizer hBase5) (analyticDeriv _ _ _ _ hInvSub measurableSpace2 hUnitInv hBase5)
    (analyticDeriv _ _ _ _ normExponent measurableSpace2 c1 hBase5) (analyticDeriv _ _ _ _ m1 measurableSpace2
        complexInvariant_minPrime hBase5)
  have sideLength3 := hB z (-y) B hz hY hOrderAux7 hYOrder (analyticDeriv _ _ _ _ hMemSet hDigitSumMem
      matrixCentralizer hFixedCone) (analyticDeriv _ _ _ _ hInvSub hDigitSumMem hUnitInv hFixedCone)
    (analyticDeriv _ _ _ _ normExponent hDigitSumMem c1 hFixedCone) (analyticDeriv _ _ _ _ m1 hDigitSumMem
        complexInvariant_minPrime hFixedCone)
  have hRelBound := bounded_X7.2.2.1
  have hSix2 := bounded_X7.2.2.2
  have hSeven := sideLength3.2.2.1
  have hProduct4 := sideLength3.2.2.2
  rw [← div_eq_mul_inv, block_triple_reduction D w δ q hap (-x) (-y / z) hX hNegQuotNe,
    block_triple_reduction D w δ q hap z⁻¹ (-y / z) hzi hNegQuotNe] at e1
  rw [← div_eq_mul_inv, block_triple_reduction D w δ q hap (-y) (-x) hY hX] at e2
  rw [← div_eq_mul_inv, block_triple_reduction D w δ q hap (-y) z⁻¹ hY hzi] at e3
  rw [block_pair_difference_identity D z hz] at hEstimate12
  rw [block_triple_reduction D w δ q hap (-z) (-x) (neg_ne_zero.2 hz) hX,
    block_pair_sum_identity D x] at hSix2
  rw [block_pair_sum_identity D y] at hProduct4
  have pr : ∀ g k : F, w g ≤ B → w k ≤ B → w (g * k) ≤ B ^ 2 := fun g k hg hk => by
    rw [Valuation.map_mul, sq]
    exact mul_le_mul' hg hk
  have inverseStageScale : w (2 * (-(logDeriv2 D x * logDeriv2 D x) - logDeriv2 D y * logDeriv2 D y +
      logDeriv2 D x * logDeriv2 D z + logDeriv2 D y * logDeriv2 D z -
      logDeriv2 D z * logDeriv2 D z)) ≤ w 2 * B ^ 2 := by
    rw [Valuation.map_mul]
    refine mul_le_mul' le_rfl ?_
    refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ (pr _ _ hyBound hyBound)) (pr _ _ hxBound6 hOrderAux7)) (pr _ _ hyBound hOrderAux7))
      (pr _ _ hOrderAux7 hOrderAux7)
    rw [Valuation.map_neg]
    exact pr _ _ hxBound6 hxBound6
  have s1 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w e1 e2) hRelBound) hSix2
  have s2 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w s1 e3) hSeven) hProduct4
  have hsum := Valuation.map_add_le w (Valuation.map_add_le w s2 hEstimate12) inverseStageScale
  refine le_trans (le_of_eq (congrArg w ?_)) hsum
  rw [block_triple_expansion D x z hx hz, block_triple_expansion D y z hy hz]
  ring

theorem block_vector_pair_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g k : F) :
    quadraticSymbol D δ q g k = quadraticSymbol D δ q k g := by
  unfold ArithmeticCore.DiophantineExamples.quadraticSymbol ArithmeticCore.DiophantineExamples.halfSymbol
      ArithmeticCore.ValuationComplexes.symbol
  ring

theorem block_vector_triple_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (a * b) = logDeriv2 D a + logDeriv2 D b := by
  unfold ArithmeticCore.DiophantineExamples.logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem block_vector_pair_reduction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold ArithmeticCore.DiophantineExamples.logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem block_vector_triple_reduction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (hValid : w (logDeriv2 D k) ≤ B) (hj : w (halfSymbol D δ g k) ≤ B) :
    w (halfSymbol D δ (-g) k) ≤ B ∧ w (halfSymbol D δ g⁻¹ k) ≤ B ∧ w (halfSymbol D δ k g) ≤ B := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := block_triple_expression_identity D w δ hap (-1) g k (by norm_num) hg hk
    have e : halfSymbol D δ (-g) k = (halfSymbol D δ (-1 * g) k - halfSymbol D δ (-1) k - halfSymbol D δ g k) +
        halfSymbol D δ (-1) k + halfSymbol D δ g k := by
      rw [neg_one_mul]; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h1.trans hValid) (h2.trans hValid)) hj
  · obtain ⟨h1, -, h3, -⟩ := block_triple_expression_identity D w δ hap g⁻¹ g k (inv_ne_zero hg) hg hk
    have e : halfSymbol D δ g⁻¹ k = -(halfSymbol D δ (g⁻¹ * g) k - halfSymbol D δ g⁻¹ k - halfSymbol D δ g k) +
        halfSymbol D δ 1 k - halfSymbol D δ g k := by
      rw [inv_mul_cancel₀ hg]; ring
    rw [e]
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ (h3.trans hValid)) hj
    rw [Valuation.map_neg]
    exact h1.trans hValid
  · have e : halfSymbol D δ k g = -halfSymbol D δ g k := by
      unfold ArithmeticCore.DiophantineExamples.halfSymbol ArithmeticCore.ValuationComplexes.symbol
      ring
    rw [e, Valuation.map_neg]
    exact hj

theorem block_vector_uniform_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (hBlockInv : w (logDeriv2 D g) ≤ B) (hValid : w (logDeriv2 D k) ≤ B)
    (hj : w (halfSymbol D δ g k) ≤ B) :
    w (logDeriv2 D (-g)) ≤ B ∧ w (logDeriv2 D (-k)) ≤ B ∧ w (halfSymbol D δ (-g) (-k)) ≤ B ∧
      w (halfSymbol D δ (-g)⁻¹ (-k)) ≤ B ∧ w (halfSymbol D δ 1 (-k)) ≤ B ∧ w (halfSymbol D δ (-1) (-k)) ≤ B := by
  have hFailure : -g ≠ 0 := neg_ne_zero.2 hg
  have hExistsDirection : -k ≠ 0 := neg_ne_zero.2 hk
  have mem_family : w (logDeriv2 D (-g)) ≤ B := by rw [block_vector_pair_reduction]; exact hBlockInv
  have ok : w (logDeriv2 D (-k)) ≤ B := by rw [block_vector_pair_reduction]; exact hValid
  have a1 := (block_vector_triple_reduction D w δ hap g k B hg hk hValid hj).1
  have a2 := (block_vector_triple_reduction D w δ hap (-g) k B hFailure hk hValid a1).2.2
  have a3 := (block_vector_triple_reduction D w δ hap k (-g) B hk hFailure mem_family a2).1
  have hMulLeftLe := (block_vector_triple_reduction D w δ hap (-k) (-g) B hExistsDirection hFailure mem_family a3).2.2
  have hMulRightLe := (block_vector_triple_reduction D w δ hap (-g) (-k) B hFailure hExistsDirection ok hMulLeftLe).2.1
  obtain ⟨-, h2, h3, -⟩ := block_triple_expression_identity D w δ hap 1 1 (-k) one_ne_zero one_ne_zero hExistsDirection
  exact ⟨mem_family, ok, hMulLeftLe, hMulRightLe, h3.trans ok, h2.trans ok⟩

theorem block_vector_bound_of_box_estimates : QuadraticSymbolBounds → Val fun D u w δ q => ∀ B : Γ, (∀ i j,
    w (logDeriv2 D (u i / u j)) ≤ B) →
    w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (halfSymbol D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w (auxiliaryExpression D δ q u + auxiliaryExpression D δ q (u ∘ Equiv.swap 0 1) + auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) +
      auxiliaryExpression D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - sumLogDerivRatios D u ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr B hom hj1 hj2 hTripleBound3
  have hNonzero := hu.ne
  have hNe13 : u 1 / u 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hQuot03Ne : u 0 / u 3 ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 3)
  have hNe23 : u 2 / u 3 ≠ 0 := div_ne_zero (hNonzero 2) (hNonzero 3)
  have hC := triple_bound_of_box_estimates hL K F D u hu w δ q h2 hap hfr (u 1 / u 3) (u 0 / u 3) (u 2 / u 3) B
    hNe13 hQuot03Ne hNe23 (hom 1 3) (hom 0 3) (hom 2 3) hTripleBound3 hj1
    (block_vector_triple_reduction D w δ hap _ _ B hQuot03Ne hNe23 (hom 2 3) hj2).2.2
  have e1 : -(u 1 / u 3) / (u 2 / u 3) = -u 1 / u 2 := by field_simp [hNonzero 3]
  have e2 : -(u 0 / u 3) / (u 2 / u 3) = -u 0 / u 2 := by field_simp [hNonzero 3]
  have e3 : u 1 / u 3 / (u 2 / u 3) = u 1 / u 2 := by field_simp [hNonzero 3]
  have hEstimate12 : u 0 / u 3 / (u 2 / u 3) = u 0 / u 2 := by field_simp [hNonzero 3]
  rw [e1, e2, e3, hEstimate12] at hC
  simp only [← neg_div] at hC
  rw [block_vector_pair_identity D δ q (-u 2 / u 3) (-u 0 / u 3)] at hC
  have h0 : auxiliaryExpression D δ q u = quadraticSymbol D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  have h1 : auxiliaryExpression D δ q (u ∘ Equiv.swap 0 1) = quadraticSymbol D δ q (-u 0 / u 3) (-u 2 / u 3) := rfl
  have h2' : auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) = quadraticSymbol D δ q (-u 1 / u 3) (-u 0 / u 3) := rfl
  have hTLe : auxiliaryExpression D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      quadraticSymbol D δ q (-u 1 / u 2) (-u 0 / u 2) := rfl
  have hg : logDeriv2 D (u 0 / u 1) = logDeriv2 D (u 0 / u 2) - logDeriv2 D (u 1 / u 2) := by
    have e : u 0 / u 2 = u 0 / u 1 * (u 1 / u 2) := by field_simp [hNonzero 1, hNonzero 2]
    rw [e, block_vector_triple_identity D _ _ (div_ne_zero (hNonzero 0) (hNonzero 1))
      (div_ne_zero (hNonzero 1) (hNonzero 2))]
    ring
  have key : auxiliaryExpression D δ q u + auxiliaryExpression D δ q (u ∘ Equiv.swap 0 1) + auxiliaryExpression D δ q (u ∘
      Equiv.swap 0 2) +
      auxiliaryExpression D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - sumLogDerivRatios D u ^ 2 =
      (quadraticSymbol D δ q (-u 1 / u 2) (-u 0 / u 2) - quadraticSymbol D δ q (-u 1 / u 3) (-u 0 / u 3) -
        quadraticSymbol D δ q (-u 1 / u 3) (-u 2 / u 3) - quadraticSymbol D δ q (-u 0 / u 3) (-u 2 / u 3) -
        logDeriv2 D (u 1 / u 2) ^ 2 - logDeriv2 D (u 0 / u 2) ^ 2 - logDeriv2 D (u 2 / u 3) ^ 2) +
      2 * (quadraticSymbol D δ q (-u 1 / u 3) (-u 2 / u 3) + quadraticSymbol D δ q (-u 0 / u 3) (-u 2 / u 3) +
        quadraticSymbol D δ q (-u 1 / u 3) (-u 0 / u 3) + logDeriv2 D (u 1 / u 2) * logDeriv2 D (u 0 / u 2) -
        logDeriv2 D (u 0 / u 2) * logDeriv2 D (u 2 / u 3) + logDeriv2 D (u 1 / u 2) * logDeriv2 D (u 2 / u 3)) := by
    rw [h0, h1, h2', hTLe]
    unfold ArithmeticCore.DiophantineExamples.sumLogDerivRatios
    rw [hg]
    ring
  rw [key]
  have hF : ∀ g k : F, g ≠ 0 → k ≠ 0 → w (logDeriv2 D g) ≤ B → w (logDeriv2 D k) ≤ B →
      w (halfSymbol D δ g k) ≤ B → w (quadraticSymbol D δ q (-g) (-k)) ≤ B ^ 2 := by
    intro g k hg hk hBlockInv hValid hj
    obtain ⟨a, b, c, d, e, f⟩ := block_vector_uniform_estimate D w δ hap g k B hg hk hBlockInv hValid hj
    exact (pair_bound_of_box_estimates hL K F D u hu w δ q h2 hap hfr (-g) (-k) B (neg_ne_zero.2 hg)
      (neg_ne_zero.2 hk) a b c d e f).2.1
  have pairedRowProduct := hF _ _ hNe13 hNe23 (hom 1 3) (hom 2 3) hj1
  have BinaryField := hF _ _ hQuot03Ne hNe23 (hom 0 3) (hom 2 3) hj2
  have IntegralScalingHeightBound := hF _ _ hNe13 hQuot03Ne (hom 1 3) (hom 0 3) hTripleBound3
  simp only [← neg_div] at pairedRowProduct BinaryField IntegralScalingHeightBound
  have hTwoLe : ∀ i j k l : Fin 4, w (logDeriv2 D (u i / u j) * logDeriv2 D (u k / u l)) ≤ B ^ 2 := by
    intro i j k l
    rw [map_mul, sq]
    exact mul_le_mul' (hom i j) (hom k l)
  have hX : w (quadraticSymbol D δ q (-u 1 / u 3) (-u 2 / u 3) + quadraticSymbol D δ q (-u 0 / u 3) (-u 2 / u 3) +
      quadraticSymbol D δ q (-u 1 / u 3) (-u 0 / u 3) + logDeriv2 D (u 1 / u 2) * logDeriv2 D (u 0 / u 2) -
      logDeriv2 D (u 0 / u 2) * logDeriv2 D (u 2 / u 3) + logDeriv2 D (u 1 / u 2) * logDeriv2 D (u 2 / u 3)) ≤ B ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ (Valuation.map_add_le _ pairedRowProduct BinaryField) IntegralScalingHeightBound)
          (hTwoLe 1 2 0 2)) (hTwoLe 0 2 2 3)) (hTwoLe 1 2 2 3)
  refine Valuation.map_add_le _ hC ?_
  rw [map_mul]
  exact mul_le_mul' le_rfl hX

theorem normalized_block_pair_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : halfSymbol D δ g h = -halfSymbol D δ h g := by
  unfold ArithmeticCore.DiophantineExamples.halfSymbol ArithmeticCore.ValuationComplexes.symbol
  ring

theorem normalized_block_triple_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold ArithmeticCore.DiophantineExamples.quadraticSymbol
  rw [normalized_block_pair_identity D δ g h]
  ring

theorem normalized_block_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) (B : Γ)
    (hg : w (logDeriv2 D g) ≤ B) (hh' : w (logDeriv2 D h) ≤ B) (hj : w (halfSymbol D δ h g) ≤ B) :
    size D w δ g h ≤ B := by
  unfold ArithmeticCore.DiophantineExamples.size
  rw [normalized_block_pair_identity D δ g h, Valuation.map_neg]
  exact max_le hj (max_le hg hh')

theorem coordinate_ratio_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu3 : u 3 ≠ 0) (h3 : w (u 3) = n746359 w u) (X : F) (B : Γ)
    (hX : w X ≤ w 2 * (n746359 w u * B) ^ 2) : w (X / u 3 ^ 2) ≤ w 2 * B ^ 2 := by
  have hNonzero : n746359 w u ^ 2 ≠ 0 := pow_ne_zero _ (h3 ▸ (Valuation.ne_zero_iff w).2 hu3)
  rw [map_div₀, map_pow, h3, div_eq_mul_inv]
  calc w X * (n746359 w u ^ 2)⁻¹ ≤ (w 2 * B ^ 2 * n746359 w u ^ 2) * (n746359 w u ^ 2)⁻¹ :=
        mul_le_mul' (by rw [mul_pow, mul_comm (n746359 w u ^ 2), ← mul_assoc] at hX; exact hX) le_rfl
    _ = w 2 * B ^ 2 := by rw [mul_assoc _ (n746359 w u ^ 2), mul_inv_cancel₀ hNonzero, mul_one]

theorem ratio_le_one_of_three_eq_sup {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h3 : w (u 3) = n746359 w u) (a b : Fin 4) (s t : Γ) (x : F) (B : Γ) (hs : s ≤ B)
    (ht : t ≤ B) (ho : w x ≤ B) :
    w 2 * max (max (w (u a) * s) (w (u b) * t)) (w (u 3 * x)) ^ 2 ≤ w 2 * (n746359 w u * B) ^ 2 := by
  refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2)
  refine max_le (max_le ?_ ?_) ?_
  · exact mul_le_mul' (valuation_le_coord_max2 w u a) hs
  · exact mul_le_mul' (valuation_le_coord_max2 w u b) ht
  · rw [map_mul, h3]; exact mul_le_mul' le_rfl ho

theorem hom_bound_of_three_eq_sup : WeightedSymbolSumBounds → Val fun D u w δ q => w (u 3) = n746359 w u → ∀ B : Γ,
    (∀ i j, w (logDeriv2 D (u i / u j)) ≤ B) →
    w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (halfSymbol D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w ((u 2 / u 3) ^ 2 * auxiliaryExpression D δ q u + (u 0 / u 3) ^ 2 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) -
      u 0 / u 3 * (u 2 / u 3) * logDeriv2 D (u 1 / u 3) * (logDeriv2 D (u 0 / u 2) + logDeriv2 D (u 1 / u 3))) ≤
        w 2 * B ^ 2 ∧
    w ((u 2 / u 3) ^ 2 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 1) +
      (u 1 / u 3) ^ 2 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) -
      u 1 / u 3 * (u 2 / u 3) * logDeriv2 D (u 0 / u 3) * (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3))) ≤
        w 2 * B ^ 2 := by
  intro hK K F _ _ _ _ _ D u hu w δ q h2 hap hfr h3 B hom hBoundX2 hBoundY3 hBoundZ2
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have a0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have a1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have a2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have a3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have valuation_second_log_deriv_diff_eq_one : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have b2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have first_index_card_le_two_pow_T : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  obtain ⟨c, c0, c1, c2, finiteness_branch_of_auxiliary_results⟩ : ∃ c : Equiv.Perm (Fin 4), c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 ∧ c 3 = 3 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide⟩
  have d1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have d2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
  have d3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  have hjs : ∀ g h : F, w (halfSymbol D δ h g) = w (halfSymbol D δ g h) := fun g h => by
    rw [normalized_block_pair_identity D δ h g, Valuation.map_neg]
  constructor
  · have k := (hK K F D (u ∘ Equiv.swap 1 2) (matched_basic_comp_perm7 D u hu _) w δ q h2 hap hfr
      (by rw [coord_max_comp_perm6]; simpa [a3] using h3)).2
    simp only [Function.comp_apply, ArithmeticCore.DiophantineExamples.auxiliaryExpression,
        ArithmeticCore.DiophantineExamples.sumLogDerivRatios, a0, a1, a2, a3, valuation_second_log_deriv_diff_eq_one, b2,
      first_index_card_le_two_pow_T] at k
    have e : (u 2 / u 3) ^ 2 * auxiliaryExpression D δ q u + (u 0 / u 3) ^ 2 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) -
        u 0 / u 3 * (u 2 / u 3) * logDeriv2 D (u 1 / u 3) * (logDeriv2 D (u 0 / u 2) + logDeriv2 D (u 1 / u 3)) =
        (u 2 ^ 2 * quadraticSymbol D δ q (-u 2 / u 3) (-u 1 / u 3) + u 0 ^ 2 * quadraticSymbol D δ q (-u 0 / u 3)
          (-u 1 / u 3) - u 0 * u 2 * logDeriv2 D (u 1 / u 3) * (logDeriv2 D (u 0 / u 2) + logDeriv2 D (u 1 / u 3))) /
          u 3 ^ 2 := by
      simp only [ArithmeticCore.DiophantineExamples.auxiliaryExpression, Function.comp_apply, d1, d2, d3]
      rw [normalized_block_triple_identity D δ q (-u 2 / u 3), normalized_block_triple_identity D δ q (-u 0 / u 3)]
      ring
    rw [e]
    refine coordinate_ratio_valuation_bound w u hu3 h3 _ B (le_trans k ?_)
    refine ratio_le_one_of_three_eq_sup w u h3 2 0 _ _ _ B ?_ ?_ (hom 1 3)
    · exact normalized_block_bound D w δ _ _ B (hom 2 3) (hom 1 3) hBoundX2
    · exact normalized_block_bound D w δ _ _ B (hom 0 3) (hom 1 3) hBoundZ2
  · have k := (hK K F D (u ∘ c) (matched_basic_comp_perm7 D u hu _) w δ q h2 hap
      hfr (by rw [coord_max_comp_perm6]; simpa [finiteness_branch_of_auxiliary_results] using h3)).2
    simp only [Function.comp_apply, ArithmeticCore.DiophantineExamples.auxiliaryExpression,
        ArithmeticCore.DiophantineExamples.sumLogDerivRatios, c0, c1, c2, finiteness_branch_of_auxiliary_results,
        valuation_second_log_deriv_diff_eq_one, b2,
      first_index_card_le_two_pow_T] at k
    have e : (u 2 / u 3) ^ 2 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 1) +
        (u 1 / u 3) ^ 2 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) -
        u 1 / u 3 * (u 2 / u 3) * logDeriv2 D (u 0 / u 3) * (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3)) =
        (u 2 ^ 2 * quadraticSymbol D δ q (-u 2 / u 3) (-u 0 / u 3) + u 1 ^ 2 * quadraticSymbol D δ q (-u 1 / u 3)
          (-u 0 / u 3) - u 1 * u 2 * logDeriv2 D (u 0 / u 3) * (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3))) /
          u 3 ^ 2 := by
      simp only [ArithmeticCore.DiophantineExamples.auxiliaryExpression, Function.comp_apply,
          valuation_second_log_deriv_diff_eq_one, b2, first_index_card_le_two_pow_T, d1, d2, d3]
      rw [normalized_block_triple_identity D δ q (-u 0 / u 3) (-u 2 / u 3)]
      ring
    rw [e]
    refine coordinate_ratio_valuation_bound w u hu3 h3 _ B (le_trans k ?_)
    refine ratio_le_one_of_three_eq_sup w u h3 2 1 _ _ _ B ?_ ?_ (hom 0 3)
    · exact normalized_block_bound D w δ _ _ B (hom 2 3) (hom 0 3) hBoundY3
    · exact normalized_block_bound D w δ _ _ B (hom 1 3) (hom 0 3) (by rw [hjs]; exact hBoundZ2)

theorem hom_pair_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) : logDeriv2 D (a / c) = logDeriv2 D a - logDeriv2 D c := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem hom_triple_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (hNonzero : ∀ i, u i ≠ 0) :
    u 0 * logDeriv2 D (u 0) + u 1 * logDeriv2 D (u 1) + u 2 * logDeriv2 D (u 2) + u 3 * logDeriv2 D (u 3) = 0 := by
  have h : ∀ i, u i * logDeriv2 D (u i) = D (u i) := fun i => by
    unfold logDeriv2
    exact mul_div_cancel₀ _ (hNonzero i)
  rw [h, h, h, h, ← map_add, ← map_add, ← map_add]
  rw [Fin.sum_univ_four] at hsum
  rw [hsum, map_zero]

theorem hom_composition_field_identity {F : Type} [Field F] (prodB valuation_second_log_deriv_diff_eq_one b2
    projectedUnitValuation hWidthBound two_mul_dist_le_of_geodesics hMul7 H0 H1 H2 hFinalCond : F)
    (hs : prodB + valuation_second_log_deriv_diff_eq_one + b2 + 1 = 0) (ht : prodB * projectedUnitValuation +
        valuation_second_log_deriv_diff_eq_one * hWidthBound + b2 * two_mul_dist_le_of_geodesics + hMul7 = 0) :
    H2 - b2 ^ 2 * hFinalCond + b2 * (projectedUnitValuation - hWidthBound) * ((projectedUnitValuation -
        hWidthBound) + (two_mul_dist_le_of_geodesics - hMul7)) =
      -b2 ^ 2 * (H0 + H1 + H2 + hFinalCond - ((projectedUnitValuation - hWidthBound) + (two_mul_dist_le_of_geodesics - hMul7)) ^ 2) +
        (b2 ^ 2 * H0 + prodB ^ 2 * H2 - prodB * b2 * (hWidthBound - hMul7) * ((projectedUnitValuation -
            two_mul_dist_le_of_geodesics) + (hWidthBound - hMul7))) +
        (b2 ^ 2 * H1 + valuation_second_log_deriv_diff_eq_one ^ 2 * H2 - valuation_second_log_deriv_diff_eq_one *
            b2 * (projectedUnitValuation - hMul7) * ((hWidthBound - two_mul_dist_le_of_geodesics) +
            (projectedUnitValuation - hMul7))) +
        2 * (prodB * valuation_second_log_deriv_diff_eq_one - b2) * H2 +
        2 * (b2 * ((hWidthBound - two_mul_dist_le_of_geodesics) * (prodB * (hWidthBound - hMul7) +
            valuation_second_log_deriv_diff_eq_one * (projectedUnitValuation - hMul7)) -
          ((projectedUnitValuation - hWidthBound) + (two_mul_dist_le_of_geodesics - hMul7)) * (prodB *
              (projectedUnitValuation - hWidthBound) + b2 * ((projectedUnitValuation - hWidthBound) +
              (two_mul_dist_le_of_geodesics - hMul7))))) := by
  linear_combination
    (-H2*prodB - H2*valuation_second_log_deriv_diff_eq_one + H2*b2 + H2 + prodB^2*b2*projectedUnitValuation^2 +
        2*prodB*valuation_second_log_deriv_diff_eq_one*b2*projectedUnitValuation*hWidthBound +
        2*prodB*b2^2*projectedUnitValuation*two_mul_dist_le_of_geodesics
      + 2*prodB*b2*projectedUnitValuation^2 - 2*prodB*b2*projectedUnitValuation*hWidthBound +
          prodB*b2*projectedUnitValuation*two_mul_dist_le_of_geodesics +
          valuation_second_log_deriv_diff_eq_one^2*b2*hWidthBound^2 +
          2*valuation_second_log_deriv_diff_eq_one*b2^2*hWidthBound*two_mul_dist_le_of_geodesics
      + 2*valuation_second_log_deriv_diff_eq_one*b2*projectedUnitValuation*hWidthBound -
          2*valuation_second_log_deriv_diff_eq_one*b2*hWidthBound^2 +
          valuation_second_log_deriv_diff_eq_one*b2*hWidthBound*two_mul_dist_le_of_geodesics +
          b2^3*two_mul_dist_le_of_geodesics^2 + 2*b2^2*projectedUnitValuation*two_mul_dist_le_of_geodesics -
          2*b2^2*hWidthBound*two_mul_dist_le_of_geodesics
      + b2^2*two_mul_dist_le_of_geodesics^2 + b2*projectedUnitValuation^2 - 2*b2*projectedUnitValuation*hWidthBound +
          b2*projectedUnitValuation*two_mul_dist_le_of_geodesics + b2*hWidthBound^2 -
          b2*hWidthBound*two_mul_dist_le_of_geodesics) * hs +
    (-b2*(prodB^2*projectedUnitValuation + prodB*valuation_second_log_deriv_diff_eq_one*projectedUnitValuation +
        prodB*valuation_second_log_deriv_diff_eq_one*hWidthBound + prodB*b2*projectedUnitValuation +
        prodB*b2*two_mul_dist_le_of_geodesics + 3*prodB*projectedUnitValuation - 2*prodB*hWidthBound +
        prodB*two_mul_dist_le_of_geodesics
      - prodB*hMul7 + valuation_second_log_deriv_diff_eq_one^2*hWidthBound +
          valuation_second_log_deriv_diff_eq_one*b2*hWidthBound +
          valuation_second_log_deriv_diff_eq_one*b2*two_mul_dist_le_of_geodesics +
          2*valuation_second_log_deriv_diff_eq_one*projectedUnitValuation -
          valuation_second_log_deriv_diff_eq_one*hWidthBound +
          valuation_second_log_deriv_diff_eq_one*two_mul_dist_le_of_geodesics -
          valuation_second_log_deriv_diff_eq_one*hMul7 + b2^2*two_mul_dist_le_of_geodesics
      + 2*b2*projectedUnitValuation - 2*b2*hWidthBound + 2*b2*two_mul_dist_le_of_geodesics - b2*hMul7 +
          projectedUnitValuation - hWidthBound)) * ht

theorem hom_composition_pair_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (H0 H1 H2 hFinalCond : F) (B : Γ) (hsum : ∑ i, u i = 0)
    (hNonzero : ∀ i, u i ≠ 0) (h3 : w (u 3) = n746359 w u) (hom : ∀ i j, w (logDeriv2 D (u i / u j)) ≤ B)
    (hEntropyLe : w H2 ≤ B ^ 2) (hC : w (H0 + H1 + H2 + hFinalCond - sumLogDerivRatios D u ^ 2) ≤ w 2 * B ^ 2)
    (hNondeg9 : w ((u 2 / u 3) ^ 2 * H0 + (u 0 / u 3) ^ 2 * H2 -
      u 0 / u 3 * (u 2 / u 3) * logDeriv2 D (u 1 / u 3) * (logDeriv2 D (u 0 / u 2) + logDeriv2 D (u 1 / u 3))) ≤
        w 2 * B ^ 2)
    (h12 : w ((u 2 / u 3) ^ 2 * H1 + (u 1 / u 3) ^ 2 * H2 -
      u 1 / u 3 * (u 2 / u 3) * logDeriv2 D (u 0 / u 3) * (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3))) ≤
        w 2 * B ^ 2) :
    w (H2 - (u 2 / u 3) ^ 2 * hFinalCond + u 2 / u 3 * logDeriv2 D (u 0 / u 1) * sumLogDerivRatios D u) ≤ w 2 * B ^ 2 := by
  have hω : ∀ i j, logDeriv2 D (u i / u j) = logDeriv2 D (u i) - logDeriv2 D (u j) := fun i j =>
    hom_pair_expansion D (hNonzero i) (hNonzero j)
  have huThreeVal := hNonzero 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 + 1 = 0 := by
    have h := hsum
    rw [Fin.sum_univ_four] at h
    field_simp
    linear_combination h
  have ht : u 0 / u 3 * logDeriv2 D (u 0) + u 1 / u 3 * logDeriv2 D (u 1) + u 2 / u 3 * logDeriv2 D (u 2) +
      logDeriv2 D (u 3) = 0 := by
    have h := hom_triple_expansion D u hsum hNonzero
    field_simp
    linear_combination h
  have e := hom_composition_field_identity (u 0 / u 3) (u 1 / u 3) (u 2 / u 3) (logDeriv2 D (u 0)) (logDeriv2 D (u 1))
    (logDeriv2 D (u 2)) (logDeriv2 D (u 3)) H0 H1 H2 hFinalCond hs ht
  rw [← hω 0 1, ← hω 2 3, ← hω 1 3, ← hω 0 2, ← hω 0 3, ← hω 1 2] at e
  unfold sumLogDerivRatios at hC ⊢
  rw [e]
  have hpos : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 huThreeVal)
  have hb : ∀ i, w (u i / u 3) ≤ 1 := fun i => by
    rw [map_div₀]
    exact (div_le_one₀ hpos).2 (h3 ▸ valuation_le_coord_max2 w u i)
  have hm : ∀ x y : F, w x ≤ 1 → w y ≤ B → w (x * y) ≤ B := fun x y hx hy => by
    rw [map_mul]
    simpa using mul_le_mul' hx hy
  have hga : w (logDeriv2 D (u 0 / u 1) + logDeriv2 D (u 2 / u 3)) ≤ B := w.map_add_le (hom 0 1) (hom 2 3)
  have hBLe2 : ∀ x y : F, w x ≤ B → w y ≤ B → w (x * y) ≤ B ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]
    exact mul_le_mul' hx hy
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ hNondeg9) h12) ?_) ?_
  · rw [map_mul, Valuation.map_neg, map_pow]
    calc _ ≤ 1 * (w 2 * B ^ 2) := mul_le_mul' (pow_le_one' (hb 2) 2) hC
      _ = _ := one_mul _
  · have hb01 : w (u 0 / u 3 * (u 1 / u 3) - u 2 / u 3) ≤ 1 :=
      w.map_sub_le (by rw [map_mul]; exact mul_le_one' (hb 0) (hb 1)) (hb 2)
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * 1 * B ^ 2 := mul_le_mul' (mul_le_mul' le_rfl hb01) hEntropyLe
      _ = _ := by rw [mul_one]
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul]
    calc _ ≤ 1 * B ^ 2 := by
          refine mul_le_mul' (hb 2) (w.map_sub_le (hBLe2 _ _ (hom 1 2) ?_) (hBLe2 _ _ hga ?_))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 1 3)) (hm _ _ (hb 1) (hom 0 3))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 0 1)) (hm _ _ (hb 2) hga)
      _ = _ := one_mul _

theorem hom_composition_triple_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (a / b) = logDeriv2 D a - logDeriv2 D b := by
  unfold ArithmeticCore.DiophantineExamples.logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem hom_composition_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (hNonzero : ∀ i, u i ≠ 0) :
    u 0 * (logDeriv2 D (u 0) - logDeriv2 D (u 1)) + u 2 * (logDeriv2 D (u 2) - logDeriv2 D (u 1)) +
      u 3 * (logDeriv2 D (u 3) - logDeriv2 D (u 1)) = 0 := by
  have hD : ∑ i, D (u i) = 0 := by rw [← map_sum, hsum, map_zero]
  have hw : ∀ i, D (u i) = u i * logDeriv2 D (u i) := fun i => by
    unfold ArithmeticCore.DiophantineExamples.logDeriv2
    field_simp [hNonzero i]
  rw [Fin.sum_univ_four] at hsum hD
  rw [hw, hw, hw, hw] at hD
  linear_combination hD - logDeriv2 D (u 1) * hsum

theorem hom_composition_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (hNonzero : ∀ i, u i ≠ 0) :
    blockPairExpression D δ q u - blockPairExpression D δ q (u ∘ Equiv.swap 2 3) =
      u 0 / u 2 ^ 2 * (auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) -
        (u 2 / u 3) ^ 2 * auxiliaryExpression D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) +
        u 2 / u 3 * logDeriv2 D (u 0 / u 1) * sumLogDerivRatios D u) - 2 * logDeriv2 D (u 0 / u 1) * logDeriv2 D (u 1 / u 2) / u 3 := by
  have e0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := by simp
  have e3 : (u ∘ Equiv.swap 2 3) 3 = u 2 := by simp
  have hE := hom_composition_sum_identity D u hsum hNonzero
  unfold blockPairExpression ArithmeticCore.DiophantineExamples.sumLogDerivRatios
  rw [e0, e1, e2, e3, hom_composition_triple_identity D (hNonzero 1) (hNonzero 3),
    hom_composition_triple_identity D (hNonzero 1) (hNonzero 2), hom_composition_triple_identity D (hNonzero 0) (hNonzero 1),
    hom_composition_triple_identity D (hNonzero 2) (hNonzero 3), hom_composition_triple_identity D (hNonzero 3) (hNonzero 2)]
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  generalize auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) = X at *
  generalize auxiliaryExpression D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) = Y at *
  generalize logDeriv2 D (u 0) = a at *
  generalize logDeriv2 D (u 1) = b at *
  generalize logDeriv2 D (u 2) = c at *
  generalize logDeriv2 D (u 3) = d at *
  rw [← sub_eq_zero]
  have hz : -(a - b + (c - d)) * (u 0 * (a - b) + u 2 * (c - b) + u 3 * (d - b)) /
      (u 2 * u 3) = 0 := by rw [hE]; simp
  rw [← hz]
  field_simp
  ring

theorem hom_composition_product_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold ArithmeticCore.DiophantineExamples.logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem hom_composition_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) (hx : x ≠ 0) : x * logDeriv2 D x = D x := by
  unfold ArithmeticCore.DiophantineExamples.logDeriv2
  field_simp

theorem hom_composition_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (hsum : ∑ i, v i = 0) (hNonzero : ∀ i, v i ≠ 0) :
    blockPairExpression D δ q v - blockPairExpression D δ q (v ∘ Equiv.swap 1 2) =
      v 0 / (v 1 ^ 2 * v 2 ^ 2) * (v 1 ^ 2 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) -
        v 2 ^ 2 * auxiliaryExpression D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
        v 1 * v 2 * logDeriv2 D (v 0 / v 3) * sumLogDerivRatios D v) - 2 * logDeriv2 D (v 0 / v 3) * logDeriv2 D (v 2 / v 3) / v 1 := by
  have hWitness : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hS : v 0 * logDeriv2 D (v 0) + v 1 * logDeriv2 D (v 1) + v 2 * logDeriv2 D (v 2) + v 3 * logDeriv2 D (v 3) = 0 := by
    rw [hom_composition_ratio_identity D _ (hNonzero 0), hom_composition_ratio_identity D _ (hNonzero 1),
      hom_composition_ratio_identity D _ (hNonzero 2), hom_composition_ratio_identity D _ (hNonzero 3), ← map_add, ← map_add,
      ← map_add, hWitness, map_zero]
  have e1 : auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) = quadraticSymbol D δ q (-v 1 / v 3) (-v 0 / v 3) := by
    unfold ArithmeticCore.DiophantineExamples.auxiliaryExpression
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : auxiliaryExpression D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) =
      quadraticSymbol D δ q (-v 2 / v 3) (-v 0 / v 3) := by
    unfold ArithmeticCore.DiophantineExamples.auxiliaryExpression
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e3 : sumLogDerivRatios D (v ∘ Equiv.swap 1 2) = logDeriv2 D (v 0 / v 2) + logDeriv2 D (v 1 / v 3) := by
    unfold ArithmeticCore.DiophantineExamples.sumLogDerivRatios
    simp [Equiv.swap_apply_of_ne_of_ne]
  have hEstimate12 : (v ∘ Equiv.swap 1 2) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hRelBound : (v ∘ Equiv.swap 1 2) 1 = v 2 := by simp
  have hSix2 : (v ∘ Equiv.swap 1 2) 2 = v 1 := by simp
  have hSeven : (v ∘ Equiv.swap 1 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  unfold blockPairExpression
  rw [e1, e2, e3, hEstimate12, hRelBound, hSix2, hSeven]
  unfold ArithmeticCore.DiophantineExamples.sumLogDerivRatios
  have hnNonneg := hNonzero 0
  have hn1 := hNonzero 1
  have hn2 := hNonzero 2
  have hn3 := hNonzero 3
  rw [hom_composition_product_identity D _ _ hn1 hn3, hom_composition_product_identity D _ _ hnNonneg hn1,
    hom_composition_product_identity D _ _ hn2 hn3, hom_composition_product_identity D _ _ hnNonneg hn2,
    hom_composition_product_identity D _ _ hnNonneg hn3]
  generalize quadraticSymbol D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize quadraticSymbol D δ q (-v 2 / v 3) (-v 0 / v 3) = f2
  generalize logDeriv2 D (v 0) = a at hS ⊢
  generalize logDeriv2 D (v 1) = b at hS ⊢
  generalize logDeriv2 D (v 2) = c at hS ⊢
  generalize logDeriv2 D (v 3) = d at hS ⊢
  have hT : v 0 * a + v 1 * b + v 2 * c + v 3 * d - d * (v 0 + v 1 + v 2 + v 3) = 0 := by
    rw [hS, hWitness]
    ring
  linear_combination (norm := skip) ((a - d) - (b - d) + (c - d)) / (v 1 * v 2) * hT
  field_simp
  ring

theorem hom_composition_triple_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : F) : logDeriv2 D (-a) = logDeriv2 D a := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem hom_composition_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (B : Γ) (hOrderEq8 : w (logDeriv2 D a) ≤ B) (hLogDeriv : w (logDeriv2 D b) ≤ B) (hba : w (halfSymbol D δ b a) ≤ B) :
    w (halfSymbol D δ a b) ≤ B ∧ w (halfSymbol D δ (-a) (-b)) ≤ B := by
  have hab := (estimate_of_no_submaximal_pairing.block_triple_expression_identity D w δ hap a 1 b ha one_ne_zero hb).2.2.2
  have hnb := (estimate_of_no_submaximal_pairing.block_triple_expression_identity D w δ hap a 1 (-b) ha one_ne_zero
      (neg_ne_zero.2 hb)).2.2.2
  obtain ⟨h1, h2, -, -⟩ :=
    estimate_of_no_submaximal_pairing.block_triple_expression_identity D w δ hap (-1) a (-b) (by norm_num) ha (neg_ne_zero.2 hb)
  obtain ⟨h3, h4, -, -⟩ :=
    estimate_of_no_submaximal_pairing.block_triple_expression_identity D w δ hap (-1) b a (by norm_num) hb ha
  rw [hom_composition_triple_bound, neg_one_mul] at h1
  rw [hom_composition_triple_bound] at h2
  rw [neg_one_mul] at h3
  refine ⟨by rw [hab, Valuation.map_neg]; exact hba, ?_⟩
  have hX : w (halfSymbol D δ (-b) a) ≤ B := by
    have e : halfSymbol D δ (-b) a =
        (halfSymbol D δ (-b) a - halfSymbol D δ (-1) a - halfSymbol D δ b a) + halfSymbol D δ (-1) a + halfSymbol D δ b a := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h3.trans hOrderEq8) (h4.trans hOrderEq8)) hba
  rw [hnb] at h1
  have e' : halfSymbol D δ (-a) (-b) =
      (halfSymbol D δ (-a) (-b) - halfSymbol D δ (-1) (-b) - -halfSymbol D δ (-b) a) + halfSymbol D δ (-1) (-b) -
        halfSymbol D δ (-b) a := by ring
  rw [e']
  exact Valuation.map_sub_le _ (Valuation.map_add_le _ (h1.trans hLogDeriv) (h2.trans hLogDeriv)) hX

theorem hom_composition_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticCorrectionBounds w δ q) (g h : F)
    (hg : g ≠ 0) (hh' : h ≠ 0) (B : Γ) (hj : w (halfSymbol D δ g h) ≤ B) (hBlockInv : w (logDeriv2 D g) ≤ B)
    (hBlockH : w (logDeriv2 D h) ≤ B) : w (quadraticSymbol D δ q g h) ≤ B ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hfr.bound x) zero_le
  unfold quadraticSymbol
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    calc w (q g / g ^ 2) * w (logDeriv2 D h) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq g hg) (pow_le_pow_left' hBlockH 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc w (q h / h ^ 2) * w (logDeriv2 D g) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq h hh') (pow_le_pow_left' hBlockInv 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, pow_two]; exact mul_le_mul' hBlockInv hBlockH

theorem hom_composition_normalized_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (a / b) = logDeriv2 D a - logDeriv2 D b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c * b := ⟨a / b, (div_mul_cancel₀ a hb).symm⟩
  have hc : c ≠ 0 := left_ne_zero_of_mul ha
  rw [mul_div_cancel_right₀ c hb]
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem hom_estimate_of_last_eq_sup : WeightedSymbolSumBounds → Val fun D v w δ q => w (v 3) = n746359 w v → ∀ B : Γ,
    (∀ i j, w (logDeriv2 D (v i / v j)) ≤ B) →
    w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) ≤ B → w (halfSymbol D δ (v 0 / v 3) (v 2 / v 3)) ≤ B →
    w (halfSymbol D δ (v 1 / v 3) (v 0 / v 3)) ≤ B →
    w (v 1 ^ 2 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) -
      v 2 ^ 2 * auxiliaryExpression D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
      v 1 * v 2 * logDeriv2 D (v 0 / v 3) * sumLogDerivRatios D v) ≤ w 2 * (n746359 w v * B) ^ 2 := by
  intro hK K F _ _ _ _ _ D v hWitness w δ q h2 hap hfr h3 B hom hj1 hj2 hTripleBound3
  have hNonzero : ∀ i, v i ≠ 0 := hWitness.ne
  set v' := (v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2 with hv'
  have e0 : v' 0 = v 1 := congrArg v (by decide)
  have e1 : v' 1 = v 2 := congrArg v (by decide)
  have e2 : v' 2 = v 0 := congrArg v (by decide)
  have e3 : v' 3 = v 3 := congrArg v (by decide)
  have hs' : NondegenerateSolution D v' := matched_basic_comp_perm7 D _ (matched_basic_comp_perm7 D v hWitness _) _
  have hn' : n746359 w v' = n746359 w v := by rw [hv', coord_max_comp_perm6, coord_max_comp_perm6]
  have hTLe : w (v' 3) = n746359 w v' := by rw [e3, hn', h3]
  obtain ⟨-, hk⟩ := hK K F D v' hs' w δ q h2 hap hfr hTLe
  have hH : auxiliaryExpression D δ q (v' ∘ Equiv.swap 0 1) = auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) := by
    unfold auxiliaryExpression
    simp [v', Equiv.swap_apply_def]
  have hg' : sumLogDerivRatios D v' = logDeriv2 D (v 1 / v 2) + logDeriv2 D (v 0 / v 3) := by
    unfold sumLogDerivRatios
    rw [e0, e1, e2, e3]
  have hg : sumLogDerivRatios D v = logDeriv2 D (v 1 / v 2) + logDeriv2 D (v 0 / v 3) + 2 * logDeriv2 D (v 2 / v 1) := by
    unfold sumLogDerivRatios
    simp only [hom_composition_normalized_bound D _ _ (hNonzero _) (hNonzero _)]
    ring
  rw [e0, e1, e2, e3, hH, hg'] at hk
  obtain ⟨hPairA, hPairB⟩ := hom_composition_error_bound D w δ hap (v 2 / v 3) (v 0 / v 3)
    (div_ne_zero (hNonzero 2) (hNonzero 3)) (div_ne_zero (hNonzero 0) (hNonzero 3)) B (hom 2 3) (hom 0 3) hj2
  have hHeightLe28 : w (auxiliaryExpression D δ q v') ≤ B ^ 2 := by
    unfold auxiliaryExpression
    rw [e1, e2, e3, neg_div, neg_div]
    refine hom_composition_scale_bound D w δ q hfr _ _ (neg_ne_zero.2 (div_ne_zero (hNonzero 2) (hNonzero 3)))
      (neg_ne_zero.2 (div_ne_zero (hNonzero 0) (hNonzero 3))) B hPairB ?_ ?_
    · rw [hom_composition_triple_bound]; exact hom 2 3
    · rw [hom_composition_triple_bound]; exact hom 0 3
  have hNormLe : ∀ i, w (v i) ≤ n746359 w v := fun i => valuation_le_coord_max2 w v i
  have huBound : size D w δ (v 2 / v 3) (v 0 / v 3) ≤ B :=
    max_le hPairA (max_le (hom 2 3) (hom 0 3))
  have hBudgetNonneg4 : size D w δ (v 1 / v 3) (v 0 / v 3) ≤ B :=
    max_le hTripleBound3 (max_le (hom 1 3) (hom 0 3))
  have hM : max (max (w (v 2) * size D w δ (v 2 / v 3) (v 0 / v 3))
      (w (v 1) * size D w δ (v 1 / v 3) (v 0 / v 3))) (w (v 3 * logDeriv2 D (v 0 / v 3))) ≤
      n746359 w v * B := by
    refine max_le (max_le (mul_le_mul' (hNormLe 2) huBound) (mul_le_mul' (hNormLe 1) hBudgetNonneg4)) ?_
    rw [map_mul]
    exact mul_le_mul' (hNormLe 3) (hom 0 3)
  have hK' : w (v 2 ^ 2 * auxiliaryExpression D δ q v' + v 1 ^ 2 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) -
      v 1 * v 2 * logDeriv2 D (v 0 / v 3) * (logDeriv2 D (v 1 / v 2) + logDeriv2 D (v 0 / v 3))) ≤
      w 2 * (n746359 w v * B) ^ 2 :=
    hk.trans (mul_le_mul_right (pow_le_pow_left' hM 2) _)
  have hX : w (2 * v 2 ^ 2 * auxiliaryExpression D δ q v') ≤ w 2 * (n746359 w v * B) ^ 2 := by
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (hNormLe 2) 2) hHeightLe28) _
  have hY : w (2 * v 1 * v 2 * logDeriv2 D (v 0 / v 3) * logDeriv2 D (v 2 / v 1)) ≤
      w 2 * (n746359 w v * B) ^ 2 := by
    have e : 2 * v 1 * v 2 * logDeriv2 D (v 0 / v 3) * logDeriv2 D (v 2 / v 1) =
        2 * ((v 1 * logDeriv2 D (v 0 / v 3)) * (v 2 * logDeriv2 D (v 2 / v 1))) := by ring
    rw [e, map_mul, map_mul, pow_two]
    refine mul_le_mul_right (mul_le_mul' ?_ ?_) _
    · rw [map_mul]; exact mul_le_mul' (hNormLe 1) (hom 0 3)
    · rw [map_mul]; exact mul_le_mul' (hNormLe 2) (hom 2 1)
  have hT : v 1 ^ 2 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) - v 2 ^ 2 * auxiliaryExpression D δ q v' -
      v 1 * v 2 * logDeriv2 D (v 0 / v 3) * sumLogDerivRatios D v =
      (v 2 ^ 2 * auxiliaryExpression D δ q v' + v 1 ^ 2 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) -
        v 1 * v 2 * logDeriv2 D (v 0 / v 3) * (logDeriv2 D (v 1 / v 2) + logDeriv2 D (v 0 / v 3))) -
      2 * v 2 ^ 2 * auxiliaryExpression D δ q v' - 2 * v 1 * v 2 * logDeriv2 D (v 0 / v 3) * logDeriv2 D (v 2 / v 1) := by
    rw [hg]; ring
  rw [hT]
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hK' hX) hY

theorem permuted_hom_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g k : F) : halfSymbol D δ k g = -halfSymbol D δ g k := by
  unfold halfSymbol symbol
  rw [mul_comm k g]
  ring

theorem permuted_hom_triple_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : halfSymbol D δ g g = 0 := by
  unfold halfSymbol symbol
  simp

theorem permuted_hom_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g k : F) (B : Γ)
    (h : w (halfSymbol D δ g k) ≤ B) : w (halfSymbol D δ k g) ≤ B := by
  rw [permuted_hom_pair_bound, Valuation.map_neg]
  exact h

theorem permuted_hom_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (g g' k : F)
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (halfSymbol D δ g k) ≤ B)
    (h2 : w (halfSymbol D δ g' k) ≤ B) (hk' : w (logDeriv2 D k) ≤ B) : w (halfSymbol D δ (g * g') k) ≤ B := by
  have hA := (block_triple_expression_identity D w δ hap g g' k hg hg' hk).1
  have e : halfSymbol D δ (g * g') k =
      (halfSymbol D δ (g * g') k - halfSymbol D δ g k - halfSymbol D δ g' k) + halfSymbol D δ g k + halfSymbol D δ g' k := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (hA.trans hk') h1)) h2)

theorem hom_auxiliary_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (halfSymbol D δ g k) ≤ B) (hk' : w (logDeriv2 D k) ≤ B) :
    w (halfSymbol D δ g⁻¹ k) ≤ B := by
  obtain ⟨hA, -, hLeEstimate, -⟩ := block_triple_expression_identity D w δ hap g g⁻¹ k hg (inv_ne_zero hg) hk
  rw [mul_inv_cancel₀ hg] at hA
  have e : halfSymbol D δ g⁻¹ k =
      halfSymbol D δ 1 k - halfSymbol D δ g k - (halfSymbol D δ 1 k - halfSymbol D δ g k - halfSymbol D δ g⁻¹ k) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
    (max_le (hLeEstimate.trans hk') h1)) (hA.trans hk'))

theorem hom_auxiliary_reduction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (halfSymbol D δ g k) ≤ B) (hk' : w (logDeriv2 D k) ≤ B) :
    w (halfSymbol D δ (-g) k) ≤ B := by
  have h := (block_triple_expression_identity D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk).2.1
  rw [neg_eq_neg_one_mul g]
  exact permuted_hom_scale_bound D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk B (h.trans hk')
    h1 hk'

theorem hom_auxiliary_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem q_approximation_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hq : QuadraticCorrectionBounds w δ q) (g : F) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have h0 : w g ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hg)
  rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 h0)]
  exact hq.bound g

theorem hom_quadratic_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : QuadraticCorrectionBounds w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (B : Γ) (hj : w (halfSymbol D δ g h) ≤ B) (hBlockInv : w (logDeriv2 D g) ≤ B)
    (hBlockH : w (logDeriv2 D h) ≤ B) : w (quadraticSymbol D δ q g h) ≤ B ^ 2 := by
  unfold quadraticSymbol
  have t1 : w (halfSymbol D δ g h ^ 2) ≤ B ^ 2 := by rw [map_pow]; exact pow_le_pow_left' hj 2
  have t2 : w (q g / g ^ 2 * logDeriv2 D h ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (q_approximation_valuation_bound w δ q hq g hg) (pow_le_pow_left' hBlockH 2)).trans_eq
      (one_mul _)
  have hEstimate13 : w (q h / h ^ 2 * logDeriv2 D g ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (q_approximation_valuation_bound w δ q hq h hh) (pow_le_pow_left' hBlockInv 2)).trans_eq
      (one_mul _)
  have zilber_pink_of_orthogonal_to_both : w (logDeriv2 D g * logDeriv2 D h) ≤ B ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' hBlockInv hBlockH
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (le_trans (Valuation.map_add _ _ _) (max_le t1 t2)) hEstimate13)) zilber_pink_of_orthogonal_to_both)

theorem hom_quadratic_term_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0)
    (B : Γ) (hom : ∀ i j, w (logDeriv2 D (u i / u j)) ≤ B) (hj1 : w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ≤ B)
    (hj2 : w (halfSymbol D δ (u 0 / u 3) (u 2 / u 3)) ≤ B) (hTripleBound3 : w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ≤ B)
    (a b c : Fin 4) : w (halfSymbol D δ (u a / u c) (u b / u c)) ≤ B ∧
      ∀ q : F → F, QuadraticCorrectionBounds w δ q → w (quadraticSymbol D δ q (-u a / u c) (-u b / u c)) ≤ B ^ 2 := by
  have h3 : u 3 ≠ 0 := hNonzero 3
  have hXNeZero : ∀ i, u i / u 3 ≠ 0 := fun i => div_ne_zero (hNonzero i) h3
  have hX : ∀ i j, w (halfSymbol D δ (u i / u 3) (u j / u 3)) ≤ B := by
    have hPowUpper4 : u 3 / u 3 = 1 := div_self h3
    have hBase4 : ∀ j, w (halfSymbol D δ 1 (u j / u 3)) ≤ B := fun j =>
      ((block_triple_expression_identity D w δ hap 1 1 (u j / u 3) one_ne_zero one_ne_zero
        (hXNeZero j)).2.2.1).trans (hom j 3)
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [permuted_hom_triple_bound, Valuation.map_zero]; exact zero_le)
      | exact hj1 | exact hj2 | exact hTripleBound3
      | exact permuted_hom_error_bound D w δ _ _ B hj1
      | exact permuted_hom_error_bound D w δ _ _ B hj2
      | exact permuted_hom_error_bound D w δ _ _ B hTripleBound3
      | (simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at *
         first
         | (rw [hPowUpper4]; exact hBase4 _)
         | (rw [hPowUpper4]; exact permuted_hom_error_bound D w δ _ _ B (hBase4 _)))
  have hr : ∀ a c, u a / u c = u a / u 3 * (u c / u 3)⁻¹ := fun a c => by
    have := hNonzero a; have := hNonzero c; field_simp
  have hL : ∀ k : F, k ≠ 0 → w (logDeriv2 D k) ≤ B → (∀ i, w (halfSymbol D δ (u i / u 3) k) ≤ B) →
      ∀ a c, w (halfSymbol D δ (u a / u c) k) ≤ B := by
    intro k hk hValid hik a c
    rw [hr a c]
    exact permuted_hom_scale_bound D w δ hap _ _ k (hXNeZero a) (inv_ne_zero (hXNeZero c)) hk B (hik a)
      (hom_auxiliary_expansion D w δ hap _ k (hXNeZero c) hk B (hik c) hValid) hValid
  have hIndexJ : ∀ a b c, w (halfSymbol D δ (u a / u c) (u b / u c)) ≤ B := by
    intro a b c
    refine hL _ (div_ne_zero (hNonzero b) (hNonzero c)) (hom b c) (fun i => ?_) a c
    exact permuted_hom_error_bound D w δ _ _ B
      (hL _ (hXNeZero i) (hom i 3) (fun j => hX j i) b c)
  refine ⟨hIndexJ a b c, fun q hq => ?_⟩
  have hx : u a / u c ≠ 0 := div_ne_zero (hNonzero a) (hNonzero c)
  have hy : u b / u c ≠ 0 := div_ne_zero (hNonzero b) (hNonzero c)
  rw [neg_div, neg_div]
  refine hom_quadratic_error_bound D w δ q hq _ _ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy) B ?_
    (by rw [hom_auxiliary_bound]; exact hom a c) (by rw [hom_auxiliary_bound]; exact hom b c)
  have hxy : w (halfSymbol D δ (-(u a / u c)) (u b / u c)) ≤ B :=
    hom_auxiliary_reduction D w δ hap _ _ hx hy B (hIndexJ a b c) (hom b c)
  have hyx : w (halfSymbol D δ (-(u b / u c)) (-(u a / u c))) ≤ B :=
    hom_auxiliary_reduction D w δ hap _ _ hy (neg_ne_zero.2 hx) B (permuted_hom_error_bound D w δ _ _ B hxy)
      (by rw [hom_auxiliary_bound]; exact hom a c)
  exact permuted_hom_error_bound D w δ _ _ B hyx

theorem ratio_bound_of_two_eq_sup {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (i j : Fin 4) (hij : i ≠ j) :
    w (u 0) * w (u 1) ≤ w (u i) * w (u j) := by
  have ha := valuation_le_coord_max2 w u 0
  have hb := valuation_le_coord_max2 w u 1
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h2, h3]
       first
        | exact le_rfl
        | exact (mul_comm _ _).le
        | exact mul_le_mul_right hb _
        | exact (mul_le_mul_right hb _).trans (mul_comm _ _).le
        | exact mul_le_mul_left ha _
        | exact (mul_le_mul_left ha _).trans (mul_comm _ _).le
        | exact mul_le_mul' ha hb)

theorem swapped_hom_pair_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (h2 : w (u 2) = n746359 w u)
    (h3 : w (u 3) = n746359 w u) :
    blockTripleExpression D w δ u ^ 7 * (w (u 0) * w (u 1)) ≤
      max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) * n746359 w u ^ 2 := by
  set M := max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := n746359 w u with hN
  have hNBound : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 2)
  have hpBound : 0 < N := zero_lt_iff.mpr hNBound
  have hProdBound : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have hom : ∀ c : Fin 4 × Fin 4,
      w (logDeriv2 D (u c.1 / u c.2)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have : logDeriv2 D (u i / u i) = 0 := by
        rw [div_self (hNonzero i)]; unfold ArithmeticCore.DiophantineExamples.logDeriv2; simp
      rw [this, map_zero, zero_pow (by norm_num), zero_mul]
      exact zero_le
    · have hpp : pp D w u i j ≤ M :=
        le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
          (Finset.mem_univ (i, j))) (le_max_left _ _)
      unfold ArithmeticCore.DiophantineExamples.pp at hpp
      rw [div_le_iff₀ (pow_pos hpBound 2), map_mul, map_mul, map_pow] at hpp
      calc w (logDeriv2 D (u i / u j)) ^ 7 * (w (u 0) * w (u 1))
          ≤ w (logDeriv2 D (u i / u j)) ^ 7 * (w (u i) * w (u j)) :=
            mul_le_mul_right (ratio_bound_of_two_eq_sup w u h2 h3 i j hij) _
        _ = w (u i) * w (u j) * w (logDeriv2 D (u i / u j)) ^ 7 := mul_comm _ _
        _ ≤ M * N ^ 2 := hpp
  have hjk : ∀ k : Fin 4, w (halfSymbol D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro k
    have hj : normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k) ≤ M :=
      le_trans (Finset.le_sup (f := fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
        (le_max_right _ _)
    unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight at hj
    have hpc : ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i := Equiv.prod_comp (Equiv.swap 0 k) u
    rw [coord_max_comp_perm6, ← hN, hpc, div_le_iff₀ (pow_pos hpBound 4), map_mul, map_pow, hProdBound] at hj
    rw [← mul_le_mul_iff_left₀ (pow_pos hpBound 2)]
    convert hj using 1
    · ac_rfl
    · rw [mul_assoc, ← pow_add]
  have hkReal := hjk 0
  have hkBound5 := hjk 1
  have hkBound6 := hjk 2
  simp only [Equiv.swap_self, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.swap_apply_def]
    at hkReal hkBound5 hkBound6
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true] at hkReal hkBound5 hkBound6
  unfold blockTripleExpression
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2)))
  rw [hc]
  have key : ∀ x y : Γ, x ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 →
      y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 → max x y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  exact key _ _ (hom c) (key _ _ hkReal (key _ _ hkBound5 hkBound6))

theorem swapped_hom_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (h2 : w (u 2) = n746359 w u)
    (h3 : w (u 3) = n746359 w u) (X : F)
    (hX : w X ≤ w 2 * (w (u 0) * blockTripleExpression D w δ u ^ 2 / n746359 w u ^ 2)) :
    nu2 w u X ≤ w 2 ^ 49 *
      max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  set M := max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) with hM
  have hB := swapped_hom_pair_identity D w δ u hNonzero h2 h3
  rw [← hM] at hB
  set N := n746359 w u with hN
  set commonBound := blockTripleExpression D w δ u with hMatVec
  have hNBound : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 2)
  have hpBound : 0 < N := zero_lt_iff.mpr hNBound
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  have hap : 0 < w (u 0) := zero_lt_iff.mpr ha0
  have hProdBound : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / w (u 0) ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ hap, hProdBound]
    calc (w (u 0) * w (u 1) * N ^ 2) ^ 2 * w X ^ 7
        ≤ (w (u 0) * w (u 1) * N ^ 2) ^ 2 * (w 2 * (w (u 0) * commonBound ^ 2 / N ^ 2)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * w (u 0) * (commonBound ^ 7 * (w (u 0) * w (u 1))) ^ 2 * (w (u 0) ^ 6 / N ^ 10) := by
          field_simp
      _ ≤ w 2 ^ 7 * w (u 0) * (M * N ^ 2) ^ 2 * (w (u 0) ^ 6 / N ^ 10) :=
          mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hB 2) _) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) * (w (u 0) ^ 6 / N ^ 6) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * w (u 0) * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos hpBound 6)).mpr (pow_le_pow_left' (valuation_le_coord_max2 w u 0) 6)) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) := mul_one _
  unfold nu2
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem swapped_hom_auxiliary_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w (u i) * w (u j) * w (logDeriv2 D (u i / u j)) ^ 7 ≤
      max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) * n746359 w u ^ 2 := by
  have hN : 0 < n746359 w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 0))) (valuation_le_coord_max2 w u 0)
  have hpp : pp D w u i j ≤
      max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) :=
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  unfold ArithmeticCore.DiophantineExamples.pp at hpp
  rwa [div_le_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow] at hpp

theorem swapped_hom_auxiliary_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (h2 : w (u 2) = n746359 w u)
    (h3 : w (u 3) = n746359 w u) (a b : Fin 4) (ha : a = 1 ∨ w (u a) = n746359 w u)
    (hb : w (u b) = n746359 w u) (X : F)
    (hX : w X ≤ w 2 * (w (logDeriv2 D (u 0 / u a)) * w (logDeriv2 D (u a / u b)) / n746359 w u)) :
    nu2 w u X ≤ w 2 ^ 49 *
      max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have hValLe12 : w (u 1) ≤ w (u a) := by
    rcases ha with rfl | ha
    · exact le_rfl
    · rw [ha]; exact valuation_le_coord_max2 w u 1
  have h1 := swapped_hom_auxiliary_identity D w δ u hNonzero 0 a
  have h2' := swapped_hom_auxiliary_identity D w δ u hNonzero a b
  rw [hb] at h2'
  set M := max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := n746359 w u with hN
  have hNBound : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 2)
  have hpBound : 0 < N := zero_lt_iff.mpr hNBound
  have hZPos : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  have hZPow : 0 < w (u 0) := zero_lt_iff.mpr hZPos
  have hNonneg : w (u a) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNonzero a)
  have hAMem : 0 < w (u a) := zero_lt_iff.mpr hNonneg
  have hProdBound : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  set ModularRelationFromDefectDrop := w (logDeriv2 D (u 0 / u a)) with hOpenAux4
  set implication2 := w (logDeriv2 D (u a / u b)) with hValuationRing
  set Z := w (u 0) with hDataZ
  set Y := w (u 1) with hY
  set A := w (u a) with hA
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / Z ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ hZPow, hProdBound]
    calc (Z * Y * N ^ 2) ^ 2 * w X ^ 7
        ≤ (Z * Y * N ^ 2) ^ 2 * (w 2 * (ModularRelationFromDefectDrop * implication2 / N)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * Z * ((Z * A * ModularRelationFromDefectDrop ^ 7) * (A * N * implication2 ^ 7)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) := by
          field_simp
      _ ≤ w 2 ^ 7 * Z * ((M * N ^ 2) * (M * N ^ 2)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) :=
          mul_le_mul_left (mul_le_mul_right (mul_le_mul' h1 h2') _) _
      _ = w 2 ^ 7 * M ^ 2 * Z * (Y ^ 2 / A ^ 2) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * Z * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos hAMem 2)).mpr (pow_le_pow_left' hValLe12 2)) _
      _ = w 2 ^ 7 * M ^ 2 * Z := mul_one _
  unfold nu2
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

end estimate_of_no_submaximal_pairing

theorem nu_bound_of_scaled_valuation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F)
    (h : w X ≤ w Y) : nu2 w u X ≤ nu2 w u Y := by
  unfold nu2
  apply pow_le_pow_left'
  simp only [map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _

theorem nu_bound_of_ratio_valuation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    nu2 w u (X - Y) ≤ max (nu2 w u X) (nu2 w u Y) := by
  rcases le_total (w X) (w Y) with h | h
  · refine le_max_of_le_right (nu_bound_of_scaled_valuation w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le h le_rfl
  · refine le_max_of_le_left (nu_bound_of_scaled_valuation w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le le_rfl h

theorem hom_auxiliary_nu_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    w (logDeriv2 D (u i / u j)) ≤ blockTripleExpression D w δ u :=
  le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2)))
    (Finset.mem_univ (i, j)))

theorem hom_pair_bound_of_annihilator (hA : LocalSymbolBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
    (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (htLower : τ 1 = 1 ∨ w (u (τ 1)) = n746359 w u) (hSq : w (u (τ 2)) = n746359 w u)
    (hCube2 : w (u (τ 3)) = n746359 w u) :
    nu2 w u (blockPairExpression D δ q (u ∘ τ) - blockPairExpression D δ q ((u ∘ τ) ∘ Equiv.swap 2 3)) ≤
      w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have hWitness : NondegenerateSolution D (u ∘ τ) := matched_basic_comp_perm7 D u hu τ
  have hNormV : n746359 w (u ∘ τ) = n746359 w u := coord_max_comp_perm6 w u τ
  have hom : ∀ i j, w (logDeriv2 D ((u ∘ τ) i / (u ∘ τ) j)) ≤ blockTripleExpression D w δ u :=
    fun i j => hom_auxiliary_nu_estimate D w δ u (τ i) (τ j)
  have hIndexJ := estimate_of_no_submaximal_pairing.hom_quadratic_term_bound D w δ hap u hu.ne (blockTripleExpression D w δ u)
    (hom_auxiliary_nu_estimate D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hj1 : w (halfSymbol D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ blockTripleExpression D w δ u :=
    (hIndexJ (τ 1) (τ 2) (τ 3)).1
  have hj2 : w (halfSymbol D δ ((u ∘ τ) 0 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ blockTripleExpression D w δ u :=
    (hIndexJ (τ 0) (τ 2) (τ 3)).1
  have hTripleBound3 : w (halfSymbol D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 0 / (u ∘ τ) 3)) ≤ blockTripleExpression D w δ u :=
    (hIndexJ (τ 1) (τ 0) (τ 3)).1
  have hVal : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by rw [hNormV]; exact hCube2
  have hC := estimate_of_no_submaximal_pairing.block_vector_bound_of_box_estimates hA.2.1 K F D (u ∘
      τ) hWitness w δ q h2 hap hfr _ hom hj1 hj2 hTripleBound3
  obtain ⟨hSymA, hSymB⟩ := estimate_of_no_submaximal_pairing.hom_bound_of_three_eq_sup hA.2.2.1 K F D (u ∘
      τ) hWitness w δ q h2 hap hfr hVal
    _ hom hj1 hj2 hTripleBound3
  have hEntropyLe : w (auxiliaryExpression D δ q ((u ∘ τ) ∘ Equiv.swap 0 2)) ≤ blockTripleExpression D w δ u ^ 2 :=
    (hIndexJ (τ 1) (τ 0) (τ 3)).2 q hfr
  have hKx := estimate_of_no_submaximal_pairing.hom_composition_pair_identity D w (u ∘
      τ) _ _ _ _ _ hWitness.eq hWitness.ne hVal hom hEntropyLe hC hSymA hSymB
  rw [estimate_of_no_submaximal_pairing.hom_composition_difference_identity D δ q (u ∘ τ) hWitness.eq hWitness.ne]
  have hnNonneg : n746359 w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (nu_bound_of_ratio_valuation w u _ _).trans (max_le ?_ ?_)
  · apply estimate_of_no_submaximal_pairing.swapped_hom_pair_bound D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / u (τ 2) ^ 2 * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_pow, hSq]
    calc w (u 0) / n746359 w u ^ 2 * w _ ≤ w (u 0) / n746359 w u ^ 2 * (w 2 * blockTripleExpression D w δ u ^ 2) :=
          mul_le_mul_right hKx _
      _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
  · apply estimate_of_no_submaximal_pairing.swapped_hom_auxiliary_bound D w δ u hu.ne hu2 hu3 (τ 1) (τ 2) htLower hSq
    show w (2 * logDeriv2 D (u (τ 0) / u (τ 1)) * logDeriv2 D (u (τ 1) / u (τ 2)) / u (τ 3)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, hCube2, mul_assoc, mul_div_assoc]

theorem hom_auxiliary_bound_of_annihilator (hA : LocalSymbolBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
    (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (htLower : w (u (τ 1)) = n746359 w u) (hSq : w (u (τ 2)) = n746359 w u) (hCube2 : w (u (τ 3)) = n746359 w u) :
    nu2 w u (blockPairExpression D δ q (u ∘ τ) - blockPairExpression D δ q ((u ∘ τ) ∘ Equiv.swap 1 2)) ≤
      w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have hWitness : NondegenerateSolution D (u ∘ τ) := matched_basic_comp_perm7 D u hu τ
  have hNormV : n746359 w (u ∘ τ) = n746359 w u := coord_max_comp_perm6 w u τ
  have hom : ∀ i j, w (logDeriv2 D ((u ∘ τ) i / (u ∘ τ) j)) ≤ blockTripleExpression D w δ u :=
    fun i j => hom_auxiliary_nu_estimate D w δ u (τ i) (τ j)
  have hIndexJ := estimate_of_no_submaximal_pairing.hom_quadratic_term_bound D w δ hap u hu.ne (blockTripleExpression D w δ u)
    (hom_auxiliary_nu_estimate D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hVal : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by rw [hNormV]; exact hCube2
  have hR := estimate_of_no_submaximal_pairing.hom_estimate_of_last_eq_sup hA.2.2.1 K F D (u ∘ τ) hWitness w δ q h2 hap hfr hVal _ hom
    (hIndexJ (τ 1) (τ 2) (τ 3)).1 (hIndexJ (τ 0) (τ 2) (τ 3)).1 (hIndexJ (τ 1) (τ 0) (τ 3)).1
  rw [hNormV] at hR
  rw [estimate_of_no_submaximal_pairing.hom_composition_pair_bound D δ q (u ∘ τ) hWitness.eq hWitness.ne]
  have hnNonneg : n746359 w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (nu_bound_of_ratio_valuation w u _ _).trans (max_le ?_ ?_)
  · apply estimate_of_no_submaximal_pairing.swapped_hom_pair_bound D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / (u (τ 1) ^ 2 * u (τ 2) ^ 2) * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_mul, map_pow, map_pow, htLower, hSq]
    calc w (u 0) / (n746359 w u ^ 2 * n746359 w u ^ 2) * w _ ≤
          w (u 0) / (n746359 w u ^ 2 * n746359 w u ^ 2) * (w 2 * (n746359 w u * blockTripleExpression D w δ u) ^ 2) :=
          mul_le_mul_right hR _
      _ = _ := by
        rw [mul_pow]
        field_simp
  · apply estimate_of_no_submaximal_pairing.swapped_hom_auxiliary_bound D w δ u hu.ne hu2 hu3 (τ 3) (τ 2) (Or.inr hCube2) hSq
    show w (2 * logDeriv2 D (u (τ 0) / u (τ 3)) * logDeriv2 D (u (τ 2) / u (τ 3)) / u (τ 1)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, htLower, ← inv_div (u (τ 2)) (u (τ 3)), pairing_fix_zero_estimate,
      Valuation.map_neg, mul_assoc, mul_div_assoc]

theorem nu_bound_of_product_valuation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    nu2 w u (X + Y) ≤ max (nu2 w u X) (nu2 w u Y) := by
  have h := nu_bound_of_ratio_valuation w u X (-Y)
  rw [sub_neg_eq_add] at h
  exact h.trans (max_le_max le_rfl (nu_bound_of_scaled_valuation w u _ _ (by rw [Valuation.map_neg])))

theorem perm_fix_zero_product_cases : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    σ = 1 ∨ σ = 1 * Equiv.swap 2 3 ∨ σ = 1 * Equiv.swap 1 2 ∨
      σ = 1 * Equiv.swap 2 3 * Equiv.swap 1 2 ∨ σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 ∨
      σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 := by
  decide

theorem fin_four_ne_zero_cases : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by
  decide

theorem hom_perm_bound_of_annihilator (hA : LocalSymbolBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
    (hu1 : w (u 1) = n746359 w u) (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    nu2 w u (blockPairExpression D δ q u - blockPairExpression D δ q (u ∘ σ)) ≤ w 2 ^ 49 * max (f670928 D w u)
        (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have hPowLe : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∀ i : Fin 4, i ≠ 0 → w (u (τ i)) = n746359 w u := by
    intro τ hτ i hi
    have h0 : τ i ≠ 0 := fun h => hi (τ.injective (h.trans hτ.symm))
    rcases fin_four_ne_zero_cases _ h0 with h | h | h <;> rw [h]
    · exact hu1
    · exact hu2
    · exact hu3
  have ext : ∀ τ s : Equiv.Perm (Fin 4), τ 0 = 0 → (s = Equiv.swap 2 3 ∨ s = Equiv.swap 1 2) →
      nu2 w u (blockPairExpression D δ q u - blockPairExpression D δ q (u ∘ τ)) ≤ w 2 ^ 49 * max (f670928 D w u)
          (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 →
      nu2 w u (blockPairExpression D δ q u - blockPairExpression D δ q (u ∘ ⇑(τ * s))) ≤ w 2 ^ 49 * max (f670928 D w u)
          (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    intro τ s hτ hs hP
    have e : blockPairExpression D δ q u - blockPairExpression D δ q (u ∘ ⇑(τ * s)) =
        (blockPairExpression D δ q u - blockPairExpression D δ q (u ∘ τ)) +
          (blockPairExpression D δ q (u ∘ τ) - blockPairExpression D δ q ((u ∘ τ) ∘ s)) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
      ring
    rw [e]
    refine (nu_bound_of_product_valuation w u _ _).trans (max_le hP ?_)
    rcases hs with rfl | rfl
    · exact hom_pair_bound_of_annihilator hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (Or.inr (hPowLe τ hτ 1 (by decide))) (hPowLe τ hτ 2 (by decide)) (hPowLe τ hτ 3 (by decide))
    · exact hom_auxiliary_bound_of_annihilator hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (hPowLe τ hτ 1 (by decide)) (hPowLe τ hτ 2 (by decide)) (hPowLe τ hτ 3 (by decide))
  have hMulBound6 : nu2 w u (blockPairExpression D δ q u - blockPairExpression D δ q (u ∘ ⇑(1 : Equiv.Perm (Fin 4)))) ≤
      w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
    rw [e1, sub_self, nu_zero2]
    exact zero_le
  have A1 := ext 1 (Equiv.swap 2 3) rfl (Or.inl rfl) hMulBound6
  have A2 := ext 1 (Equiv.swap 1 2) rfl (Or.inr rfl) hMulBound6
  have hHost := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) A1
  have hFamily7 := ext _ (Equiv.swap 2 3) (by decide) (Or.inl rfl) A2
  have hFamilyBound2 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) hFamily7
  rcases perm_fix_zero_product_cases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hMulBound6
  · exact A1
  · exact A2
  · exact hHost
  · exact hFamily7
  · exact hFamilyBound2

theorem estimate_of_no_submaximal_pairing : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q =>
    ¬ HasSubmaximalPairing D w u → w (u 0) < n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → IsAdmissibleAuxiliaryValue D w δ q u E → IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E' →
      nu2 w u (E - E') ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘
          Equiv.swap 0 k)) ^ 14 := by
  refine reduction_by_submaximal_pairing ?_ ?_
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h2u huBound6
    exact hom_pair_bound_of_annihilator hA D u hu w δ q h2 hap hfr h2u huBound6 1 rfl (Or.inl rfl) h2u huBound6
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ hExpLog3 h2u huBound6 σ hσ
    exact hom_perm_bound_of_annihilator hA D u hu w δ q h2 hap hfr hExpLog3 h2u huBound6 σ hσ

theorem valuation_list_sum_le {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) :
    ∀ (l : List F), (∀ y ∈ l, w y ≤ B) → w l.sum ≤ B
  | [], _ => by rw [List.sum_nil, Valuation.map_zero]; exact zero_le
  | y :: l, h => by
    rw [List.sum_cons]
    exact (Valuation.map_add w _ _).trans (max_le (h y (by simp))
      (valuation_list_sum_le w B l fun z hz => h z (by simp [hz])))

theorem valuation_list_sum_bound_of_eq {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) {x : F}
    (l : List F) (hx : x = l.sum) (h : ∀ y ∈ l, w y ≤ B) : w x ≤ B := by
  rw [hx]
  exact valuation_list_sum_le w B l h

theorem char_zero_coefficient_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : (algebraMap K F) 2 = 2 := map_ofNat _ 2
  rw [← h]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem approximation_list_term_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simpa using h

theorem approximation_linear_term_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one, Nat.cast_ofNat] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem approximation_quadratic_term_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, Valuation.map_one, Valuation.map_neg, max_self, mul_one,
    Nat.cast_ofNat, approximation_list_term_bound w δ hap] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub w _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (approximation_linear_term_bound w δ hap))

theorem fine_auxiliary_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hhNonneg2 : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem fine_auxiliary_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem fine_auxiliary_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (b / a) = -logDeriv2 D (a / b) := by
  have h := fine_auxiliary_expansion D (div_ne_zero hb ha) (div_ne_zero ha hb)
  rw [show b / a * (a / b) = 1 by field_simp] at h
  have h1 : logDeriv2 D (1 : F) = 0 := by simp [logDeriv2]
  rw [h1] at h
  linear_combination -h

theorem fine_auxiliary_product_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : halfSymbol D δ g h = -halfSymbol D δ h g := by
  unfold halfSymbol symbol
  ring

theorem fine_auxiliary_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : halfSymbol D δ g g = 0 := by
  unfold halfSymbol symbol
  ring

theorem fine_auxiliary_linear_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (hhNonneg2 : h ≠ 0) (h2 : (2 : F) ≠ 0) :
    halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (2 * (g * g')) * logDeriv2 D h := by
  unfold halfSymbol symbol logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem fine_auxiliary_quadratic_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (hhNonneg2 : h ≠ 0) :
    w (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) ≤ w (logDeriv2 D h) := by
  rw [fine_auxiliary_linear_bound D δ hg hg' hhNonneg2 h2, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  have hm := hap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have hw : w 2 * w (g * g') ≠ 0 := by
    rw [← Valuation.map_mul]
    exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h2 (mul_ne_zero hg hg'))
  have hle : w (δ (g * g') - g * δ g' - g' * δ g) / (w 2 * w (g * g')) ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul, Valuation.map_mul]
    exact hm
  calc _ ≤ 1 * w (logDeriv2 D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem fine_auxiliary_remainder_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) {c h : F}
    (hc : w c = 1) (hDAux2 : D c = 0) (hδ : w (δ c) ≤ w 2) :
    w (halfSymbol D δ c h) ≤ w (logDeriv2 D h) := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hc
    exact zero_ne_one hc
  by_cases hhNonneg2 : h = 0
  · subst hhNonneg2
    simp [halfSymbol, symbol]
  have e : halfSymbol D δ c h = δ c / (2 * c) * logDeriv2 D h := by
    unfold halfSymbol symbol logDeriv2
    rw [hDAux2, mul_zero, sub_zero]
    field_simp
  rw [e, Valuation.map_mul, Valuation.map_div, Valuation.map_mul, hc, mul_one]
  have hw : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hle : w (δ c) / w 2 ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul]
    exact hδ
  calc _ ≤ 1 * w (logDeriv2 D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem fine_auxiliary_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol
  rw [fine_auxiliary_product_identity D δ g h]
  ring

theorem fine_auxiliary_normalized_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : QuadraticCorrectionBounds w δ q) (g h : F) :
    w (quadraticSymbol D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hq : ∀ x : F, w (q x / x ^ 2) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr
      ((Valuation.ne_zero_iff w).mpr (pow_ne_zero 2 hx))), one_mul]
    simpa using hfr.bound x
  have hj : w (halfSymbol D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hBlockInv : w (logDeriv2 D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
  have hBlockH : w (logDeriv2 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
  unfold quadraticSymbol
  refine valuation_list_sum_bound_of_eq w _ [halfSymbol D δ g h ^ 2, q g / g ^ 2 * logDeriv2 D h ^ 2,
    q h / h ^ 2 * logDeriv2 D g ^ 2, logDeriv2 D g * logDeriv2 D h] (by simp only [List.sum_cons, List.sum_nil]; ring) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [Valuation.map_pow]; exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq g) (pow_le_pow_left' hBlockH 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq h) (pow_le_pow_left' hBlockInv 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, sq]; exact mul_le_mul' hBlockInv hBlockH

theorem fine_auxiliary_bound_of_annihilator (hA : LocalSymbolBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (quadraticSymbol D δ q (-a / b) (-c / b) - quadraticSymbol D δ q (-a / c) (-b / c)) ≤
      w 2 * size D w δ (-a / c) (-b / c) ^ 2 := by
  have hL := hA.2.1 K F D u hu w δ q h2 hap hfr
  have ht : (2 : F) ≠ 0 := char_zero_coefficient_bound (K := K)
  set x := -a / c with hxd
  set y := -b / c with hyStep
  set m := -c / b with hMulLe
  set Z := size D w δ x y with hDataZ
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hc
  have hy0 : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hc
  have hm0 : m ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
  have exists_retraction_not_dvd : -a / b = x * -m := by rw [hxd, hMulLe]; field_simp
  have hYM2 : y * m = 1 := by rw [hyStep, hMulLe]; field_simp
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hBlockUnitZero : logDeriv2 D (1 : F) = 0 := by simp [logDeriv2]
  have hBlockNegOneZ : logDeriv2 D (-1 : F) = 0 := by rw [fine_auxiliary_sum_identity, hBlockUnitZero]
  have hBlockM : logDeriv2 D m = -logDeriv2 D y := by
    have h := fine_auxiliary_expansion D hy0 hm0
    rw [hYM2, hBlockUnitZero] at h
    linear_combination -h
  have hxBound6 : w (logDeriv2 D x) ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have hyBound : w (logDeriv2 D y) ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have hom : w (logDeriv2 D m) ≤ Z := by rw [hBlockM, Valuation.map_neg]; exact hyBound
  have hBlockNegM : w (logDeriv2 D (-m)) ≤ Z := by rw [fine_auxiliary_sum_identity]; exact hom
  have hZero : w (0 : F) ≤ Z := by rw [Valuation.map_zero]; exact zero_le
  have hDeltaXY : w (halfSymbol D δ x y) ≤ Z := le_max_left _ _
  have hDeltaYX : w (halfSymbol D δ y x) ≤ Z := by
    rw [fine_auxiliary_product_identity, Valuation.map_neg]; exact hDeltaXY
  have hBasicBound : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have hDNegOne : D (-1 : F) = 0 := by rw [map_neg, hBasicBound, neg_zero]
  have hj1 : ∀ h : F, w (halfSymbol D δ 1 h) ≤ w (logDeriv2 D h) := fun h =>
    fine_auxiliary_remainder_bound D w δ ht (Valuation.map_one w) hBasicBound (approximation_linear_term_bound w δ hap)
  have hNegOneBound : ∀ h : F, w (halfSymbol D δ (-1) h) ≤ w (logDeriv2 D h) := fun h =>
    fine_auxiliary_remainder_bound D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) hDNegOne
      (approximation_quadratic_term_bound w δ hap)
  have hDeltaNegM : w (halfSymbol D δ (-m) m) ≤ Z := by
    have h := fine_auxiliary_quadratic_bound D w δ hap ht hn1 hm0 hm0
    rw [neg_one_mul, fine_auxiliary_ratio_identity, sub_zero] at h
    have e : halfSymbol D δ (-m) m = (halfSymbol D δ (-m) m - halfSymbol D δ (-1) m) + halfSymbol D δ (-1) m := by ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le (h.trans hom) ((hNegOneBound m).trans hom))
  have hDeltaXM : w (halfSymbol D δ x m) ≤ Z := by
    have h := fine_auxiliary_quadratic_bound D w δ hap ht hy0 hm0 hx0
    rw [hYM2] at h
    rw [fine_auxiliary_product_identity, Valuation.map_neg]
    have e : halfSymbol D δ m x = halfSymbol D δ 1 x - halfSymbol D δ y x - (halfSymbol D δ 1 x - halfSymbol D δ y x -
        halfSymbol D δ m x) := by
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ((hj1 x).trans hxBound6) hDeltaYX)) (h.trans hxBound6))
  have hs : ∀ {g h : F}, w (halfSymbol D δ g h) ≤ Z → w (logDeriv2 D g) ≤ Z → w (logDeriv2 D h) ≤ Z →
      size D w δ g h ≤ Z := fun h1 h2 h3 => max_le h1 (max_le h2 h3)
  have hsq : ∀ s t : Γ, s ≤ Z → t ≤ Z → w 2 * max s t ^ 2 ≤ w 2 * Z ^ 2 := fun s t hs ht =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le hs ht) 2)
  have hSqrtLe2 : ∀ s : Γ, s ≤ Z → w 2 * s ^ 2 ≤ w 2 * Z ^ 2 := fun s hs =>
    mul_le_mul' le_rfl (pow_le_pow_left' hs 2)
  have hSizeXM : size D w δ x m ≤ Z := hs hDeltaXM hxBound6 hom
  have hSizeNegM : size D w δ (-m) m ≤ Z := hs hDeltaNegM hBlockNegM hom
  have hSizeNegOne : size D w δ (-1) m ≤ Z := hs ((hNegOneBound m).trans hom) (by rw [hBlockNegOneZ]; exact hZero) hom
  have hSizeMM : size D w δ m m ≤ Z := hs (by rw [fine_auxiliary_ratio_identity]; exact hZero) hom hom
  have hSizeYX : size D w δ y x ≤ Z := hs hDeltaYX hyBound hxBound6
  have hSizeMX : size D w δ m x ≤ Z := hs (by rw [fine_auxiliary_product_identity, Valuation.map_neg]; exact hDeltaXM)
    hom hxBound6
  have hSizeOneX : size D w δ 1 x ≤ Z := hs ((hj1 x).trans hxBound6) (by rw [hBlockUnitZero]; exact hZero) hxBound6
  have p1 := (hL x m (-m) hx0 hm0 (neg_ne_zero.mpr hm0)).1
  have p2 := (hL (-1) m m hn1 hm0 hm0).1
  have hStep16 := (hL x m x hx0 hm0 hx0).2.1
  have hSucc := (hL x m x hx0 hm0 hx0).2.2.1
  have hScaledG := (hL y x m hy0 hx0 hm0).1
  have hLarge := (hL 1 x 1 one_ne_zero hx0 one_ne_zero).1
  rw [neg_one_mul] at p2
  rw [hYM2] at hScaledG
  rw [one_mul] at hLarge
  have hxm := fine_auxiliary_sum_bound D δ q x m
  have hyx := fine_auxiliary_sum_bound D δ q y x
  have hWeightAux4 : w (2 : F) ≤ w 2 := le_rfl
  rw [exists_retraction_not_dvd]
  refine valuation_list_sum_bound_of_eq w _
    [quadraticSymbol D δ q (x * -m) m - quadraticSymbol D δ q x m - quadraticSymbol D δ q (-m) m,
     quadraticSymbol D δ q (-m) m - quadraticSymbol D δ q (-1) m - quadraticSymbol D δ q m m,
     quadraticSymbol D δ q (-1) m - logDeriv2 D m ^ 2, quadraticSymbol D δ q m m - logDeriv2 D m ^ 2, 2 * logDeriv2 D m ^ 2,
     -(quadraticSymbol D δ q 1 x - quadraticSymbol D δ q y x - quadraticSymbol D δ q m x),
     -(quadraticSymbol D δ q 1 x - quadraticSymbol D δ q 1 x - quadraticSymbol D δ q 1 x), -(2 * quadraticSymbol D δ q x y)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination hxm - hyx) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p1.trans (hsq _ _ hSizeXM hSizeNegM)
  · exact p2.trans (hsq _ _ hSizeNegOne hSizeMM)
  · exact hStep16.trans (hSqrtLe2 _ hom)
  · exact hSucc.trans (hSqrtLe2 _ hom)
  · rw [Valuation.map_mul, Valuation.map_pow]; exact hSqrtLe2 _ hom
  · rw [Valuation.map_neg]; exact hScaledG.trans (hsq _ _ hSizeYX hSizeMX)
  · rw [Valuation.map_neg]; exact hLarge.trans (hsq _ _ hSizeOneX hSizeOneX)
  · rw [Valuation.map_neg, Valuation.map_mul]
    exact mul_le_mul' le_rfl (fine_auxiliary_normalized_bound D w δ q hfr x y)

theorem fine_block_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (ht : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hhNonneg2 : h ≠ 0) :
    w (halfSymbol D δ ((-1) * g) ((-1) * h)) ≤ max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h))) := by
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hNormStep : (-1) * h ≠ 0 := mul_ne_zero hn1 hhNonneg2
  have hBasicBound : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have hDNegOne : D (-1 : F) = 0 := by rw [map_neg, hBasicBound, neg_zero]
  have hNegOneBound : ∀ k : F, w (halfSymbol D δ (-1) k) ≤ w (logDeriv2 D k) := fun k =>
    fine_auxiliary_remainder_bound D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) hDNegOne
      (approximation_quadratic_term_bound w δ hap)
  have hBlockNegMul : logDeriv2 D ((-1) * h) = logDeriv2 D h := by rw [neg_one_mul, fine_auxiliary_sum_identity]
  have e1 := fine_auxiliary_quadratic_bound D w δ hap ht hn1 hg hNormStep
  have e2 := fine_auxiliary_quadratic_bound D w δ hap ht hn1 hhNonneg2 hg
  rw [hBlockNegMul] at e1
  set M := max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h)))
  have hBlockInv : w (logDeriv2 D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hBlockH : w (logDeriv2 D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hj : w (halfSymbol D δ g h) ≤ M := le_max_left _ _
  have a1 := fine_auxiliary_product_identity D δ g ((-1) * h)
  have a2 := fine_auxiliary_product_identity D δ h g
  refine valuation_list_sum_bound_of_eq w M
    [halfSymbol D δ ((-1) * g) ((-1) * h) - halfSymbol D δ (-1) ((-1) * h) - halfSymbol D δ g ((-1) * h),
     halfSymbol D δ (-1) ((-1) * h),
     -(halfSymbol D δ ((-1) * h) g - halfSymbol D δ (-1) g - halfSymbol D δ h g), -halfSymbol D δ (-1) g, halfSymbol D δ g h]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  · exact e1.trans hBlockH
  · exact (hNegOneBound _).trans (by rw [hBlockNegMul]; exact hBlockH)
  · rw [Valuation.map_neg]; exact e2.trans hBlockInv
  · rw [Valuation.map_neg]; exact (hNegOneBound g).trans hBlockInv
  · exact hj

theorem fine_block_triple_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (ht : (2 : F) ≠ 0) {g h k : F} (hg : g ≠ 0) (hhNonneg2 : h ≠ 0) (hk : k ≠ 0) (hgk : g * k = 1) :
    w (halfSymbol D δ g h) ≤ max (w (halfSymbol D δ k (h * k))) (max (w (logDeriv2 D g)) (w (logDeriv2 D h))) := by
  have hBasicBound : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have hBlockUnitZero : logDeriv2 D (1 : F) = 0 := by simp [logDeriv2]
  have hBlockK : logDeriv2 D k = -logDeriv2 D g := by
    have h := fine_auxiliary_expansion D hg hk
    rw [hgk, hBlockUnitZero] at h
    linear_combination -h
  have e1 := fine_auxiliary_quadratic_bound D w δ hap ht hhNonneg2 hk hk
  have e2 := fine_auxiliary_quadratic_bound D w δ hap ht hg hk hhNonneg2
  rw [fine_auxiliary_ratio_identity, sub_zero] at e1
  rw [hgk] at e2
  have hj1 : w (halfSymbol D δ 1 h) ≤ w (logDeriv2 D h) :=
    fine_auxiliary_remainder_bound D w δ ht (Valuation.map_one w) hBasicBound (approximation_linear_term_bound w δ hap)
  set M := max (w (halfSymbol D δ k (h * k))) (max (w (logDeriv2 D g)) (w (logDeriv2 D h)))
  have hBlockInv : w (logDeriv2 D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hBlockH : w (logDeriv2 D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hValid : w (logDeriv2 D k) ≤ M := by rw [hBlockK, Valuation.map_neg]; exact hBlockInv
  have a1 := fine_auxiliary_product_identity D δ k (h * k)
  have a2 := fine_auxiliary_product_identity D δ k h
  refine valuation_list_sum_bound_of_eq w M
    [halfSymbol D δ 1 h, -(halfSymbol D δ 1 h - halfSymbol D δ g h - halfSymbol D δ k h),
     -(halfSymbol D δ (h * k) k - halfSymbol D δ h k), -halfSymbol D δ k (h * k)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  · exact hj1.trans hBlockH
  · rw [Valuation.map_neg]; exact e2.trans hBlockH
  · rw [Valuation.map_neg]; exact e1.trans hValid
  · rw [Valuation.map_neg]; exact le_max_left _ _

theorem fine_block_error_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) :
    size D w δ g h = size D w δ h g := by
  unfold size
  rw [fine_auxiliary_product_identity D δ g h, Valuation.map_neg, max_comm (w (logDeriv2 D g))]

theorem fine_block_scale_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ k, u k ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [fine_auxiliary_difference_identity D (hNonzero i) (hNonzero j), Odd.neg_pow (by decide : Odd 7), mul_neg,
    Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem fine_block_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hNonzero : ∀ k, v k ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h : LocalConfiguration D w (v ∘ Equiv.swap 2 3)) : LocalConfiguration D w v := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e3 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  rw [e0, e1] at h2 h3
  rw [e3] at h3
  refine ⟨?_, h2, ?_⟩
  · have hn : o153732 D w (v ∘ Equiv.swap 2 3) = o153732 D w v := by
      unfold ArithmeticCore.DiophantineExamples.o153732
      rw [pp_comp_perm3, pp_comp_perm3]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        fine_block_scale_estimate D w v hNonzero 3 2]
    rw [← hn, ← pair_max_comp_perm4 D w v (Equiv.swap 2 3)]
    exact h1
  · have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
    rw [e, Valuation.map_neg] at h3 ⊢
    by_contra hc
    have hValNe23 : w (v 2) ≠ w (v 3) := by
      intro h23
      rw [← h23] at hc
      exact hc h3
    rw [Valuation.map_add_of_distinct_val w hValNe23] at h3
    exact absurd (le_max_left _ _) (not_le.mpr h3)

theorem max_three_seventh_le {a b c Z : Γ} (ha : a ^ 7 ≤ Z) (hb : b ^ 7 ≤ Z) (hc : c ^ 7 ≤ Z) :
    max a (max b c) ^ 7 ≤ Z := by
  have hmono : ∀ x y : Γ, x ^ 7 ≤ Z → y ^ 7 ≤ Z → max x y ^ 7 ≤ Z := fun x y hx hy => by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  exact hmono _ _ ha (hmono _ _ hb hc)

theorem fine_block_seventh_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (hNonzero : ∀ k, v k ≠ 0) (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h0 : w (v 0) = n746359 w v)
    (hN : ¬ LocalConfiguration D w v) (hn : o153732 D w v < f670928 D w v) :
    max (f670928 D w v * o153732 D w v) (max ((pairMaxRatio w v * f670928 D w v) ^ 2) (normalizedRankWeight D w δ v ^ 2)) ^ 7 ≤
      localValuationBound D w δ v ∧ w (v 2) ≤ pairMaxRatio w v * n746359 w v ∧ w (v 3) ≤ pairMaxRatio w v * n746359 w v := by
  set N := n746359 w v with hNBound2
  set M := max (w (v 2)) (w (v 3)) with hMAux4
  have hw : ∀ k, w (v k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hNonzero k)
  have hNBound : N ≠ 0 := by rw [← h0]; exact hw 0
  have hM : M ≤ N := max_le (valuation_le_coord_max2 w v 2) (valuation_le_coord_max2 w v 3)
  have hmax : max (w (v 0)) (w (v 1)) = N := by rw [h0]; exact max_eq_left (valuation_le_coord_max2 w v 1)
  have hFourK : pairMaxRatio w v = M / N := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [hmax, min_eq_right hM]
  have hDegMul2 : pairMaxRatio w v * N = M := by rw [hFourK]; exact div_mul_cancel₀ M hNBound
  have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
  have hAdapted5 : w (v 0 + v 1) = M := by
    apply le_antisymm
    · rw [e, Valuation.map_neg]; exact Valuation.map_add w _ _
    by_contra hlt
    push Not at hlt
    apply hN
    have hAuxBound15 : w (v 0 + v 1) < w (v 0) := by rw [h0]; exact lt_of_lt_of_le hlt hM
    have h1 : w (v 0 + v 1) < w (v 1) := by
      have hNz2 : w (v 0) ≤ max (w (v 0 + v 1)) (w (v 1)) := by
        have := Valuation.map_sub w (v 0 + v 1) (v 1)
        rwa [add_sub_cancel_right] at this
      rcases le_max_iff.mp hNz2 with h | h
      · exact absurd h (not_le.mpr hAuxBound15)
      · exact lt_of_lt_of_le hAuxBound15 h
    refine ⟨hn, h1, ?_⟩
    by_contra h3
    push Not at h3
    have h32 : w (v 3) < w (v 2) := by
      have hThirdVal : w (v 3) < M := lt_of_le_of_lt h3 hlt
      rcases le_total (w (v 2)) (w (v 3)) with h | h
      · rw [hMAux4, max_eq_right h] at hThirdVal; exact absurd hThirdVal (lt_irrefl _)
      · exact lt_of_le_of_ne h (fun h' => by rw [hMAux4, h', max_self] at hThirdVal; exact lt_irrefl _ hThirdVal)
    have hValAdd3 : w (v 2 + v 3) = M := by
      rw [Valuation.map_add_of_distinct_val w (ne_of_gt h32)]
    rw [e, Valuation.map_neg, hValAdd3] at hlt
    exact lt_irrefl _ hlt
  have hMBound : M ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 2)) (le_max_left _ _))
  have hDegScaleNe : pairMaxRatio w v ≠ 0 := by
    intro h
    rw [h, zero_mul] at hDegMul2
    exact hMBound hDegMul2.symm
  have hjs : symbolOrMinorSize D w δ v = normalizedRankWeight D w δ v := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_neg hN, if_pos h0]
  refine ⟨max_three_seventh_le ?_ ?_ ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · have htLower : ((w (v 0 + v 1) / N) ^ 7 * f670928 D w v ^ 2 / pairMaxRatio w v ^ 5) ^ 7 =
        ((pairMaxRatio w v * f670928 D w v) ^ 2) ^ 7 := by
      congr 1
      rw [hAdapted5, ← hFourK, mul_pow, show pairMaxRatio w v ^ 7 = pairMaxRatio w v ^ 5 * pairMaxRatio w v ^ 2 by rw [← pow_add],
        mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 5 hDegScaleNe)]
    rw [← htLower]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [← pow_mul, ← hjs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [hDegMul2]; exact le_max_left _ _
  · rw [hDegMul2]; exact le_max_right _ _

theorem sq_product_normalize_eighth (N p : Γ) : (N * N) ^ 2 * (p * N ^ 2) ^ 2 = p ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem scaled_sq_product_normalize_eighth (N s e : Γ) :
    (N * (s * N)) ^ 2 * (e * N ^ 2) ^ 2 = (s * e) ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem fine_product_eighth_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b c d : Fin 4)
    (hP : ∏ i, v i = v c * v d * (v a * v b)) (hNBound : n746359 w v ≠ 0) :
    w (∏ i, v i) ^ 2 * w (logDeriv2 D (v a / v b)) ^ 14 =
      (w (v c) * w (v d)) ^ 2 * (pp D w v a b * n746359 w v ^ 2) ^ 2 := by
  have hpp : pp D w v a b * n746359 w v ^ 2 = w (v a * v b * logDeriv2 D (v a / v b) ^ 7) := by
    unfold ArithmeticCore.DiophantineExamples.pp
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)
  have e : (∏ i, v i) ^ 2 * logDeriv2 D (v a / v b) ^ 14 =
      (v c * v d) ^ 2 * (v a * v b * logDeriv2 D (v a / v b) ^ 7) ^ 2 := by
    rw [hP]; ring
  rw [hpp, ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_pow,
    ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_mul, e]

theorem fine_scaled_product_eighth_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (hNonzero : ∀ k, v k ≠ 0) (h2 : w (v 2) ≤ pairMaxRatio w v * n746359 w v) (h3 : w (v 3) ≤ pairMaxRatio w v * n746359 w v) :
    w (∏ i, v i) ^ 2 * max (w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3))) (max (w (logDeriv2 D (v 1 / v 2)))
      (max (w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 2 / v 3))))) ^ 14 ≤
      max (f670928 D w v * o153732 D w v) (max ((pairMaxRatio w v * f670928 D w v) ^ 2)
          (normalizedRankWeight D w δ v ^ 2)) * n746359 w v ^ 8 := by
  set N := n746359 w v with hNBound2
  set T := max (f670928 D w v * o153732 D w v) (max ((pairMaxRatio w v * f670928 D w v) ^ 2) (normalizedRankWeight D w δ v ^ 2))
  have hNBound : N ≠ 0 := by
    intro h
    have := valuation_le_coord_max2 w v 0
    rw [← hNBound2, h, le_zero_iff, Valuation.zero_iff] at this
    exact hNonzero 0 this
  have hV5 : ∀ k, w (v k) ≤ N := fun k => valuation_le_coord_max2 w v k
  have hep : ∀ a b, pp D w v a b ≤ f670928 D w v := fun a b => by
    unfold ArithmeticCore.DiophantineExamples.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  have hT1 : f670928 D w v * o153732 D w v ≤ T := le_max_left _ _
  have hUpperBound : (pairMaxRatio w v * f670928 D w v) ^ 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTCube : normalizedRankWeight D w δ v ^ 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hP := Fin.prod_univ_four v
  have hIndexJ : w (∏ i, v i) ^ 2 * w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    have hjk : normalizedRankWeight D w δ v * N ^ 4 = w ((∏ i, v i) * halfSymbol D δ (v 1 / v 3) (v 2 / v 3) ^ 7) := by
      unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight
      exact div_mul_cancel₀ _ (pow_ne_zero 4 hNBound)
    have e : w (∏ i, v i) ^ 2 * w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 =
        normalizedRankWeight D w δ v ^ 2 * N ^ 8 := by
      rw [show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul], ← mul_pow, hjk, Valuation.map_mul,
        Valuation.map_pow, mul_pow, ← pow_mul]
    rw [e]
    exact mul_le_mul' hTCube le_rfl
  have hBound23_2 : w (∏ i, v i) ^ 2 * w (logDeriv2 D (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [fine_product_eighth_bound D w v 2 3 0 1 (by rw [hP]; ring) hNBound]
    have hnn : pp D w v 2 3 ≤ o153732 D w v := le_max_right _ _
    calc _ ≤ (N * N) ^ 2 * (pp D w v 2 3 * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (hV5 0) (hV5 1)) 2) le_rfl
      _ = pp D w v 2 3 ^ 2 * N ^ 8 := sq_product_normalize_eighth N _
      _ ≤ T * N ^ 8 := mul_le_mul' ((sq (pp D w v 2 3)).le.trans
          ((mul_le_mul' (hep 2 3) hnn).trans hT1)) le_rfl
  have hBound13_3 : w (∏ i, v i) ^ 2 * w (logDeriv2 D (v 1 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [fine_product_eighth_bound D w v 1 3 0 2 (by rw [hP]; ring) hNBound]
    calc _ ≤ (N * (pairMaxRatio w v * N)) ^ 2 * (f670928 D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (hV5 0) h2) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 3) le_rfl) 2)
      _ = (pairMaxRatio w v * f670928 D w v) ^ 2 * N ^ 8 := scaled_sq_product_normalize_eighth N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' hUpperBound le_rfl
  have hBound12_2 : w (∏ i, v i) ^ 2 * w (logDeriv2 D (v 1 / v 2)) ^ 14 ≤ T * N ^ 8 := by
    rw [fine_product_eighth_bound D w v 1 2 0 3 (by rw [hP]; ring) hNBound]
    calc _ ≤ (N * (pairMaxRatio w v * N)) ^ 2 * (f670928 D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (hV5 0) h3) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 2) le_rfl) 2)
      _ = (pairMaxRatio w v * f670928 D w v) ^ 2 * N ^ 8 := scaled_sq_product_normalize_eighth N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' hUpperBound le_rfl
  rcases max_choice (w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 2 / v 3))) with h | h <;> rw [h] <;>
    rcases max_choice (w (logDeriv2 D (v 1 / v 2))) _ with h' | h' <;> rw [h'] <;>
    rcases max_choice (w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3))) _ with h'' | h'' <;> rw [h''] <;>
    assumption

theorem coordinate_scaled_product_estimate {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (d : F)
    {Z AlgebraicIntegers T R : Γ} (hNBound : n746359 w u ≠ 0) (h0 : w (u 0) = n746359 w u) (hd : w d ≤ w 2 * Z ^ 2)
    (hDataZ : Z ≤ AlgebraicIntegers) (hG : w (∏ i, u i) ^ 2 * AlgebraicIntegers ^ 14 ≤ T * n746359 w u ^ 8) (hT : T ^ 7 ≤ R) :
    nu2 w u (d / u 0) ≤ w 2 ^ 49 * R := by
  have e : (∏ i, u i) ^ 2 * (d / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * d ^ 7 / u 0 ^ 8 := by ring
  unfold ArithmeticCore.DiophantineExamples.nu2
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, h0]
  have hX : w (∏ i, u i) ^ 2 * w d ^ 7 / n746359 w u ^ 8 ≤ w 2 ^ 7 * T := by
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 hNBound))]
    calc w (∏ i, u i) ^ 2 * w d ^ 7 ≤ w (∏ i, u i) ^ 2 * (w 2 * AlgebraicIntegers ^ 2) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left'
            (hd.trans (mul_le_mul' le_rfl (pow_le_pow_left' hDataZ 2))) 7)
      _ = w 2 ^ 7 * (w (∏ i, u i) ^ 2 * AlgebraicIntegers ^ 14) := by
          simp only [mul_pow, ← pow_mul, Nat.reduceMul]; exact mul_left_comm _ _ _
      _ ≤ w 2 ^ 7 * (T * n746359 w u ^ 8) := mul_le_mul' le_rfl hG
      _ = w 2 ^ 7 * T * n746359 w u ^ 8 := (mul_assoc _ _ _).symm
  calc (w (∏ i, u i) ^ 2 * w d ^ 7 / n746359 w u ^ 8) ^ 7 ≤ (w 2 ^ 7 * T) ^ 7 := pow_le_pow_left' hX 7
    _ = w 2 ^ 49 * T ^ 7 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    _ ≤ w 2 ^ 49 * R := mul_le_mul' le_rfl hT

theorem fine_coordinate_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (ht : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    size D w δ (-a / c) (-b / c) ≤
      max (w (halfSymbol D δ (a / c) (b / c))) (max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c)))) := by
  have hFactorEq2 : -a / c = (-1) * (a / c) := by ring
  have hIdentity5 : -b / c = (-1) * (b / c) := by ring
  unfold size
  rw [hFactorEq2, hIdentity5, neg_one_mul, neg_one_mul, fine_auxiliary_sum_identity, fine_auxiliary_sum_identity, ← neg_one_mul,
    ← neg_one_mul (b / c)]
  exact max_le (fine_block_pair_estimate D w δ hap ht (div_ne_zero ha hc) (div_ne_zero hb hc))
    (max_le_max (le_refl _) (le_refl _) |>.trans (le_max_right _ _))

theorem fine_coordinate_auxiliary_estimate : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q =>
    ∀ i, o153732 D w (permutePairing i u) < f670928 D w u →
    (∀ j, ¬ LocalConfiguration D w (permutePairing j u)) → w (u 0) = n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → IsAdmissibleAuxiliaryValue D w δ q u E → IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E' →
      nu2 w u (E - E') ≤ w 2 ^ 49 * localValuationBound D w δ (permutePairing i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE hEPrime
  have ht : (2 : F) ≠ 0 := char_zero_coefficient_bound (K := K)
  have hNonzero : ∀ k, u k ≠ 0 := hu.ne
  have hNBound : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  have hENonneg : E = auxiliaryExpression D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd (by rw [fine_coordinates_zero]; exact hN) (hnn 0)
    · exact h
    · exact absurd h0 (ne_of_lt h)
  have hcases : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ = 1 ∨ τ = Equiv.swap 2 3 ∨
      τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 2 3 ∨ τ = Equiv.swap 1 3 ∨
      τ = Equiv.swap 1 3 * Equiv.swap 2 3 := by decide
  have hEvalAux4 : ∀ τ : Equiv.Perm (Fin 4),
      (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    intro τ
    have := (matched_basic_comp_perm7 D u hu τ).eq
    rwa [Fin.sum_univ_four] at this
  have hPermNe : ∀ τ : Equiv.Perm (Fin 4), ∀ k, (u ∘ τ) k ≠ 0 := fun τ k => hNonzero (τ k)
  have t1 : permutePairing 1 u = u ∘ Equiv.swap 1 2 := rfl
  have t2 : permutePairing 2 u = u ∘ Equiv.swap 1 3 := rfl
  have hSigmaAux3 : ¬ LocalConfiguration D w (u ∘ σ) := by
    have hSwap : ∀ τ : Equiv.Perm (Fin 4), ¬ LocalConfiguration D w (u ∘ τ) →
        ¬ LocalConfiguration D w (u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) := by
      intro τ h hN
      have e : u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = (u ∘ τ) ∘ Equiv.swap 2 3 := rfl
      rw [e] at hN
      exact h (fine_block_max_estimate D w (u ∘ τ) (hPermNe τ) (hEvalAux4 τ) hN)
    have n0 : ¬ LocalConfiguration D w (u ∘ (1 : Equiv.Perm (Fin 4))) := by
      have := hnn 0
      rwa [fine_coordinates_zero] at this
    have n1 : ¬ LocalConfiguration D w (u ∘ Equiv.swap 1 2) := by rw [← t1]; exact hnn 1
    have hFirstBound4 : ¬ LocalConfiguration D w (u ∘ Equiv.swap 1 3) := by rw [← t2]; exact hnn 2
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · have := hSwap 1 n0
      rwa [one_mul] at this
    · exact n1
    · exact hSwap _ n1
    · exact hFirstBound4
    · exact hSwap _ hFirstBound4
  have hPermFix : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have hEDef9 : E' = auxiliaryExpression D δ q (u ∘ σ) / u 0 := by
    rcases hEPrime with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd hN hSigmaAux3
    · rw [h, hPermFix]
    · rw [hPermFix, coord_max_comp_perm6] at h
      exact absurd h0 (ne_of_lt h)
  have hBOne : w (quadraticSymbol D δ q (-u 1 / u 3) (-u 2 / u 3) - quadraticSymbol D δ q (-u 1 / u 2) (-u 3 / u 2)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact fine_auxiliary_bound_of_annihilator hA D u hu w δ q h2 hap hfr (hNonzero 1) (hNonzero 2) (hNonzero 3)
  have hMonoParams : w (quadraticSymbol D δ q (-u 1 / u 3) (-u 2 / u 3) - quadraticSymbol D δ q (-u 2 / u 1) (-u 3 / u 1)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap, fine_auxiliary_sum_bound D δ q (-u 1 / u 3),
      fine_block_error_estimate D w δ (-u 1 / u 3)]
    exact fine_auxiliary_bound_of_annihilator hA D u hu w δ q h2 hap hfr (hNonzero 2) (hNonzero 1) (hNonzero 3)
  have hZeroTerm : w (0 : F) ≤ w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_zero]; exact zero_le
  have hdiff : w (auxiliaryExpression D δ q u - auxiliaryExpression D δ q (u ∘ σ)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    have hEvalEq6 : ∀ τ : Equiv.Perm (Fin 4), auxiliaryExpression D δ q (u ∘ τ) =
        quadraticSymbol D δ q (-u (τ 1) / u (τ 3)) (-u (τ 2) / u (τ 3)) := fun τ => rfl
    have huAux6 : auxiliaryExpression D δ q u = quadraticSymbol D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
    rw [hEvalEq6 σ, huAux6]
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Equiv.Perm.one_apply, sub_self]; exact hZeroTerm
    · rw [show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide]
      exact hBOne
    · rw [show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide,
        fine_auxiliary_sum_bound D δ q (-u 2 / u 3), sub_self]
      exact hZeroTerm
    · rw [show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide]
      exact hMonoParams
    · rw [show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
        fine_auxiliary_sum_bound D δ q (-u 3 / u 1)]
      exact hMonoParams
    · rw [show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
        fine_auxiliary_sum_bound D δ q (-u 3 / u 2)]
      exact hBOne
  have hd' : E - E' = (auxiliaryExpression D δ q u - auxiliaryExpression D δ q (u ∘ σ)) / u 0 := by rw [hENonneg, hEDef9, sub_div]
  have hNz2 : (permutePairing i u) 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have hMinEq : n746359 w (permutePairing i u) = n746359 w u := coord_max_comp_perm6 w u _
  have hFEq7 : f670928 D w (permutePairing i u) = f670928 D w u := pair_max_comp_perm4 D w u _
  have hProdBound : ∏ k, (permutePairing i u) k = ∏ k, u k := Equiv.prod_comp _ u
  have hz := fine_block_seventh_bound D w δ (permutePairing i u) (hPermNe _) (hEvalAux4 _) (by rw [hNz2, hMinEq]; exact h0)
    (hnn i) (by rw [hFEq7]; exact hi)
  have hG := fine_scaled_product_eighth_bound D w δ (permutePairing i u) (hPermNe _) hz.2.1 hz.2.2
  rw [hProdBound, hMinEq] at hG
  rw [hd']
  refine coordinate_scaled_product_estimate w u _ hNBound h0 hdiff ?_ hG hz.1
  refine (fine_coordinate_product_estimate D w δ hap ht (hNonzero 1) (hNonzero 2) (hNonzero 3)).trans ?_
  have key : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases key i with rfl | rfl | rfl
  · show _ ≤ max (w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3))) (max (w (logDeriv2 D (u 1 / u 2)))
      (max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))))
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (halfSymbol D δ (u 2 / u 3) (u 1 / u 3))) (max (w (logDeriv2 D (u 2 / u 1)))
      (max (w (logDeriv2 D (u 2 / u 3))) (w (logDeriv2 D (u 1 / u 3)))))
    rw [fine_auxiliary_product_identity D δ (u 2 / u 3), Valuation.map_neg, max_comm (w (logDeriv2 D (u 2 / u 3)))]
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (halfSymbol D δ (u 3 / u 1) (u 2 / u 1))) (max (w (logDeriv2 D (u 3 / u 2)))
      (max (w (logDeriv2 D (u 3 / u 1))) (w (logDeriv2 D (u 2 / u 1)))))
    have hk : u 1 / u 3 * (u 3 / u 1) = 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), div_self (mul_ne_zero (hNonzero 1) (hNonzero 3))]
    have hhk : u 2 / u 3 * (u 3 / u 1) = u 2 / u 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), mul_div_mul_right _ _ (hNonzero 3)]
    have hj := fine_block_triple_estimate D w δ hap ht (div_ne_zero (hNonzero 1) (hNonzero 3))
      (div_ne_zero (hNonzero 2) (hNonzero 3)) (div_ne_zero (hNonzero 3) (hNonzero 1)) hk
    rw [hhk] at hj
    have first_offset_add_width_le_q_one : w (logDeriv2 D (u 1 / u 3)) = w (logDeriv2 D (u 3 / u 1)) := by
      rw [fine_auxiliary_difference_identity D (hNonzero 1) (hNonzero 3), Valuation.map_neg]
    have hBlock23Val : w (logDeriv2 D (u 2 / u 3)) ≤ max (w (logDeriv2 D (u 2 / u 1))) (w (logDeriv2 D (u 3 / u 1))) := by
      have e := fine_auxiliary_expansion D (div_ne_zero (hNonzero 2) (hNonzero 1)) (div_ne_zero (hNonzero 1) (hNonzero 3))
      rw [show u 2 / u 1 * (u 1 / u 3) = u 2 / u 3 by
        rw [div_mul_div_comm, mul_comm (u 2) (u 1), mul_div_mul_left _ _ (hNonzero 1)]] at e
      rw [e, ← first_offset_add_width_le_q_one]
      exact Valuation.map_add w _ _
    set AlgebraicIntegers := max (w (halfSymbol D δ (u 3 / u 1) (u 2 / u 1))) (max (w (logDeriv2 D (u 3 / u 2)))
      (max (w (logDeriv2 D (u 3 / u 1))) (w (logDeriv2 D (u 2 / u 1)))))
    have hIndexJ : w (halfSymbol D δ (u 3 / u 1) (u 2 / u 1)) ≤ AlgebraicIntegers := le_max_left _ _
    have h31 : w (logDeriv2 D (u 3 / u 1)) ≤ AlgebraicIntegers :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h21 : w (logDeriv2 D (u 2 / u 1)) ≤ AlgebraicIntegers :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h13 : w (logDeriv2 D (u 1 / u 3)) ≤ AlgebraicIntegers := first_offset_add_width_le_q_one ▸ h31
    have h23 : w (logDeriv2 D (u 2 / u 3)) ≤ AlgebraicIntegers := hBlock23Val.trans (max_le h21 h31)
    exact max_le (hj.trans (max_le hIndexJ (max_le h13 h23))) (max_le h13 h23)


theorem submaximal_pairing_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    logDeriv2 D (a / c) = D a / a - D c / c := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem submaximal_pairing_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (hD : D a + D b + D c + D d = 0) :
    (a + b) * logDeriv2 D (a / c) = b * logDeriv2 D (a / b) - d * logDeriv2 D (d / c) := by
  rw [submaximal_pairing_coordinate_bound D ha hc, submaximal_pairing_coordinate_bound D ha hb,
      submaximal_pairing_coordinate_bound D hd hc]
  field_simp
  linear_combination (a * c) * hD - (a * D c) * hs

theorem submaximal_pairing_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hs : a + b + c + d = 0) (hab : a + b ≠ 0) (M : Γ)
    (hM : w (a + b) = M) (haM : w a ≤ M) (hb3 : w b ≤ M) (hcM : w c ≤ M) (hShiftLe : w d ≤ M) :
    w (a * c * logDeriv2 D (a / c) ^ 7) ≤
      max (w (a * b * logDeriv2 D (a / b) ^ 7)) (w (c * d * logDeriv2 D (c / d) ^ 7)) := by
  have hD : D a + D b + D c + D d = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have auxiliaryBlockCompatibility := congrArg w (submaximal_pairing_product_bound D ha hb hc hd hs hD)
  have hMBound : 0 < M := by rw [← hM]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hab)
  have key : M * w (logDeriv2 D (a / c)) ≤ max (w b * w (logDeriv2 D (a / b))) (w d * w (logDeriv2 D (d / c))) := by
    rw [← hM, ← Valuation.map_mul, auxiliaryBlockCompatibility, ← Valuation.map_mul, ← Valuation.map_mul]
    exact Valuation.map_sub _ _ _
  have hDataZ : w (logDeriv2 D (c / d)) = w (logDeriv2 D (d / c)) := by
    rw [submaximal_pairing_coordinate_bound D hc hd, submaximal_pairing_coordinate_bound D hd hc, ← Valuation.map_neg]
    congr 1
    ring
  have e : ∀ x y z : F, w (x * y * z ^ 7) = w x * w y * w z ^ 7 := fun x y z => by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  rw [e, e, e, hDataZ]
  refine le_of_mul_le_mul_right (a := M ^ 7) ?_ (pow_pos hMBound 7)
  rcases le_max_iff.1 key with h | h
  · calc w a * w c * w (logDeriv2 D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (logDeriv2 D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w b * w (logDeriv2 D (a / b))) ^ 7 := by gcongr
      _ = w a * w b * w (logDeriv2 D (a / b)) ^ 7 * (w c * w b ^ 6) := by
            rw [mul_pow, pow_succ' (w b) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w b * w (logDeriv2 D (a / b)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (logDeriv2 D (a / b)) ^ 7) (w c * w d * w (logDeriv2 D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_left _ _
  · calc w a * w c * w (logDeriv2 D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (logDeriv2 D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w d * w (logDeriv2 D (d / c))) ^ 7 := by gcongr
      _ = w c * w d * w (logDeriv2 D (d / c)) ^ 7 * (w a * w d ^ 6) := by
            rw [mul_pow, pow_succ' (w d) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w c * w d * w (logDeriv2 D (d / c)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (logDeriv2 D (a / b)) ^ 7) (w c * w d * w (logDeriv2 D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_right _ _

theorem submaximal_pairing_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (b * a * logDeriv2 D (b / a) ^ 7) = w (a * b * logDeriv2 D (a / b) ^ 7) := by
  have h : b * a * logDeriv2 D (b / a) ^ 7 = -(a * b * logDeriv2 D (a / b) ^ 7) := by
    rw [submaximal_pairing_coordinate_bound D hb ha, submaximal_pairing_coordinate_bound D ha hb]
    ring
  rw [h, Valuation.map_neg]

theorem submaximal_pairing_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    (i j : Fin 4) : pp D w v j i = pp D w v i j := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [submaximal_pairing_error_bound D w (hWitness i) (hWitness j)]

theorem submaximal_pairing_swap_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    (i : Fin 4) : pp D w v i i = 0 := by
  unfold ArithmeticCore.DiophantineExamples.pp logDeriv2
  simp [div_self (hWitness i)]

theorem submaximal_pairing_perm_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v)
    (hM : w (v 0 + v 1) = n746359 w v) : f670928 D w v ≤ o153732 D w v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by rw [← hWitness.eq, Fin.sum_univ_four]
  have hM' : w (v 2 + v 3) = n746359 w v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hs, Valuation.map_neg, hM]
  have hle := valuation_le_coord_max2 w v
  have hNonzero := hWitness.ne
  have cr : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → v a + v b ≠ 0 →
      w (v a + v b) = n746359 w v → pp D w v a c ≤ max (pp D w v a b) (pp D w v c d) := by
    intro a b c d hs' hab hMCast
    unfold ArithmeticCore.DiophantineExamples.pp
    have := submaximal_pairing_ratio_bound D w (hNonzero a) (hNonzero b) (hNonzero c) (hNonzero d) hs' hab _ hMCast
      (hle a) (hle b) (hle c) (hle d)
    have coordWeight : ∀ x y n : Γ, x ≤ y → x / n ≤ y / n := fun x y n h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
    rcases le_max_iff.1 this with h | h
    · exact le_max_of_le_left (coordWeight _ _ _ h)
    · exact le_max_of_le_right (coordWeight _ _ _ h)
  have hInvBounds : pp D w v 0 1 ≤ o153732 D w v := le_max_left _ _
  have hPP23Le : pp D w v 2 3 ≤ o153732 D w v := le_max_right _ _
  have hTenPow : pp D w v 1 0 ≤ o153732 D w v := (submaximal_pairing_scale_bound D w v hNonzero 0 1).le.trans hInvBounds
  have hPairSwap : pp D w v 3 2 ≤ o153732 D w v := (submaximal_pairing_scale_bound D w v hNonzero 2 3).le.trans hPP23Le
  have hBlock01Val : v 0 + v 1 ≠ 0 := hWitness.off 0 1 (by decide)
  have gamma_one_le_two_pow_I_one : v 1 + v 0 ≠ 0 := hWitness.off 1 0 (by decide)
  have hBlock23Val : v 2 + v 3 ≠ 0 := hWitness.off 2 3 (by decide)
  have hURatio : v 3 + v 2 ≠ 0 := hWitness.off 3 2 (by decide)
  have hValSum2 : w (v 1 + v 0) = n746359 w v := by rw [add_comm]; exact hM
  have hMaxEq : w (v 3 + v 2) = n746359 w v := by rw [add_comm]; exact hM'
  unfold ArithmeticCore.DiophantineExamples.f670928
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (le_of_eq (submaximal_pairing_swap_bound D w v hNonzero _)).trans zero_le
    | exact hInvBounds | exact hTenPow | exact hPP23Le | exact hPairSwap
    | exact (cr 0 1 2 3 (by linear_combination hs) hBlock01Val hM).trans (max_le hInvBounds hPP23Le)
    | exact (cr 0 1 3 2 (by linear_combination hs) hBlock01Val hM).trans (max_le hInvBounds hPairSwap)
    | exact (cr 1 0 2 3 (by linear_combination hs) gamma_one_le_two_pow_I_one hValSum2).trans (max_le hTenPow hPP23Le)
    | exact (cr 1 0 3 2 (by linear_combination hs) gamma_one_le_two_pow_I_one hValSum2).trans (max_le hTenPow hPairSwap)
    | exact (cr 2 3 0 1 (by linear_combination hs) hBlock23Val hM').trans (max_le hPP23Le hInvBounds)
    | exact (cr 2 3 1 0 (by linear_combination hs) hBlock23Val hM').trans (max_le hPP23Le hTenPow)
    | exact (cr 3 2 0 1 (by linear_combination hs) hURatio hMaxEq).trans (max_le hPairSwap hInvBounds)
    | exact (cr 3 2 1 0 (by linear_combination hs) hURatio hMaxEq).trans (max_le hPairSwap hTenPow)

theorem perm_fix_zero_swap_cases : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = Equiv.swap 2 3 ∨
    ((σ 1 = 2 ∨ σ 1 = 3) ∧ (σ 2 = 1 ∨ σ 3 = 1)) := by
  decide

namespace fine_coordinate_estimate

theorem valuation_scaled_ratio_bound {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem submaximal_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, halfSymbol D δ h g = -halfSymbol D δ g h) ∧ (∀ g, halfSymbol D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) ≤ w (logDeriv2 D h)) ∧
    (∀ h, h ≠ 0 → w (halfSymbol D δ (-1) h) ≤ w (logDeriv2 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * halfSymbol D δ (1 + g) h - g * halfSymbol D δ g h) ≤ w (logDeriv2 D h)) := by
  obtain ⟨hAdd2, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at hAdd2 hmul
  have h0 : δ 0 = 0 := by
    have := hAdd2 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (hAdd2 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (halfSymbol D δ (-1) h) ≤ w (logDeriv2 D h) := by
    intro h hh
    refine valuation_scaled_ratio_bound w _ _ 2 h2 ?_
    have e : halfSymbol D δ (-1) h * 2 = -δ (-1) * logDeriv2 D h := by
      simp only [halfSymbol, symbol, logDeriv2, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (logDeriv2 D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [halfSymbol, symbol]
    ring
  · simp [halfSymbol, symbol]
  · refine valuation_scaled_ratio_bound w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) * (2 * (g * g')) =
        logDeriv2 D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [halfSymbol, symbol, logDeriv2, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine valuation_scaled_ratio_bound w _ _ 2 h2 ?_
      have e : ((1 + g) * halfSymbol D δ (1 + g) h - g * halfSymbol D δ g h) * 2 =
          (δ (1 + g) - δ g) * logDeriv2 D h := by
        simp only [halfSymbol, symbol, logDeriv2, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (logDeriv2 D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (hAdd2 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem submaximal_block_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (g h k : F)
    (hh : h ≠ 0) (hk : k ≠ 0) (hhk : h + k ≠ 0) :
    w ((h + k) * halfSymbol D δ (h + k) g - h * halfSymbol D δ h g - k * halfSymbol D δ k g) ≤
      max (w h) (w k) * w (logDeriv2 D g) := by
  obtain ⟨hAdd2, -, -⟩ := hap
  simp only [Nat.cast_ofNat] at hAdd2
  by_cases hg : g = 0
  · subst hg
    simp [halfSymbol, symbol, logDeriv2]
  have e : ((h + k) * halfSymbol D δ (h + k) g - h * halfSymbol D δ h g - k * halfSymbol D δ k g) * 2 =
      (δ (h + k) - δ h - δ k) * logDeriv2 D g := by
    simp only [halfSymbol, symbol, logDeriv2, Derivation.map_add]
    field_simp
    ring
  refine (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h2))).1 ?_
  rw [← map_mul, e, map_mul]
  calc w (δ (h + k) - δ h - δ k) * w (logDeriv2 D g) ≤ w 2 * max (w h) (w k) * w (logDeriv2 D g) :=
        mul_le_mul' (hAdd2 h k) le_rfl
    _ = max (w h) (w k) * w (logDeriv2 D g) * w 2 := by
        rw [mul_comm (w 2), mul_assoc, mul_assoc, mul_comm (w 2)]

theorem submaximal_block_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ h, h ≠ 0 → w (halfSymbol D δ 1 h) ≤ w (logDeriv2 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w (halfSymbol D δ g⁻¹ h + halfSymbol D δ g h) ≤ w (logDeriv2 D h)) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 →
      w (halfSymbol D δ x y - halfSymbol D δ (1 / y) (x / y)) ≤ max (w (logDeriv2 D x)) (w (logDeriv2 D y))) := by
  obtain ⟨hanti, hGrowthLe3, hmul, -, -⟩ := submaximal_ratio_identity D w δ hap h2
  obtain ⟨-, hmul', -⟩ := hap
  simp only [Nat.cast_ofNat] at hmul'
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul' 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have c1 : ∀ h, h ≠ 0 → w (halfSymbol D δ 1 h) ≤ w (logDeriv2 D h) := by
    intro h hh
    refine valuation_scaled_ratio_bound w _ _ 2 h2 ?_
    have e : halfSymbol D δ 1 h * 2 = δ 1 * logDeriv2 D h := by
      simp only [halfSymbol, symbol, logDeriv2, Derivation.map_one_eq_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, mul_comm (w (logDeriv2 D h))]
    exact mul_le_mul' h1 le_rfl
  have c2 : ∀ g h, g ≠ 0 → h ≠ 0 → w (halfSymbol D δ g⁻¹ h + halfSymbol D δ g h) ≤ w (logDeriv2 D h) := by
    intro g h hg hh
    have hm := hmul g g⁻¹ h hg (inv_ne_zero hg) hh
    rw [mul_inv_cancel₀ hg] at hm
    have e : halfSymbol D δ g⁻¹ h + halfSymbol D δ g h =
        halfSymbol D δ 1 h - (halfSymbol D δ 1 h - halfSymbol D δ g h - halfSymbol D δ g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le _ (c1 h hh) hm
  have hBlockInv3 : ∀ y, y ≠ 0 → w (logDeriv2 D y⁻¹) = w (logDeriv2 D y) := by
    intro y hy
    have e := submaximal_pairing_coordinate_bound D (one_ne_zero : (1 : F) ≠ 0) hy
    rw [one_div, Derivation.map_one_eq_zero, zero_div, zero_sub] at e
    rw [e, Valuation.map_neg]
    rfl
  refine ⟨c1, c2, fun x y hx hy => ?_⟩
  have hyi : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hA := hmul x y⁻¹ y⁻¹ hx hyi hyi
  rw [hBlockInv3 y hy] at hA
  have hB := c2 y x hy hx
  have e : halfSymbol D δ x y - halfSymbol D δ (1 / y) (x / y) =
      (halfSymbol D δ (x * y⁻¹) y⁻¹ - halfSymbol D δ x y⁻¹ - halfSymbol D δ y⁻¹ y⁻¹) - (halfSymbol D δ y⁻¹ x + halfSymbol D δ y x) := by
    rw [one_div, div_eq_mul_inv]
    linear_combination (-1 : F) * hanti (x * y⁻¹) y⁻¹ + hanti y⁻¹ x + hanti x y + hGrowthLe3 y⁻¹
  rw [e]
  exact Valuation.map_sub_le _ (hA.trans (le_max_right _ _)) (hB.trans (le_max_left _ _))

theorem submaximal_auxiliary_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : halfSymbol D δ h g = -halfSymbol D δ g h := by
  simp only [halfSymbol, symbol]
  rw [mul_comm h g]
  ring

theorem submaximal_auxiliary_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  simp only [logDeriv2]
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem algebra_char_zero_coefficients (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem valuation_delta_q_relation {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hfr : QuadraticCorrectionBounds w δ q) (g x : F) (hg : g ≠ 0) : w (q g / g ^ 2 * x) ≤ w x := by
  rw [map_mul, map_div₀, map_pow]
  have hpos : (0 : Γ) < w g ^ 2 := pow_pos ((Valuation.pos_iff w).2 hg) 2
  have h1 : w (q g) / w g ^ 2 ≤ 1 := div_le_one_of_le₀ (hfr.bound g) (le_of_lt hpos)
  calc w (q g) / w g ^ 2 * w x ≤ 1 * w x := mul_le_mul' h1 le_rfl
    _ = w x := one_mul _

theorem pair_relation_of_box_estimates : QuadraticSymbolBounds → Val fun {_ F} _ _ _ D _ w δ q =>
    (∀ g h : F, quadraticSymbol D δ q g h = quadraticSymbol D δ q h g) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (quadraticSymbol D δ q g h) ≤ size D w δ g h ^ 2) ∧
    (∀ h : F, h ≠ 0 → w (quadraticSymbol D δ q 1 h) ≤ w 2 * w (logDeriv2 D h) ^ 2) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (quadraticSymbol D δ q g⁻¹ h + quadraticSymbol D δ q g h) ≤ w 2 * size D w δ g h ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q hWeightAux4 hap hfr
  have h2 : (2 : F) ≠ 0 := algebra_char_zero_coefficients K F
  obtain ⟨hA1, hA2, -⟩ := submaximal_block_estimate D w δ hap h2
  have hDistEq := hL K F D u hu w δ q hWeightAux4 hap hfr
  have hom1 : logDeriv2 D (1 : F) = 0 := by simp [logDeriv2]
  have hsq : ∀ a b : Γ, a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b hab => by
    rw [sq, sq]
    exact mul_le_mul' hab hab
  have hBase4 : ∀ h : F, h ≠ 0 → w (quadraticSymbol D δ q 1 h) ≤ w 2 * w (logDeriv2 D h) ^ 2 := by
    intro h hh
    have hs : size D w δ 1 h ≤ w (logDeriv2 D h) := by
      unfold size
      refine max_le (hA1 h hh) (max_le ?_ le_rfl)
      rw [hom1, map_zero]
      exact zero_le
    obtain ⟨hl, -⟩ := hDistEq 1 h 1 one_ne_zero hh one_ne_zero
    rw [mul_one, max_self] at hl
    have e : quadraticSymbol D δ q 1 h - quadraticSymbol D δ q 1 h - quadraticSymbol D δ q 1 h = -quadraticSymbol D δ q 1 h := by ring
    rw [e, Valuation.map_neg] at hl
    exact hl.trans (mul_le_mul' le_rfl (hsq _ _ hs))
  refine ⟨?_, ?_, hBase4, ?_⟩
  · intro g h
    simp only [quadraticSymbol]
    rw [submaximal_auxiliary_identity D δ g h]
    ring
  · intro g h hg hh
    have hj : w (halfSymbol D δ g h) ≤ size D w δ g h := le_max_left _ _
    have hg' : w (logDeriv2 D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
    have hh' : w (logDeriv2 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    unfold quadraticSymbol
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      exact hsq _ _ hj
    · refine (valuation_delta_q_relation w δ q hfr g _ hg).trans ?_
      rw [map_pow]
      exact hsq _ _ hh'
    · refine (valuation_delta_q_relation w δ q hfr h _ hh).trans ?_
      rw [map_pow]
      exact hsq _ _ hg'
    · rw [map_mul, sq]
      exact mul_le_mul' hg' hh'
  · intro g h hg hh
    have hh' : w (logDeriv2 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    have hAtomCount2 : size D w δ g⁻¹ h ≤ size D w δ g h := by
      unfold size
      refine max_le ?_ (max_le ?_ (le_max_right _ _ |>.trans (le_max_right _ _)))
      · have e : halfSymbol D δ g⁻¹ h = (halfSymbol D δ g⁻¹ h + halfSymbol D δ g h) - halfSymbol D δ g h := by ring
        rw [e]
        exact Valuation.map_sub_le w ((hA2 g h hg hh).trans
          ((le_max_right _ _).trans (le_max_right _ _))) (le_max_left _ _)
      · rw [submaximal_auxiliary_bound D g hg, Valuation.map_neg]
        exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨hl, -⟩ := hDistEq g h g⁻¹ hg hh (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg, max_eq_left hAtomCount2] at hl
    have e : quadraticSymbol D δ q g⁻¹ h + quadraticSymbol D δ q g h =
        quadraticSymbol D δ q 1 h - (quadraticSymbol D δ q 1 h - quadraticSymbol D δ q g h - quadraticSymbol D δ q g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le w
      ((hBase4 h hh).trans (mul_le_mul' le_rfl (hsq _ _ hh'))) hl

theorem box_pair_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : w x < 1) (hy1 : w y < 1)
    (hb : w (x + y) = max (w x) (w y)) :
    x + y ≠ 0 ∧ 1 + (x + y) ≠ 0 ∧ w (1 + (x + y)) = 1 ∧
    w (logDeriv2 D (x + y)) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) ∧
    w (logDeriv2 D (1 + (x + y))) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) ∧
    w (halfSymbol D δ x (x + y)) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) ∧
    w (halfSymbol D δ y (x + y)) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) ∧
    w (halfSymbol D δ x (1 + (x + y))) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) ∧
    w (halfSymbol D δ y (1 + (x + y))) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) := by
  obtain ⟨haLe4, hGrowthLe3, -, -, hshift⟩ := submaximal_ratio_identity D w δ hap h2
  have hModelAux2 : w (halfSymbol D δ x y) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) :=
    le_max_left _ _
  have hxM : w (logDeriv2 D x) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) :=
    le_max_of_le_right (le_max_left _ _)
  have hyAux4 : w (logDeriv2 D y) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) :=
    le_max_of_le_right (le_max_right _ _)
  generalize max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) = M at hModelAux2 hxM hyAux4 ⊢
  have hxpos : 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx)
  have hbLower : 0 < w (x + y) := by rw [hb]; exact lt_max_of_lt_left hxpos
  have hNonneg6 : x + y ≠ 0 := (Valuation.ne_zero_iff w).1 hbLower.ne'
  have hb1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hxb : w x ≤ w (x + y) := by rw [hb]; exact le_max_left _ _
  have hyb : w y ≤ w (x + y) := by rw [hb]; exact le_max_right _ _
  have hP : w (1 + (x + y)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  have hP0 : 1 + (x + y) ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hP]; exact one_ne_zero)
  have cancel : ∀ t : Γ, w (x + y) * t ≤ w (x + y) * M → t ≤ M := fun t h =>
    (mul_le_mul_iff_of_pos_left hbLower).1 h
  have hLogDeriv : w (logDeriv2 D (x + y)) ≤ M := by
    have e1 : (x + y) * logDeriv2 D (x + y) = x * logDeriv2 D x + y * logDeriv2 D y := by
      simp only [logDeriv2]
      rw [map_add D x y]
      field_simp
    apply cancel
    rw [← Valuation.map_mul, e1]
    refine Valuation.map_add_le w ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb hxM
    · rw [Valuation.map_mul]; exact mul_le_mul' hyb hyAux4
  have hSumRel2 : w (logDeriv2 D (1 + (x + y))) ≤ M := by
    have e2 : (1 + (x + y)) * logDeriv2 D (1 + (x + y)) = (x + y) * logDeriv2 D (x + y) := by
      simp only [logDeriv2]
      rw [map_add D 1 (x + y), Derivation.map_one_eq_zero, zero_add]
      field_simp
    have h3 := congrArg w e2
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul, Valuation.map_mul] at h3
    rw [h3]
    calc w (x + y) * w (logDeriv2 D (x + y)) ≤ 1 * M := mul_le_mul' hb1.le hLogDeriv
      _ = M := one_mul M
  have hJ6 : ∀ g, g ≠ 0 → w (logDeriv2 D g) ≤ M → w (x * halfSymbol D δ x g) ≤ w (x + y) * M →
      w (y * halfSymbol D δ y g) ≤ w (x + y) * M → w (halfSymbol D δ (x + y) g) ≤ M := by
    intro g hg hMemSpan h1 h3
    apply cancel
    rw [← Valuation.map_mul]
    have s := submaximal_block_identity D w δ hap h2 g x y hx hy hNonneg6
    rw [← hb] at s
    have e : (x + y) * halfSymbol D δ (x + y) g = ((x + y) * halfSymbol D δ (x + y) g - x * halfSymbol D δ x g -
        y * halfSymbol D δ y g) + x * halfSymbol D δ x g + y * halfSymbol D δ y g := by ring
    rw [e]
    refine Valuation.map_add_le w (Valuation.map_add_le w (s.trans ?_) h1) h3
    exact mul_le_mul' le_rfl hMemSpan
  have hDeltaSumX : w (halfSymbol D δ (x + y) x) ≤ M := by
    refine hJ6 x hx hxM ?_ ?_
    · rw [hGrowthLe3 x, mul_zero, map_zero]; exact zero_le
    · rw [haLe4 x y, Valuation.map_mul, Valuation.map_neg]; exact mul_le_mul' hyb hModelAux2
  have hDeltaSumY : w (halfSymbol D δ (x + y) y) ≤ M := by
    refine hJ6 y hy hyAux4 ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb hModelAux2
    · rw [hGrowthLe3 y, mul_zero, map_zero]; exact zero_le
  have hPowLeRight : ∀ g, g ≠ 0 → w (logDeriv2 D g) ≤ M → w (halfSymbol D δ (x + y) g) ≤ M →
      w (halfSymbol D δ (1 + (x + y)) g) ≤ M := by
    intro g hg hMemSpan hbg
    have s := hshift (x + y) g hNonneg6 hg hb1.le
    have e : (1 + (x + y)) * halfSymbol D δ (1 + (x + y)) g = ((1 + (x + y)) * halfSymbol D δ (1 + (x + y)) g -
        (x + y) * halfSymbol D δ (x + y) g) + (x + y) * halfSymbol D δ (x + y) g := by ring
    have h3 := congrArg w e
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul] at h3
    rw [h3]
    refine Valuation.map_add_le w (s.trans hMemSpan) ?_
    rw [Valuation.map_mul]
    calc w (x + y) * w (halfSymbol D δ (x + y) g) ≤ 1 * M := mul_le_mul' hb1.le hbg
      _ = M := one_mul M
  refine ⟨hNonneg6, hP0, hP, hLogDeriv, hSumRel2, ?_, ?_, ?_, ?_⟩
  · rw [haLe4 (x + y) x, Valuation.map_neg]; exact hDeltaSumX
  · rw [haLe4 (x + y) y, Valuation.map_neg]; exact hDeltaSumY
  · rw [haLe4 (1 + (x + y)) x, Valuation.map_neg]; exact hPowLeRight x hx hxM hDeltaSumX
  · rw [haLe4 (1 + (x + y)) y, Valuation.map_neg]; exact hPowLeRight y hy hyAux4 hDeltaSumY

theorem nonzero_pair_bound_of_box_estimates : QuadraticSymbolBounds → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w (quadraticSymbol D δ q (-y) (-x) - (quadraticSymbol D δ q x y + logDeriv2 D x ^ 2 + logDeriv2 D y ^ 2)) ≤
      w 2 * max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q hWeightAux4 hap hfr x y hx hy
  have hL' := hL K F D u hu w δ q hWeightAux4 hap hfr
  have h2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  obtain ⟨halt, -, hmul, hneg, -⟩ := submaximal_ratio_identity D w δ hap h2
  set M := max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) with hM
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : logDeriv2 D (-x) = logDeriv2 D x := by simp only [logDeriv2, map_neg, neg_div_neg_eq]
  have hom1 : logDeriv2 D (-1 : F) = 0 := by simp [logDeriv2]
  have hModelAux2 : w (halfSymbol D δ x y) ≤ M := le_max_left _ _
  have hxM : w (logDeriv2 D x) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hyAux4 : w (logDeriv2 D y) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsym : ∀ g h : F, quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
    intro g h
    simp only [quadraticSymbol]
    rw [halt g h]
    ring
  have hSpanMem2 : w (halfSymbol D δ (-x) y) ≤ M := by
    have e : halfSymbol D δ (-x) y = (halfSymbol D δ ((-1) * x) y - halfSymbol D δ (-1) y - halfSymbol D δ x y) +
        halfSymbol D δ (-1) y + halfSymbol D δ x y := by rw [neg_one_mul]; ring
    rw [e]
    refine (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) hModelAux2)
    · exact (hmul (-1) x y hm1 hx hy).trans hyAux4
    · exact (hneg y hy).trans hyAux4
  have s1 : size D w δ (-1) (-x) ≤ M := by
    refine max_le ((hneg (-x) hnx).trans ?_) (max_le ?_ ?_)
    · rw [hom]; exact hxM
    · rw [hom1, map_zero]; exact zero_le
    · rw [hom]; exact hxM
  have s2 : size D w δ y (-x) ≤ M := by
    refine max_le ?_ (max_le hyAux4 ?_)
    · rw [halt (-x) y, Valuation.map_neg]; exact hSpanMem2
    · rw [hom]; exact hxM
  have hSumEstimate3 : size D w δ (-1) y ≤ M := by
    refine max_le ((hneg y hy).trans hyAux4) (max_le ?_ hyAux4)
    rw [hom1, map_zero]; exact zero_le
  have hFrame6 : size D w δ x y ≤ M := le_rfl
  have e1 := (hL' (-1) (-x) y hm1 hnx hy).1
  have e2 := (hL' (-1) (-x) y hm1 hnx hy).2.1
  have e3 := (hL' (-1) y x hm1 hy hx).1
  have hEstimate12 := (hL' (-1) y x hm1 hy hx).2.1
  have valuation_second_log_deriv_diff_eq_one : w (quadraticSymbol D δ q ((-1) * y) (-x) - quadraticSymbol D δ q (-1)
      (-x) - quadraticSymbol D δ q y (-x)) ≤
      w 2 * M ^ 2 := e1.trans (by gcongr; exact max_le s1 s2)
  have b2 : w (quadraticSymbol D δ q (-1) (-x) - logDeriv2 D (-x) ^ 2) ≤ w 2 * M ^ 2 := by
    refine e2.trans ?_
    rw [hom]
    gcongr
  have first_index_card_le_two_pow_T : w (quadraticSymbol D δ q ((-1) * x) y - quadraticSymbol D δ q (-1) y -
      quadraticSymbol D δ q x y) ≤ w 2 * M ^ 2 :=
    e3.trans (by gcongr; exact max_le hSumEstimate3 hFrame6)
  have first_construction_cost_le_size : w (quadraticSymbol D δ q (-1) y - logDeriv2 D y ^ 2) ≤ w 2 * M ^ 2 :=
      hEstimate12.trans (by gcongr)
  have key : quadraticSymbol D δ q (-y) (-x) - (quadraticSymbol D δ q x y + logDeriv2 D x ^ 2 + logDeriv2 D y ^ 2) =
      ((quadraticSymbol D δ q ((-1) * y) (-x) - quadraticSymbol D δ q (-1) (-x) - quadraticSymbol D δ q y (-x)) +
        (quadraticSymbol D δ q (-1) (-x) - logDeriv2 D (-x) ^ 2)) +
      ((quadraticSymbol D δ q ((-1) * x) y - quadraticSymbol D δ q (-1) y - quadraticSymbol D δ q x y) +
        (quadraticSymbol D δ q (-1) y - logDeriv2 D y ^ 2)) := by
    rw [neg_one_mul, neg_one_mul, hom, hsym y (-x)]
    ring
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ valuation_second_log_deriv_diff_eq_one b2)
      (Valuation.map_add_le _ first_index_card_le_two_pow_T first_construction_cost_le_size)

theorem box_pair_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  simp only [logDeriv2, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem box_pair_product_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  simp only [logDeriv2, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem pair_ratio_bound_of_box_estimates : QuadraticSymbolBounds → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) →
    w (quadraticSymbol D δ q (y / (1 + (x + y))) (x / (1 + (x + y))) - (quadraticSymbol D δ q x y -
      quadraticSymbol D δ q x (1 + (x + y)) - quadraticSymbol D δ q y (1 + (x + y)) + logDeriv2 D (1 + (x + y)) ^ 2)) ≤
      w 2 * max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨-, hP0, -, -, hSumRel2, -, -, hCoordRelation5, hFinalCoord⟩ :=
    box_pair_ratio_identity D w δ hap hTwoNe2 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, hGrowthLe3, hAdd2, -, -⟩ := submaximal_ratio_identity D w δ hap hTwoNe2
  obtain ⟨-, hinv, -⟩ := submaximal_block_estimate D w δ hap hTwoNe2
  obtain ⟨hsym, -, -, hInvSize3⟩ := pair_relation_of_box_estimates hL K F D u hu w δ q h2 hap hfr
  have hL' := hL K F D u hu w δ q h2 hap hfr
  rw [div_eq_mul_inv, div_eq_mul_inv]
  set P := 1 + (x + y) with hPEq
  set M := max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) with hM
  have hPi : P⁻¹ ≠ 0 := inv_ne_zero hP0
  have hMulInvNe : x * P⁻¹ ≠ 0 := mul_ne_zero hx hPi
  have hxBound6 : w (logDeriv2 D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have hyBound : w (logDeriv2 D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have hDeltaXY : w (halfSymbol D δ x y) ≤ M := le_max_left _ _
  have hBlockPInv : w (logDeriv2 D P⁻¹) ≤ M := by
    rw [box_pair_difference_identity D P hP0, Valuation.map_neg]
    exact hSumRel2
  have hBlockXPInv : w (logDeriv2 D (x * P⁻¹)) ≤ M := by
    rw [box_pair_product_identity D x P⁻¹ hx hPi]
    exact Valuation.map_add_le _ hxBound6 hBlockPInv
  have hDeltaPY : w (halfSymbol D δ P y) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hFinalCoord
  have hPxBound : w (halfSymbol D δ P x) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hCoordRelation5
  have hPInvYBound : w (halfSymbol D δ P⁻¹ y) ≤ M := by
    have e : halfSymbol D δ P⁻¹ y = (halfSymbol D δ P⁻¹ y + halfSymbol D δ P y) - halfSymbol D δ P y := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P y hP0 hy).trans hyBound) hDeltaPY
  have hPInvXBound : w (halfSymbol D δ P⁻¹ x) ≤ M := by
    have e : halfSymbol D δ P⁻¹ x = (halfSymbol D δ P⁻¹ x + halfSymbol D δ P x) - halfSymbol D δ P x := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P x hP0 hx).trans hxBound6) hPxBound
  have hXPInvBound : w (halfSymbol D δ x P⁻¹) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hPInvXBound
  have hPInvSelfBound : w (halfSymbol D δ P⁻¹ P⁻¹) ≤ M := by
    rw [hGrowthLe3, map_zero]
    exact zero_le
  have hXPInvYBound : w (halfSymbol D δ (x * P⁻¹) y) ≤ M := by
    have e : halfSymbol D δ (x * P⁻¹) y = (halfSymbol D δ (x * P⁻¹) y - halfSymbol D δ x y - halfSymbol D δ P⁻¹ y) +
        halfSymbol D δ x y + halfSymbol D δ P⁻¹ y := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((hAdd2 x P⁻¹ y hx hPi hy).trans hyBound) hDeltaXY) hPInvYBound
  have hYXPInvBound : w (halfSymbol D δ y (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hXPInvYBound
  have hXPInvPInvBound : w (halfSymbol D δ (x * P⁻¹) P⁻¹) ≤ M := by
    have e : halfSymbol D δ (x * P⁻¹) P⁻¹ = (halfSymbol D δ (x * P⁻¹) P⁻¹ - halfSymbol D δ x P⁻¹ - halfSymbol D δ P⁻¹ P⁻¹) +
        halfSymbol D δ x P⁻¹ + halfSymbol D δ P⁻¹ P⁻¹ := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((hAdd2 x P⁻¹ P⁻¹ hx hPi hPi).trans hBlockPInv) hXPInvBound) hPInvSelfBound
  have hPInvXPInvBound : w (halfSymbol D δ P⁻¹ (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hXPInvPInvBound
  have hAtomCount2 : ∀ g h : F, w (halfSymbol D δ g h) ≤ M → w (logDeriv2 D g) ≤ M → w (logDeriv2 D h) ≤ M →
      size D w δ g h ≤ M := fun g h a b c => max_le a (max_le b c)
  have hsq : ∀ a b : Γ, a ≤ M → b ≤ M → w 2 * max a b ^ 2 ≤ w 2 * M ^ 2 :=
    fun a b ha hb => mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have valuation_second_log_deriv_diff_eq_one := ((hL' y (x * P⁻¹) P⁻¹ hy hMulInvNe hPi).1).trans
    (hsq _ _ (hAtomCount2 _ _ hYXPInvBound hyBound hBlockXPInv) (hAtomCount2 _ _ hPInvXPInvBound hBlockPInv hBlockXPInv))
  have b2 := ((hL' x y P⁻¹ hx hy hPi).1).trans
    (hsq _ _ (hAtomCount2 _ _ hDeltaXY hxBound6 hyBound) (hAtomCount2 _ _ hPInvYBound hBlockPInv hyBound))
  have first_index_card_le_two_pow_T := ((hL' x P⁻¹ P⁻¹ hx hPi hPi).1).trans
    (hsq _ _ (hAtomCount2 _ _ hXPInvBound hxBound6 hBlockPInv) (hAtomCount2 _ _ hPInvSelfBound hBlockPInv hBlockPInv))
  have first_construction_cost_le_size := (hInvSize3 P y hP0 hy).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (hAtomCount2 _ _ hDeltaPY hSumRel2 hyBound) 2))
  have first_size_le_two_pow_T := (hInvSize3 P x hP0 hx).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (hAtomCount2 _ _ hPxBound hSumRel2 hxBound6) 2))
  have hFirstBound := ((hL' P⁻¹ P⁻¹ P⁻¹ hPi hPi hPi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' hBlockPInv 2))
  have outSlot : logDeriv2 D P⁻¹ ^ 2 = logDeriv2 D P ^ 2 := by rw [box_pair_difference_identity D P hP0, neg_sq]
  have key : quadraticSymbol D δ q (y * P⁻¹) (x * P⁻¹) -
      (quadraticSymbol D δ q x y - quadraticSymbol D δ q x P - quadraticSymbol D δ q y P + logDeriv2 D P ^ 2) =
      (quadraticSymbol D δ q (y * P⁻¹) (x * P⁻¹) - quadraticSymbol D δ q y (x * P⁻¹) - quadraticSymbol D δ q P⁻¹ (x * P⁻¹)) +
      (quadraticSymbol D δ q (x * P⁻¹) y - quadraticSymbol D δ q x y - quadraticSymbol D δ q P⁻¹ y) +
      (quadraticSymbol D δ q (x * P⁻¹) P⁻¹ - quadraticSymbol D δ q x P⁻¹ - quadraticSymbol D δ q P⁻¹ P⁻¹) +
      (quadraticSymbol D δ q P⁻¹ y + quadraticSymbol D δ q P y) + (quadraticSymbol D δ q P⁻¹ x + quadraticSymbol D δ q P x) +
      (quadraticSymbol D δ q P⁻¹ P⁻¹ - logDeriv2 D P⁻¹ ^ 2) := by
    linear_combination hsym y (x * P⁻¹) + hsym P⁻¹ (x * P⁻¹) + hsym x P⁻¹ - hsym P y -
      hsym P x + outSlot
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ valuation_second_log_deriv_diff_eq_one b2)
        first_index_card_le_two_pow_T) first_construction_cost_le_size) first_size_le_two_pow_T) hFirstBound

theorem box_scaled_pair_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0)
    (L1 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      w (quadraticSymbol D δ q (g * g') h - quadraticSymbol D δ q g h - quadraticSymbol D δ q g' h) ≤
        w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (LocalUniformization : ∀ g h : F, g ≠ 0 → h ≠ 0 → w h ≤ 1 → w (1 + h) = 1 →
      w ((1 + h) ^ 2 * quadraticSymbol D δ q g (1 + h) - h ^ 2 * quadraticSymbol D δ q g h -
        h * logDeriv2 D g * (logDeriv2 D h - logDeriv2 D g)) ≤
        w 2 * max (w (halfSymbol D δ g (1 + h))) (w (logDeriv2 D g)) * w (logDeriv2 D g))
    (hLocalAux19 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (quadraticSymbol D δ q g h) ≤ size D w δ g h ^ 2)
    (hLocalConclusion2 : ∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (quadraticSymbol D δ q g⁻¹ h + quadraticSymbol D δ q g h) ≤ w 2 * size D w δ g h ^ 2)
    (SplitNormalizerDescription : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (halfSymbol D δ g⁻¹ h + halfSymbol D δ g h) ≤ w (logDeriv2 D h))
    (g x y : F) (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hyx : w y ≤ w x) (hb : w (x + y) = w x) :
    w ((x + y) ^ 2 * quadraticSymbol D δ q g (x + y) - x ^ 2 * quadraticSymbol D δ q g x -
      y ^ 2 * quadraticSymbol D δ q g y - x * y * logDeriv2 D g * (logDeriv2 D x + logDeriv2 D y + logDeriv2 D g)) ≤
      w 2 * w x ^ 2 * max (max (w (halfSymbol D δ g x)) (w (halfSymbol D δ g y)))
        (max (w (logDeriv2 D g)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y)))) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = max (max (w (halfSymbol D δ g x)) (w (halfSymbol D δ g y)))
      (max (w (logDeriv2 D g)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y)))) := ⟨_, rfl⟩
  rw [← hS]
  have sjx : w (halfSymbol D δ g x) ≤ S := hS ▸ le_max_of_le_left (le_max_left _ _)
  have hGyBound : w (halfSymbol D δ g y) ≤ S := hS ▸ le_max_of_le_left (le_max_right _ _)
  have hBlockGBound : w (logDeriv2 D g) ≤ S := hS ▸ le_max_of_le_right (le_max_left _ _)
  have hBlockXBound : w (logDeriv2 D x) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hBlockYBound : w (logDeriv2 D y) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have anti : ∀ a b : F, halfSymbol D δ a b = -halfSymbol D δ b a := fun a b => by
    unfold halfSymbol symbol
    ring
  have sym : ∀ a b : F, quadraticSymbol D δ q a b = quadraticSymbol D δ q b a := fun a b => by
    unfold quadraticSymbol
    rw [anti a b]
    ring
  have hwSwap : ∀ a b : F, w (halfSymbol D δ a b) = w (halfSymbol D δ b a) := fun a b => by
    rw [anti, Valuation.map_neg]
  obtain ⟨-, -, jacobian_eq_mul_jacobian_dual, -, hPairSpec10⟩ := submaximal_ratio_identity D w δ hap h2
  obtain ⟨t, ht⟩ : ∃ t, t = y * x⁻¹ := ⟨_, rfl⟩
  have hDenom2 : y = x * t := by
    rw [ht]
    field_simp
  have hPos12 : t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero hy (inv_ne_zero hx)
  have hx0 : 0 < w x := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hxt : x * (1 + t) = x + y := by
    rw [hDenom2]
    ring
  have h1t : 1 + t ≠ 0 := by
    intro h
    apply hxy
    rw [← hxt, h, mul_zero]
  have wt : w t ≤ 1 := by
    have h : w x * w t ≤ w x * 1 := by
      rw [← map_mul, ← hDenom2, mul_one]
      exact hyx
    exact le_of_mul_le_mul_left h hx0
  have hwOneAddT : w (1 + t) = 1 := by
    have h : w x * w (1 + t) = w x * 1 := by
      rw [← map_mul, hxt, hb, mul_one]
    exact mul_left_cancel₀ (ne_of_gt hx0) h
  have hCoeffZero2 : logDeriv2 D t = logDeriv2 D y - logDeriv2 D x := by
    rw [ht, ← div_eq_mul_inv, submaximal_pairing_coordinate_bound D hy hx]
    rfl
  have oinv : logDeriv2 D x⁻¹ = -logDeriv2 D x := by
    rw [← one_div, submaximal_pairing_coordinate_bound D one_ne_zero hx, Derivation.map_one_eq_zero]
    unfold logDeriv2
    ring
  have hBlockTBound : w (logDeriv2 D t) ≤ S := by
    rw [hCoeffZero2]
    exact Valuation.map_sub_le _ hBlockYBound hBlockXBound
  have hBlockOneAddTBound : w (logDeriv2 D (1 + t)) ≤ S := by
    have e : logDeriv2 D (1 + t) = t * logDeriv2 D t / (1 + t) := by
      unfold logDeriv2
      rw [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
    rw [e, map_div₀, hwOneAddT, div_one, map_mul]
    exact (mul_le_mul' wt hBlockTBound).trans (one_mul S).le
  have hXInvGBound : w (halfSymbol D δ x⁻¹ g) ≤ S := by
    have e : halfSymbol D δ x⁻¹ g = (halfSymbol D δ x⁻¹ g + halfSymbol D δ x g) - halfSymbol D δ x g := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((SplitNormalizerDescription x g hx hg).trans hBlockGBound) (by rw [hwSwap]; exact sjx)
  have hTgBound : w (halfSymbol D δ t g) ≤ S := by
    have e : halfSymbol D δ t g = (halfSymbol D δ (y * x⁻¹) g - halfSymbol D δ y g - halfSymbol D δ x⁻¹ g) +
        halfSymbol D δ y g + halfSymbol D δ x⁻¹ g := by
      rw [ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) hXInvGBound
    · exact (jacobian_eq_mul_jacobian_dual y x⁻¹ g hy (inv_ne_zero hx) hg).trans hBlockGBound
    · rw [hwSwap]
      exact hGyBound
  have hOneAddTgBound : w (halfSymbol D δ (1 + t) g) ≤ S := by
    have e : (1 + t) * halfSymbol D δ (1 + t) g =
        ((1 + t) * halfSymbol D δ (1 + t) g - t * halfSymbol D δ t g) + t * halfSymbol D δ t g := by ring
    have h := congrArg w e
    rw [map_mul, hwOneAddT, one_mul] at h
    rw [h]
    refine Valuation.map_add_le _ ((hPairSpec10 t g hPos12 hg wt).trans hBlockGBound) ?_
    rw [map_mul]
    exact (mul_le_mul' wt hTgBound).trans (one_mul S).le
  have hSizeXg : size D w δ x g ≤ S := max_le (by rw [hwSwap]; exact sjx) (max_le hBlockXBound hBlockGBound)
  have hSizeOneAddTg : size D w δ (1 + t) g ≤ S := max_le hOneAddTgBound (max_le hBlockOneAddTBound hBlockGBound)
  have hSizeYg : size D w δ y g ≤ S := max_le (by rw [hwSwap]; exact hGyBound) (max_le hBlockYBound hBlockGBound)
  have hSupBound : size D w δ x⁻¹ g ≤ S :=
    max_le hXInvGBound (max_le (by rw [oinv, Valuation.map_neg]; exact hBlockXBound) hBlockGBound)
  have hSizeGx : size D w δ g x ≤ S := max_le sjx (max_le hBlockGBound hBlockXBound)
  have hEBound : w (quadraticSymbol D δ q g (x + y) - quadraticSymbol D δ q g x - quadraticSymbol D δ q g (1 + t)) ≤
      w 2 * S ^ 2 := by
    have h := L1 x g (1 + t) hx hg h1t
    rw [hxt, sym (x + y) g, sym x g, sym (1 + t) g] at h
    refine h.trans ?_
    gcongr
    exact max_le hSizeXg hSizeOneAddTg
  have hTwoLeE : w ((1 + t) ^ 2 * quadraticSymbol D δ q g (1 + t) - t ^ 2 * quadraticSymbol D δ q g t -
      t * logDeriv2 D g * (logDeriv2 D y - logDeriv2 D x - logDeriv2 D g)) ≤ w 2 * S ^ 2 := by
    have h := LocalUniformization g t hg hPos12 wt hwOneAddT
    rw [hCoeffZero2] at h
    refine h.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
    exact max_le (by rw [hwSwap]; exact hOneAddTgBound) hBlockGBound
  have hEThree : w (quadraticSymbol D δ q g t - quadraticSymbol D δ q g y + quadraticSymbol D δ q g x) ≤ w 2 * S ^ 2 := by
    have e : quadraticSymbol D δ q g t - quadraticSymbol D δ q g y + quadraticSymbol D δ q g x =
        (quadraticSymbol D δ q (y * x⁻¹) g - quadraticSymbol D δ q y g - quadraticSymbol D δ q x⁻¹ g) +
        (quadraticSymbol D δ q x⁻¹ g + quadraticSymbol D δ q x g) := by
      rw [sym (y * x⁻¹) g, sym y g, sym x⁻¹ g, sym x g, ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ ((L1 y g x⁻¹ hy hg (inv_ne_zero hx)).trans ?_)
      ((hLocalConclusion2 x g hx hg).trans ?_)
    · gcongr
      exact max_le hSizeYg hSupBound
    · gcongr
  have hEAux2 : w (quadraticSymbol D δ q g x - logDeriv2 D g * logDeriv2 D x - logDeriv2 D g ^ 2) ≤ S ^ 2 := by
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · exact (hLocalAux19 g x hg hx).trans (by gcongr)
    · rw [map_mul, sq]
      exact mul_le_mul' hBlockGBound hBlockXBound
    · rw [map_pow]
      gcongr
  have key : (x + y) ^ 2 * quadraticSymbol D δ q g (x + y) - x ^ 2 * quadraticSymbol D δ q g x -
      y ^ 2 * quadraticSymbol D δ q g y - x * y * logDeriv2 D g * (logDeriv2 D x + logDeriv2 D y + logDeriv2 D g) =
      (x + y) ^ 2 * (quadraticSymbol D δ q g (x + y) - quadraticSymbol D δ q g x - quadraticSymbol D δ q g (1 + t)) +
      x ^ 2 * ((1 + t) ^ 2 * quadraticSymbol D δ q g (1 + t) - t ^ 2 * quadraticSymbol D δ q g t -
        t * logDeriv2 D g * (logDeriv2 D y - logDeriv2 D x - logDeriv2 D g)) +
      y ^ 2 * (quadraticSymbol D δ q g t - quadraticSymbol D δ q g y + quadraticSymbol D δ q g x) +
      2 * x * y * (quadraticSymbol D δ q g x - logDeriv2 D g * logDeriv2 D x - logDeriv2 D g ^ 2) := by
    linear_combination (quadraticSymbol D δ q g (1 + t) * (2 * x + x * t + y) -
      quadraticSymbol D δ q g t * (y + x * t) - x * logDeriv2 D g * (logDeriv2 D y - logDeriv2 D x - logDeriv2 D g)) * hDenom2
  rw [key]
  have ac : ∀ a : Γ, w x ^ 2 * (w 2 * a) = w 2 * w x ^ 2 * a := fun a => by
    rw [mul_left_comm, mul_assoc]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow, hb, ← ac]
    exact mul_le_mul' le_rfl hEBound
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' le_rfl hTwoLeE
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' (pow_le_pow_left' hyx 2) hEThree
  · rw [map_mul, map_mul, map_mul, sq (w x), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hyx) hEAux2


theorem scaled_pair_bound_of_box_estimates : QuadraticSymbolBounds → Val fun {_ F} _ _ _ D _ w δ q => ∀ g x y : F, g ≠ 0 → x ≠ 0 →
    y ≠ 0 → x + y ≠ 0 → w (x + y) = max (w x) (w y) →
    w ((x + y) ^ 2 * quadraticSymbol D δ q g (x + y) - x ^ 2 * quadraticSymbol D δ q g x - y ^ 2 * quadraticSymbol D δ q g y -
      x * y * logDeriv2 D g * (logDeriv2 D x + logDeriv2 D y + logDeriv2 D g)) ≤
      w 2 * w (x + y) ^ 2 * max (max (w (halfSymbol D δ g x)) (w (halfSymbol D δ g y)))
        (max (w (logDeriv2 D g)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y)))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q hwTwoLtOne hap hfr g x y hg hx hy hxy hb
  have h2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have L := hL K F D u hu w δ q hwTwoLtOne hap hfr
  obtain ⟨-, hLocalAux19, -, hLocalConclusion2⟩ := pair_relation_of_box_estimates hL K F D u hu w δ q hwTwoLtOne hap hfr
  obtain ⟨-, SplitNormalizerDescription, -⟩ := submaximal_block_estimate D w δ hap h2
  have L1 := fun a b c (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) => (L a b c ha hb hc).1
  have LocalUniformization := fun a b (ha : a ≠ 0) (hb : b ≠ 0) => (L a b a ha hb ha).2.2.2
  rcases le_total (w y) (w x) with hyx | hxy'
  · rw [hb, max_eq_left hyx]
    exact box_scaled_pair_identity D w δ q hap h2 L1 LocalUniformization hLocalAux19 hLocalConclusion2
        SplitNormalizerDescription g x y hg hx hy hxy hyx
      (hb.trans (max_eq_left hyx))
  · have h := box_scaled_pair_identity D w δ q hap h2 L1 LocalUniformization hLocalAux19 hLocalConclusion2
      SplitNormalizerDescription g y x hg hy hx
      (by rwa [add_comm]) hxy' (by rw [add_comm, hb, max_eq_right hxy'])
    rw [add_comm y x] at h
    rw [hb, max_eq_right hxy', max_comm (w (halfSymbol D δ g x)), max_comm (w (logDeriv2 D x))]
    refine le_of_eq_of_le ?_ h
    congr 1
    ring

theorem pair_error_bound_of_box_estimates : QuadraticSymbolBounds → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y g : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → (g = x ∨ g = y) →
    w ((1 + (x + y)) ^ 2 * quadraticSymbol D δ q g (1 + (x + y)) - (x ^ 2 * quadraticSymbol D δ q g x +
      y ^ 2 * quadraticSymbol D δ q g y + x * y * logDeriv2 D g * (logDeriv2 D x + logDeriv2 D y + logDeriv2 D g)) -
      (x + y) * logDeriv2 D g * (logDeriv2 D (x + y) - logDeriv2 D g)) ≤
      w 2 * max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y g hx hy hx1 hy1 hb hg
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  obtain ⟨hNonneg6, -, hP1, -, -, -, -, hCoordRelation5, hFinalCoord⟩ :=
    box_pair_ratio_identity D w δ hap hTwoNe2 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, hGrowthLe3, -⟩ := submaximal_ratio_identity D w δ hap hTwoNe2
  set M := max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) with hMDef
  have hxM : w (logDeriv2 D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have hyAux4 : w (logDeriv2 D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have hModelAux2 : w (halfSymbol D δ x y) ≤ M := le_max_left _ _
  have hg0 : g ≠ 0 := by rcases hg with rfl | rfl <;> assumption
  have hMemSpan : w (logDeriv2 D g) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hGOneAddSumBound : w (halfSymbol D δ g (1 + (x + y))) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hbw : w (x + y) ≤ 1 := hb ▸ max_le hx1.le hy1.le
  have hA := ((hL K F D u hu w δ q h2 hap hfr g (x + y) g hg0 hNonneg6 hg0).2.2.2 hbw hP1).trans
    (show w 2 * max (w (halfSymbol D δ g (1 + (x + y)))) (w (logDeriv2 D g)) * w (logDeriv2 D g) ≤ w 2 * M ^ 2 by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' le_rfl (max_le hGOneAddSumBound hMemSpan)) hMemSpan)
  have hS : max (max (w (halfSymbol D δ g x)) (w (halfSymbol D δ g y)))
      (max (w (logDeriv2 D g)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y)))) ≤ M := by
    refine max_le (max_le ?_ ?_) (max_le hMemSpan (max_le hxM hyAux4))
    · rcases hg with rfl | rfl
      · rw [hGrowthLe3, map_zero]; exact zero_le
      · rw [hanti, Valuation.map_neg]; exact hModelAux2
    · rcases hg with rfl | rfl
      · exact hModelAux2
      · rw [hGrowthLe3, map_zero]; exact zero_le
  have hB := (scaled_pair_bound_of_box_estimates hL K F D u hu w δ q h2 hap hfr g x y hg0 hx hy hNonneg6 hb).trans
    (show w 2 * w (x + y) ^ 2 * max (max (w (halfSymbol D δ g x)) (w (halfSymbol D δ g y)))
        (max (w (logDeriv2 D g)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y)))) ^ 2 ≤ w 2 * M ^ 2 by
      calc _ ≤ w 2 * 1 * M ^ 2 := by
            gcongr
            exact pow_le_one' hbw 2
        _ = w 2 * M ^ 2 := by rw [mul_one])
  have e : (1 + (x + y)) ^ 2 * quadraticSymbol D δ q g (1 + (x + y)) - (x ^ 2 * quadraticSymbol D δ q g x +
      y ^ 2 * quadraticSymbol D δ q g y + x * y * logDeriv2 D g * (logDeriv2 D x + logDeriv2 D y + logDeriv2 D g)) -
      (x + y) * logDeriv2 D g * (logDeriv2 D (x + y) - logDeriv2 D g) =
      ((1 + (x + y)) ^ 2 * quadraticSymbol D δ q g (1 + (x + y)) - (x + y) ^ 2 * quadraticSymbol D δ q g (x + y) -
        (x + y) * logDeriv2 D g * (logDeriv2 D (x + y) - logDeriv2 D g)) +
      ((x + y) ^ 2 * quadraticSymbol D δ q g (x + y) - x ^ 2 * quadraticSymbol D δ q g x - y ^ 2 * quadraticSymbol D δ q g y -
        x * y * logDeriv2 D g * (logDeriv2 D x + logDeriv2 D y + logDeriv2 D g)) := by ring
  show w _ ≤ w 2 * M ^ 2
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hA hB)

theorem box_ratio_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    logDeriv2 D (a / c) = logDeriv2 D a - logDeriv2 D c :=
  submaximal_pairing_coordinate_bound D ha hc

theorem box_ratio_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem box_ratio_product_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : logDeriv2 D (1 / g) = -logDeriv2 D g := by
  rw [box_ratio_expansion D one_ne_zero hg]
  unfold logDeriv2
  simp

theorem box_ratio_error_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : g * logDeriv2 D g = D g := by
  unfold logDeriv2
  field_simp

theorem ratio_error_field_identity {F : Type} [Field F]
    (x y hMembership hySpec hLocalFormula hRegular N pairedRowProduct BinaryField hFixed13 ySecond sumFirst sumSecond xSecond2 : F)
    (hP : 1 + (x + y) ≠ 0) (hs : x + y ≠ 0)
    (hSumRel2 : (1 + (x + y)) * hLocalFormula = x * hMembership + y * hySpec) (toHeightOne : (x + y) * hRegular =
        x * hMembership + y * hySpec)
    (hyx : xSecond2 = N) :
    x * pairedRowProduct / (-(1 + (x + y))) ^ 2 + hySpec * (hMembership - hySpec + hLocalFormula) / -(1 + (x + y)) -
      (x * BinaryField + (hySpec - hLocalFormula) * (hMembership - hySpec + -hLocalFormula)) =
    -(2 * (hySpec * (hMembership - hySpec) * (1 + y) / (1 + (x + y)) ^ 2))
      - 2 * (x * (N * (x * y + x + y) - hMembership ^ 2 * (x * y + 1) + hMembership * hySpec * (y + 2)
        - hySpec ^ 2 * (x * y + y + 2)) / (1 + (x + y)) ^ 2)
      + x / (1 + (x + y)) ^ 2 * (pairedRowProduct - (N + hMembership ^ 2 + hySpec ^ 2))
      - x * (BinaryField - (N - sumFirst - sumSecond + hLocalFormula ^ 2))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * sumFirst - (x ^ 2 * hFixed13 + y ^ 2 * N
        + x * y * hMembership * (hMembership + hySpec + hMembership)) - (x + y) * hMembership * (hRegular - hMembership))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * sumSecond - (x ^ 2 * xSecond2 + y ^ 2 * ySecond
        + x * y * hySpec * (hMembership + hySpec + hySpec)) - (x + y) * hySpec * (hRegular - hySpec))
      + x ^ 3 / (1 + (x + y)) ^ 2 * (hFixed13 - hMembership ^ 2)
      + x * y ^ 2 / (1 + (x + y)) ^ 2 * (ySecond - hySpec ^ 2) := by
  have e1 : hLocalFormula = (x * hMembership + y * hySpec) / (1 + (x + y)) := by
    rw [eq_div_iff hP]; linear_combination hSumRel2
  have e2 : hRegular = (x * hMembership + y * hySpec) / (x + y) := by
    rw [eq_div_iff hs]; linear_combination toHeightOne
  subst hyx
  rw [e1, e2]
  have hn : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP
  field_simp
  ring

theorem scaled_error_bound_of_mul_bound {a s e c m t : Γ} (ha : a ≤ s) (he : e ≤ c * m)
    (ht : c * (s * m) ≤ t) : a * e ≤ t :=
  calc a * e ≤ s * (c * m) := mul_le_mul' ha he
    _ = c * (s * m) := mul_left_comm _ _ _
    _ ≤ t := ht

theorem ratio_error_bound_of_box_estimates : QuadraticSymbolBounds → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y r : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → 1 + x + y + r = 0 →
    w ((x * quadraticSymbol D δ q (-y) (-x) / r ^ 2 + logDeriv2 D y * (logDeriv2 D (x / y) + logDeriv2 D r) / r) -
      (x * quadraticSymbol D δ q (-y / r) (-x / r) + logDeriv2 D (y / r) * (logDeriv2 D (x / y) + logDeriv2 D (1 / r)))) ≤
      w 2 * max (w (logDeriv2 D y) * w (logDeriv2 D x - logDeriv2 D y)) (w x * max (w (halfSymbol D δ x y))
          (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y r hx hy hx1 hy1 hb hr
  obtain ⟨hsym, hN, -, -⟩ := pair_relation_of_box_estimates hL K F D u hu w δ q h2 hap hfr
  have hD := nonzero_pair_bound_of_box_estimates hL K F D u hu w δ q h2 hap hfr x y hx hy
  have hE := pair_ratio_bound_of_box_estimates hL K F D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have hGAtX := pair_error_bound_of_box_estimates hL K F D u hu w δ q h2 hap hfr x y x hx hy hx1 hy1 hb (Or.inl rfl)
  have hyEq3 := pair_error_bound_of_box_estimates hL K F D u hu w δ q h2 hap hfr x y y hx hy hx1 hy1 hb (Or.inr rfl)
  have hSqLe := (hL K F D u hu w δ q h2 hap hfr x x x hx hx hx).2.2.1
  have hBoxLeft := (hL K F D u hu w δ q h2 hap hfr y y y hy hy hy).2.2.1
  have hNM : w (quadraticSymbol D δ q x y) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) ^ 2 :=
    hN x y hx hy
  set M := max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) with hM
  have hxy1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hP1 : w (1 + (x + y)) = 1 := Valuation.map_one_add_of_lt w hxy1
  have hP0 : 1 + (x + y) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hs0 : x + y ≠ 0 := fun h => by
    rw [h, map_zero] at hb
    exact hx ((Valuation.zero_iff w).1
      (le_antisymm ((le_max_left (w x) (w y)).trans hb.symm.le) zero_le))
  obtain rfl : r = -(1 + (x + y)) := by linear_combination hr
  have hPrimePowLe : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP0
  rw [neg_div_neg_eq y, neg_div_neg_eq x, box_ratio_expansion D hy hPrimePowLe,
    box_ratio_product_identity D hPrimePowLe, box_ratio_difference_identity, box_ratio_expansion D hx hy]
  have hSumRel2 : (1 + (x + y)) * logDeriv2 D (1 + (x + y)) = x * logDeriv2 D x + y * logDeriv2 D y := by
    rw [box_ratio_error_identity D hP0, box_ratio_error_identity D hx, box_ratio_error_identity D hy,
      map_add, map_add, Derivation.map_one_eq_zero, zero_add]
  have toHeightOne : (x + y) * logDeriv2 D (x + y) = x * logDeriv2 D x + y * logDeriv2 D y := by
    rw [box_ratio_error_identity D hs0, box_ratio_error_identity D hx, box_ratio_error_identity D hy,
      map_add]
  rw [ratio_error_field_identity x y (logDeriv2 D x) (logDeriv2 D y) (logDeriv2 D (1 + (x + y))) (logDeriv2 D (x + y))
    (quadraticSymbol D δ q x y) (quadraticSymbol D δ q (-y) (-x))
    (quadraticSymbol D δ q (y / (1 + (x + y))) (x / (1 + (x + y)))) (quadraticSymbol D δ q x x) (quadraticSymbol D δ q y y)
    (quadraticSymbol D δ q x (1 + (x + y))) (quadraticSymbol D δ q y (1 + (x + y))) (quadraticSymbol D δ q y x)
    hP0 hs0 hSumRel2 toHeightOne (hsym y x)]
  have hwx : w x ≤ 1 := hx1.le
  have hwy : w y ≤ 1 := hy1.le
  have hWeightAux4 : w 2 ≤ 1 := h2.le
  have hxBound6 : w (logDeriv2 D x) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hyBound : w (logDeriv2 D y) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hP4 : w ((1 + (x + y)) ^ 2) = 1 := by rw [Valuation.map_pow, hP1, one_pow]
  have hT : w 2 * (w x * M ^ 2) ≤
      w 2 * max (w (logDeriv2 D y) * w (logDeriv2 D x - logDeriv2 D y)) (w x * M ^ 2) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have hNonnegAux3 : w (1 + y) ≤ 1 := w.map_add_le w.map_one.le hwy
  have hsq : ∀ a b : F, w a ≤ M → w b ≤ M → w (a * b) ≤ M ^ 2 := fun a b ha hb' => by
    rw [Valuation.map_mul, sq]; exact mul_le_mul' ha hb'
  have hSqrtNonneg : ∀ a : F, w a ≤ M → w (a ^ 2) ≤ M ^ 2 := fun a ha => by
    rw [sq]; exact hsq a a ha ha
  have hR : w (quadraticSymbol D δ q x y * (x * y + x + y) - logDeriv2 D x ^ 2 * (x * y + 1) +
      logDeriv2 D x * logDeriv2 D y * (y + 2) - logDeriv2 D y ^ 2 * (x * y + y + 2)) ≤ M ^ 2 := by
    have one_le_I_two : w (x * y) ≤ 1 := by rw [Valuation.map_mul]; exact mul_le_one' hwx hwy
    refine w.map_sub_le (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one hNM (w.map_add_le (w.map_add_le one_le_I_two hwx) hwy)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hSqrtNonneg _ hxBound6) (w.map_add_le one_le_I_two w.map_one.le)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hsq _ _ hxBound6 hyBound) (w.map_add_le hwy hWeightAux4)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hSqrtNonneg _ hyBound) (w.map_add_le (w.map_add_le one_le_I_two hwy) hWeightAux4)
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_div, hP4, div_one, Valuation.map_mul,
      Valuation.map_mul]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' hNonnegAux3).trans (le_max_left _ _))
  · rw [Valuation.map_mul, Valuation.map_div, hP4, div_one, Valuation.map_mul]
    exact le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hR)) hT
  · rw [Valuation.map_mul, Valuation.map_div, hP4, div_one]
    exact scaled_error_bound_of_mul_bound le_rfl hD hT
  · rw [Valuation.map_mul]
    exact scaled_error_bound_of_mul_bound le_rfl hE hT
  · rw [Valuation.map_mul, Valuation.map_div, hP4, div_one]
    exact scaled_error_bound_of_mul_bound le_rfl hGAtX hT
  · rw [Valuation.map_mul, Valuation.map_div, hP4, div_one]
    exact scaled_error_bound_of_mul_bound le_rfl hyEq3 hT
  · rw [Valuation.map_mul, Valuation.map_div, hP4, div_one, Valuation.map_pow, pow_succ]
    exact scaled_error_bound_of_mul_bound (mul_le_of_le_one_left' (pow_le_one' hwx 2))
      (hSqLe.trans (mul_le_mul' le_rfl (pow_le_pow_left' hxBound6 2))) hT
  · rw [Valuation.map_mul, Valuation.map_div, hP4, div_one, Valuation.map_mul]
    exact scaled_error_bound_of_mul_bound (mul_le_of_le_one_right' (by
        rw [Valuation.map_pow]; exact pow_le_one' hwy 2))
      (hBoxLeft.trans (mul_le_mul' le_rfl (pow_le_pow_left' hyBound 2))) hT

theorem submaximal_uncontrolled_reduction : Val fun D u w _ _ => o153732 D w u < f670928 D w u → ¬ LocalConfiguration D w u →
    w (u 0) < n746359 w u → w (u 1) < n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    u 0 / u 3 ≠ 0 ∧ u 1 / u 3 ≠ 0 ∧ w (u 0 / u 3) < 1 ∧ w (u 1 / u 3) < 1 ∧
    w (u 0 / u 3 + u 1 / u 3) = max (w (u 0 / u 3)) (w (u 1 / u 3)) ∧
    1 + u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = 0 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hTLe
  have huThreeNeZero : u 3 ≠ 0 := hu.ne 3
  have hPowBound : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 huThreeNeZero
  have hd : ∀ a : F, w (a / u 3) = w a / w (u 3) := fun a => map_div₀ w a (u 3)
  have hlt : ∀ a : F, w a < w (u 3) → w (a / u 3) < 1 := fun a ha => by
    rw [hd, div_lt_one₀ (zero_lt_iff.2 hPowBound)]
    exact ha
  have hmono : Monotone fun t : Γ => t / w (u 3) := fun s t hst => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left hst _
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hmax : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    have hLogBound9 : w (u 0 + u 1) < w (u 3) := by
      rw [hTLe]
      exact lt_of_le_of_lt hle (max_lt h0 h1)
    have hControl4 : w (u 1) ≤ w (u 0 + u 1) := by
      by_contra hc
      exact hN ⟨hnn, lt_of_not_ge hc, hLogBound9⟩
    rcases lt_or_ge (w (u 1)) (w (u 0)) with hc | hc
    · rw [Valuation.map_add_eq_of_lt_left w hc, max_eq_left hc.le]
    · rw [max_eq_right hc]
      exact le_antisymm (hle.trans (max_eq_right hc).le) hControl4
  refine ⟨div_ne_zero (hu.ne 0) huThreeNeZero, div_ne_zero (hu.ne 1) huThreeNeZero, hlt _ (by rw [hTLe]; exact h0),
    hlt _ (by rw [hTLe]; exact h1), ?_, ?_⟩
  · rw [← add_div, hd, hd, hd, hmax]
    exact hmono.map_max
  · field_simp
    linear_combination hsum

theorem swapped_auxiliary_field_identity {F : Type} [Field F] (a0 a2 a3 f1 f2 one_le_I_one three_le_two_pow_I_one
    one_le_Co K_mul_Co_le_first_aux_constant first_cubic_bound_le_no : F)
    (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) :
    (a0 * f1 / a2 ^ 2 + one_le_I_one * (three_le_two_pow_I_one + one_le_Co) / a2) - (a0 * f2 / a3 ^ 2 +
        K_mul_Co_le_first_aux_constant * (three_le_two_pow_I_one + first_cubic_bound_le_no) / a3) =
      ((a0 / a3 * f1 / (a2 / a3) ^ 2 + one_le_I_one * (three_le_two_pow_I_one + one_le_Co) / (a2 / a3)) -
        (a0 / a3 * f2 + K_mul_Co_le_first_aux_constant * (three_le_two_pow_I_one + first_cubic_bound_le_no))) / a3 := by
  field_simp

theorem swapped_coordinate_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (h23 : w (u 2) = w (u 3)) (H : F) :
    nu2 w u (H / u 3) = (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w H ^ 7) ^ 7 := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have e : (∏ i, u i) ^ 2 * (H / u 3) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * H ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hr : w (u 2 / u 3) = 1 := by
    rw [Valuation.map_div, h23]
    exact div_self ((Valuation.ne_zero_iff w).2 h3)
  unfold nu2
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hr, one_pow, mul_one]

theorem auxiliary_bound_of_two_three_eq_sup : Val fun D u w δ q => w (u 2) = n746359 w u → w (u 3) = n746359 w u → ∀ W : Γ,
    w ((u 0 / u 3 * quadraticSymbol D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) / (u 2 / u 3) ^ 2 +
        logDeriv2 D (u 1 / u 3) * (logDeriv2 D (u 0 / u 3 / (u 1 / u 3)) + logDeriv2 D (u 2 / u 3)) / (u 2 / u 3)) -
      (u 0 / u 3 * quadraticSymbol D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) +
        logDeriv2 D (u 1 / u 3 / (u 2 / u 3)) * (logDeriv2 D (u 0 / u 3 / (u 1 / u 3)) + logDeriv2 D (1 / (u 2 / u 3))))) ≤
      w 2 * W →
    nu2 w u ((u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * auxiliaryExpression D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + logDeriv2 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        sumLogDerivRatios D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
      w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hValEq23_3 hFieldData5 W hW
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have a0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := rfl
  have a1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := rfl
  have a2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := rfl
  have a3 : (u ∘ Equiv.swap 2 3) 3 = u 2 := rfl
  have e1 : auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) = quadraticSymbol D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) := by
    show quadraticSymbol D δ q (-u 1 / u 3) (-u 0 / u 3) = _
    rw [neg_div, neg_div]
  have e2 : sumLogDerivRatios D u = logDeriv2 D (u 0 / u 3 / (u 1 / u 3)) + logDeriv2 D (u 2 / u 3) := by
    show logDeriv2 D (u 0 / u 1) + logDeriv2 D (u 2 / u 3) = _
    congr 2
    field_simp
  have e3 : auxiliaryExpression D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      quadraticSymbol D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) := by
    show quadraticSymbol D δ q (-u 1 / u 2) (-u 0 / u 2) = _
    congr 1 <;> field_simp
  have hEstimate12 : logDeriv2 D (u 1 / u 2) = logDeriv2 D (u 1 / u 3 / (u 2 / u 3)) := by
    congr 1
    field_simp
  have hRelBound : sumLogDerivRatios D (u ∘ Equiv.swap 2 3) =
      logDeriv2 D (u 0 / u 3 / (u 1 / u 3)) + logDeriv2 D (1 / (u 2 / u 3)) := by
    show logDeriv2 D (u 0 / u 1) + logDeriv2 D (u 3 / u 2) = _
    congr 2 <;> field_simp
  rw [a0, a1, a2, a3, e1, e2, e3, hEstimate12, hRelBound, swapped_auxiliary_field_identity _ _ _ _ _ _ _ _ _ _ h2 h3,
    swapped_coordinate_valuation_bound w u hu.ne (hValEq23_3.trans hFieldData5.symm)]
  calc (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w _ ^ 7) ^ 7
      ≤ (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * (w 2 * W) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hW 7)) 7
    _ = w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
        rw [mul_pow (w 2) W 7, mul_left_comm _ (w 2 ^ 7),
          mul_pow (w 2 ^ 7), ← pow_mul]

theorem auxiliary_value_group_estimate (X Y UpperIndex yValue factor3 J pairValue2 f670928 nn s symbolOrMinorSize :
    Γ) (hX : X ≤ 1) (hYAux6 : Y ≤ s)
    (hXs : X ≤ s) (h13 : Y * yValue ^ 7 ≤ f670928) (hLt03 : X * UpperIndex ^ 7 ≤ f670928)
    (hPair2 : X * Y * factor3 ^ 7 ≤ nn)
    (hjs : X * Y * J ^ 7 ≤ symbolOrMinorSize) (hIndexJ : pairValue2 ≤ max J (max UpperIndex yValue)) :
    X * Y ^ 2 * max (yValue * factor3) (X * max pairValue2 (max UpperIndex yValue) ^ 2) ^ 7 ≤
      max (f670928 * nn) (max ((s * f670928) ^ 2) (symbolOrMinorSize ^ 2)) := by
  have hM : max pairValue2 (max UpperIndex yValue) ≤ max J (max UpperIndex yValue) := max_le hIndexJ (le_max_right _ _)
  rcases le_total (yValue * factor3) (X * max pairValue2 (max UpperIndex yValue) ^ 2) with h | h
  · rw [max_eq_right h]
    refine (mul_le_mul' le_rfl
      (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hM 2)) 7)).trans ?_
    rcases max_choice J (max UpperIndex yValue) with e | e <;> rw [e]
    · calc X * Y ^ 2 * (X * J ^ 2) ^ 7 = (X * Y * J ^ 7) ^ 2 * X ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ symbolOrMinorSize ^ 2 * 1 := mul_le_mul' (pow_le_pow_left' hjs 2) (pow_le_one' hX 6)
        _ ≤ _ := by rw [mul_one]; exact le_max_of_le_right (le_max_right _ _)
    · have hSqrtLe4 : f670928 ^ 2 * (1 * s ^ 2) ≤ max (f670928 * nn) (max ((s * f670928) ^ 2) (symbolOrMinorSize ^ 2)) := by
        rw [one_mul, mul_pow, mul_comm]; exact le_max_of_le_right (le_max_left _ _)
      rcases max_choice UpperIndex yValue with e' | e' <;> rw [e']
      · calc X * Y ^ 2 * (X * UpperIndex ^ 2) ^ 7 = (X * UpperIndex ^ 7) ^ 2 * (X ^ 6 * Y ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ f670928 ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' hLt03 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hYAux6 2))
          _ ≤ _ := hSqrtLe4
      · calc X * Y ^ 2 * (X * yValue ^ 2) ^ 7 = (Y * yValue ^ 7) ^ 2 * (X ^ 6 * X ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ f670928 ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' h13 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hXs 2))
          _ ≤ _ := hSqrtLe4
  · rw [max_eq_left h]
    calc X * Y ^ 2 * (yValue * factor3) ^ 7 = (Y * yValue ^ 7) * (X * Y * factor3 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ f670928 * nn := mul_le_mul' h13 hPair2
      _ ≤ _ := le_max_left _ _

theorem submaximal_uncontrolled_estimate : Val fun D u w δ _ => o153732 D w u < f670928 D w u → ¬ LocalConfiguration D w u →
    w (u 0) < n746359 w u → w (u 1) < n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 *
      max (w (logDeriv2 D (u 1 / u 3)) * w (logDeriv2 D (u 0 / u 3) - logDeriv2 D (u 1 / u 3)))
        (w (u 0 / u 3) * max (w (halfSymbol D δ (u 0 / u 3) (u 1 / u 3))) (max (w (logDeriv2 D (u 0 / u 3)))
            (w (logDeriv2 D (u 1 / u 3)))) ^ 2) ^ 7) ^ 7 ≤
      localValuationBound D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hTLe
  obtain ⟨hx, hy, hx1, hy1, hb, -⟩ :=
    submaximal_uncontrolled_reduction K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hTLe
  have hNonzero := hu.ne
  have hu0 := hNonzero 0
  have hu1 := hNonzero 1
  have hu3 := hNonzero 3
  have hA : n746359 w u ≠ 0 := by rw [← hTLe]; exact (Valuation.ne_zero_iff w).2 (hNonzero 3)
  have hTwoNe2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have coordWeight : ∀ (a : F) (n : ℕ), w a / n746359 w u ^ n = w (a / u 3 ^ n) := fun a n => by
    rw [map_div₀, map_pow, hTLe]
  have hPP13 : pp D w u 1 3 = w (u 1 / u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [coordWeight, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have error_zero_three_decomposition : pp D w u 0 3 = w (u 0 / u 3) * w (logDeriv2 D (u 0 / u 3)) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [coordWeight, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hPt : logDeriv2 D (u 0 / u 1) = logDeriv2 D (u 0 / u 3) - logDeriv2 D (u 1 / u 3) := by
    rw [submaximal_pairing_coordinate_bound D (hNonzero 0) (hNonzero 1), submaximal_pairing_coordinate_bound D (hNonzero 0) (hNonzero 3),
      submaximal_pairing_coordinate_bound D (hNonzero 1) (hNonzero 3)]
    ring
  have hInvBounds : pp D w u 0 1 =
      w (u 0 / u 3) * w (u 1 / u 3) * w (logDeriv2 D (u 0 / u 3) - logDeriv2 D (u 1 / u 3)) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [hPt, coordWeight, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp
  have hep : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j => by
    unfold ArithmeticCore.DiophantineExamples.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hPair01Le : pp D w u 0 1 ≤ o153732 D w u := by
    unfold ArithmeticCore.DiophantineExamples.o153732
    exact le_max_left _ _
  have hs : w (u 0 + u 1) / n746359 w u = w (u 0 / u 3 + u 1 / u 3) := by
    rw [← add_div, map_div₀, hTLe]
  have hFourK : pairMaxRatio w u = w (u 0 / u 3 + u 1 / u 3) := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [h2', hTLe, max_self, min_eq_left (max_lt h0 h1).le, hb, map_div₀, map_div₀, hTLe]
    rcases le_total (w (u 0)) (w (u 1)) with h | h
    · rw [max_eq_right h, max_eq_right (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
    · rw [max_eq_left h, max_eq_left (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
  have hs0 : w (u 0 / u 3 + u 1 / u 3) ≠ 0 := by
    refine (Valuation.ne_zero_iff w).2 ?_
    rw [← add_div]
    exact div_ne_zero (hu.off 0 1 (by decide)) (hNonzero 3)
  have hIndexJ : w (halfSymbol D δ (u 0 / u 3) (u 1 / u 3)) ≤ max (w (halfSymbol D δ (1 / (u 1 / u 3))
      (u 0 / u 3 / (u 1 / u 3)))) (max (w (logDeriv2 D (u 0 / u 3))) (w (logDeriv2 D (u 1 / u 3)))) := by
    obtain ⟨-, -, hAAux6⟩ := submaximal_block_estimate D w δ hap hTwoNe2
    have h3 := hAAux6 _ _ hx hy
    have e : halfSymbol D δ (u 0 / u 3) (u 1 / u 3) = (halfSymbol D δ (u 0 / u 3) (u 1 / u 3) -
        halfSymbol D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) +
        halfSymbol D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (h3.trans (le_max_right _ _)) (le_max_left _ _))
  have hjs : symbolOrMinorSize D w δ u = w (u 0 / u 3) * w (u 1 / u 3) *
      w (halfSymbol D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_neg hN, if_neg (ne_of_lt h0)]
    unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight
    have hac : ArithmeticCore.ValuationComplexes.swapPairs3 u =
        u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      funext i
      fin_cases i <;> rfl
    have hnA : n746359 w (ArithmeticCore.ValuationComplexes.swapPairs3 u) = n746359 w u := by rw [hac, coord_max_comp_perm6]
    have hProdBound : (∏ i, ArithmeticCore.ValuationComplexes.swapPairs3 u i) = u 0 * u 1 * u 2 * u 3 := by
      rw [Fin.prod_univ_four]
      show u 2 * u 3 * u 0 * u 1 = _
      ring
    have a1 : ArithmeticCore.ValuationComplexes.swapPairs3 u 1 = u 3 := rfl
    have a2 : ArithmeticCore.ValuationComplexes.swapPairs3 u 2 = u 0 := rfl
    have a3 : ArithmeticCore.ValuationComplexes.swapPairs3 u 3 = u 1 := rfl
    have hPair31 : u 3 / u 1 = 1 / (u 1 / u 3) := by field_simp
    have hEntry01 : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
    have key : ∀ j : F, u 0 * u 1 * u 2 * u 3 * j ^ 7 / u 3 ^ 4 =
        u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * j ^ 7 := fun j => by field_simp
    have hValEq23_2 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2', hTLe, div_self hA]
    rw [hnA, hProdBound, a1, a2, a3, hPair31, hEntry01, coordWeight, key, map_mul, map_mul, map_mul, map_pow, hValEq23_2,
      mul_one]
  have hKey5 := auxiliary_value_group_estimate (w (u 0 / u 3)) (w (u 1 / u 3)) (w (logDeriv2 D (u 0 / u 3)))
    (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 0 / u 3) - logDeriv2 D (u 1 / u 3)))
    (w (halfSymbol D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))))
    (w (halfSymbol D δ (u 0 / u 3) (u 1 / u 3))) (f670928 D w u) (o153732 D w u) (w (u 0 / u 3 + u 1 / u 3))
    (symbolOrMinorSize D w δ u) hx1.le (by rw [hb]; exact le_max_right _ _) (by rw [hb]; exact le_max_left _ _)
    (by rw [← hPP13]; exact hep 1 3) (by rw [← error_zero_three_decomposition]; exact hep 0 3)
    (by rw [← hInvBounds]; exact hPair01Le) hjs.symm.le hIndexJ
  refine (pow_le_pow_left' hKey5 7).trans ?_
  unfold ArithmeticCore.DiophantineExamples.localValuationBound
  rw [hs, hFourK]
  have e2 : w (u 0 / u 3 + u 1 / u 3) ^ 7 * f670928 D w u ^ 2 / w (u 0 / u 3 + u 1 / u 3) ^ 5 =
      (w (u 0 / u 3 + u 1 / u 3) * f670928 D w u) ^ 2 := by
    rw [show w (u 0 / u 3 + u 1 / u 3) ^ 7 = w (u 0 / u 3 + u 1 / u 3) ^ 5 *
      w (u 0 / u 3 + u 1 / u 3) ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hs0), mul_pow]
  rw [e2]
  rcases max_choice (f670928 D w u * o153732 D w u)
      (max ((w (u 0 / u 3 + u 1 / u 3) * f670928 D w u) ^ 2) (symbolOrMinorSize D w δ u ^ 2)) with e | e <;> rw [e]
  · exact le_max_of_le_left (le_max_left _ _)
  · rcases max_choice ((w (u 0 / u 3 + u 1 / u 3) * f670928 D w u) ^ 2) (symbolOrMinorSize D w δ u ^ 2)
      with e' | e' <;> rw [e']
    · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)

end fine_coordinate_estimate

theorem estimate_of_submaximal_pair : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q => o153732 D w u < f670928 D w u →
    ¬ LocalConfiguration D w u → w (u 0) < n746359 w u → w (u 1) < n746359 w u → w (u 2) = n746359 w u →
    w (u 3) = n746359 w u →
    nu2 w u ((u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * auxiliaryExpression D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + logDeriv2 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        sumLogDerivRatios D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤ w 2 ^ 49 * localValuationBound D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hTLe
  obtain ⟨hx, hy, hx1, hy1, hb, hr⟩ :=
    fine_coordinate_estimate.submaximal_uncontrolled_reduction K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hTLe
  have hH := fine_coordinate_estimate.ratio_error_bound_of_box_estimates hA.2.1 K F D u hu w δ q h2 hap hfr _ _ _ hx hy hx1 hy1 hb hr
  refine (fine_coordinate_estimate.auxiliary_bound_of_two_three_eq_sup K F D u hu w δ q h2 hap hfr h2' hTLe _ hH).trans ?_
  exact mul_le_mul' le_rfl
    (fine_coordinate_estimate.submaximal_uncontrolled_estimate K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' hTLe)

theorem fine_coordinate_estimate : LocalSymbolBounds → RadiusProperties → Val fun D u w δ q =>
    ∀ i, o153732 D w (permutePairing i u) < f670928 D w u →
    (∀ j, ¬ LocalConfiguration D w (permutePairing j u)) → w (u 0) < n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → IsAdmissibleAuxiliaryValue D w δ q u E → IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E' →
      nu2 w u (E - E') ≤ w 2 ^ 49 * localValuationBound D w δ (permutePairing i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE hEPrime
  have hle := valuation_le_coord_max2 w u
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨hAtZero, -⟩ | ⟨-, h2', hTLe, rfl⟩⟩
  · exact absurd (by rw [fine_coordinates_zero]; exact hN) (hnn 0)
  · exact absurd hAtZero (ne_of_lt h0)
  have hsum : ∀ k, w (u k) = n746359 w u → w (u 0 + u k) = n746359 w u := fun k hk => by
    rw [Valuation.map_add_eq_of_lt_right w (by rw [hk]; exact h0), hk]
  have t0 : ∀ j : Fin 3, permutePairing j u 0 = u 0 := fun j => by
    simp only [permutePairing, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm]
  have t1 : ∀ j : Fin 3, permutePairing j u 1 = u j.succ := fun j => by simp [permutePairing]
  have no_common_zero_of_rank : w (permutePairing i u 0 + permutePairing i u 1) ≠ n746359 w u := fun hj => by
    have hWitness : NondegenerateSolution D (permutePairing i u) := matched_basic_comp_perm7 D u hu _
    have hn : n746359 w (permutePairing i u) = n746359 w u := coord_max_comp_perm6 w u _
    have h' := submaximal_pairing_perm_bound D w (permutePairing i u) hWitness (hj.trans hn.symm)
    have he : f670928 D w (permutePairing i u) = f670928 D w u := pair_max_comp_perm4 D w u _
    rw [he] at h'
    exact absurd hi (not_lt.2 h')
  have hiBound3 : i = 0 := by
    by_contra hNonzero
    apply no_common_zero_of_rank
    rw [t0, t1]
    apply hsum
    fin_cases i
    · exact absurd rfl hNonzero
    · simpa using h2'
    · simpa using hTLe
  subst hiBound3
  rw [fine_coordinates_zero] at hi ⊢
  have h1 : w (u 1) < n746359 w u := by
    refine lt_of_le_of_ne (hle 1) fun h1 => no_common_zero_of_rank ?_
    rw [t0, t1]
    exact hsum _ h1
  have hNSpec2 : ¬ LocalConfiguration D w u := by simpa [fine_coordinates_zero] using hnn 0
  rcases perm_fix_zero_swap_cases σ hσ with rfl | rfl | ⟨hs1, hSum23Lt⟩
  · rcases hEPrime with ⟨hN', -⟩ | ⟨-, ⟨hAtZero, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exact absurd (by simpa using hN') hNSpec2
    · exact absurd (by simpa [coord_max_comp_perm6] using hAtZero) (ne_of_lt h0)
    · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, nu_zero2]
      exact zero_le
  · rcases hEPrime with ⟨hN', -⟩ | ⟨-, ⟨hAtZero, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exfalso
      apply hNSpec2
      refine ⟨hi, ?_, ?_⟩
      · simpa [Equiv.swap_apply_def] using hN'.2.1
      · exact (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt h0 h1)).trans_eq hTLe.symm
    · exfalso
      have e0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by simp [Equiv.swap_apply_def]
      rw [e0, coord_max_comp_perm6] at hAtZero
      exact ne_of_lt h0 hAtZero
    · exact estimate_of_submaximal_pair hA hS K F D u hu w δ q h2 hap hfr hi hNSpec2 h0 h1 h2' hTLe
  · have hσ1 : w (u (σ 1)) = n746359 w u := by
      rcases hs1 with h | h <;> rw [h]
      exacts [h2', hTLe]
    exfalso
    rcases hEPrime with ⟨hN', -⟩ | ⟨-, ⟨hAtZero, -⟩ | ⟨-, hC2Lt, hMaxAux4, -⟩⟩
    · have h' := hN'.2.1
      simp only [Function.comp_apply, hσ] at h'
      rw [hsum _ hσ1, hσ1] at h'
      exact lt_irrefl _ h'
    · simp only [Function.comp_apply, hσ, coord_max_comp_perm6] at hAtZero
      exact ne_of_lt h0 hAtZero
    · rw [coord_max_comp_perm6] at hC2Lt hMaxAux4
      simp only [Function.comp_apply] at hC2Lt hMaxAux4
      rcases hSum23Lt with h | h
      · rw [h] at hC2Lt
        exact ne_of_lt h1 hC2Lt
      · rw [h] at hMaxAux4
        exact ne_of_lt h1 hMaxAux4

end admissible_estimates_reduction

theorem admissible_estimates_reduction : AdmissibleEstimatesReduction := by
  refine admissible_estimates_reduction.reduction_of_admissible_value_bound ?_
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr E hE
  have hsup : ∀ k, normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k) ≤
      Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k) := fun k =>
    Finset.le_sup (f := fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)
  have hRightAux3 : normalizedRankWeight D w δ u ≤ Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k) := by
    simpa using hsup 0
  have hZBound2 : LocalConfiguration D w u → pairingGrowth D w δ u = localValuationBound D w δ u := fun hN =>
    (hS K F D u hu w δ q h2 hap hfr).2.2 hN.1
  refine ⟨?_, ?_⟩
  · by_cases hz : HasSubmaximalPairing D w u
    · rcases hE with ⟨hN, rfl⟩ | ⟨hnn, ⟨h0, rfl⟩ | ⟨h0, h2', hTLe, rfl⟩⟩
      · rw [hZBound2 hN, admissible_estimates_reduction.approximable_family_of_pair_bounds K F D u hu δ q]
        exact admissible_estimates_reduction.controlled_approx_initial_estimate hA hS K F D u hu w δ q h2 hap hfr hN
      · obtain ⟨i, hi⟩ := hz
        rw [admissible_estimates_reduction.symmetric_value_ne_zero hS D u hu w δ q h2 hap hfr i hi]
        exact admissible_estimates_reduction.fine_coordinate_initial_estimate hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0
      · obtain ⟨i, hi⟩ := hz
        rw [admissible_estimates_reduction.symmetric_value_ne_zero hS D u hu w δ q h2 hap hfr i hi]
        exact admissible_estimates_reduction.fine_coordinate_refined_estimate hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 h2' hTLe
    · rw [ArithmeticCore.DiophantineExamples.pairingGrowth, dif_neg hz]
      rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h0, rfl⟩ | ⟨-, h2', hTLe, rfl⟩⟩
      · exact absurd (admissible_estimates_reduction.product_compatibility_fine_coordinates D w u hN) hz
      · exact (admissible_estimates_reduction.nu_bound_of_zero_eq_sup K F D u hu w δ q h2 hap hfr h0).trans
          (pow_le_pow_left' (max_le_max le_rfl hRightAux3) 14)
      · exact (admissible_estimates_reduction.bound_of_two_three_eq_sup K F D u hu w δ q h2 hap hfr h2' hTLe).trans
          (pow_le_pow_left' (max_le_max le_rfl (hsup 2)) 14)
  · intro σ E' hσ hEPrime
    by_cases hz : HasSubmaximalPairing D w u
    · by_cases hN : LocalConfiguration D w u
      · have hExpandEq : E = hAConditions D δ q u / u 0 := by
          rcases hE with ⟨-, h⟩ | ⟨hnn, -⟩
          · exact h
          · exact absurd (by rw [admissible_estimates_reduction.fine_coordinates_zero]; exact hN) (hnn 0)
        subst hExpandEq
        obtain ⟨hGOne, hGSq⟩ := admissible_estimates_reduction.controlled_approx_perm_estimate K F D u hu w δ q h2 hap hfr hN σ hσ
        rcases hEPrime with ⟨hN', rfl⟩ | ⟨hnn', -⟩
        · rcases hGOne hN' with rfl | rfl
          · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, admissible_estimates_reduction.nu_zero2]
            exact zero_le
          · rw [hZBound2 hN]
            have h0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by
              simp [Equiv.swap_apply_of_ne_of_ne]
            rw [h0]
            exact admissible_estimates_reduction.controlled_approx_estimate hA hS K F D u hu w δ q h2 hap hfr hN
        · obtain ⟨j, hj⟩ := hGSq
          exact absurd hj (hnn' j)
      · rcases hE with ⟨hN', -⟩ | ⟨hnn, hENonneg⟩
        · exact absurd hN' hN
        · obtain ⟨i, hi⟩ := hz
          rw [admissible_estimates_reduction.symmetric_value_ne_zero hS D u hu w δ q h2 hap hfr i hi]
          rcases eq_or_lt_of_le (admissible_estimates_reduction.valuation_le_coord_max2 w u 0) with h0 | h0
          · exact admissible_estimates_reduction.fine_coordinate_auxiliary_estimate hA hS K F D u hu w δ q h2
              hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, hENonneg⟩) hEPrime
          · exact admissible_estimates_reduction.fine_coordinate_estimate hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, hENonneg⟩) hEPrime
    · rw [ArithmeticCore.DiophantineExamples.pairingGrowth, dif_neg hz]
      rcases eq_or_lt_of_le (admissible_estimates_reduction.valuation_le_coord_max2 w u 0) with h0 | h0
      · exact admissible_estimates_reduction.initial_bound_of_no_submaximal_pair hA hS K F D u hu w δ q h2 hap
          hfr hz h0 σ E E' hσ hE hEPrime
      · exact admissible_estimates_reduction.estimate_of_no_submaximal_pairing hA hS K F D u hu w δ q h2 hap
          hfr hz h0 σ E E' hσ hE hEPrime

end ArithmeticCore.DiophantineExamples
