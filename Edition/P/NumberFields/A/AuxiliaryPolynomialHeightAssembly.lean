/- Reading edition
Combines auxiliary construction hypotheses with elementary height and power estimates to
control polynomial heights using the factor (x + 2)²¹⁰.
-/

import P.NumberFields.C.CurveHeightAndGoodReductionStatements

namespace ArithmeticCore.NumberFields
open NumberField Polynomial Module AuxiliaryTheory ArithmeticCore.D HeightElimination

private lemma ht_zero {K : Type} [Field K] [NumberField K] : StatementData.ht (0 : K) = 0 := by
  simp [StatementData.ht, Height.logHeight₁_zero]

private lemma ht_neg_one {K : Type} [Field K] [NumberField K] : StatementData.ht (-1 : K) = 0 := by
  simp [StatementData.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ StatementData.ht x := by
  unfold StatementData.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_nat_cast_le16 {K : Type} [Field K] [NumberField K] (n : ℕ) : StatementData.ht (n : K) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := Height.logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    NumberField.totalWeight_eq_finrank, mul_zero, add_zero] at hsum
  unfold StatementData.ht
  rw [div_le_iff₀ hd]
  calc Height.logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := hsum
    _ ≤ finrank ℚ K * n := by gcongr; exact Real.log_le_self (Nat.cast_nonneg n)
    _ = n * finrank ℚ K := mul_comm _ _

private lemma source_hp_nat_cast_mul_X_pow_le2 {K : Type} [Field K] [NumberField K] (l k : ℕ) :
    multivariateCoeffHeightSum (MvPolynomial.C (l : K) * MvPolynomial.X (0 : Fin 2) ^ k) ≤ l := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, multivariateCoeffHeightSum,
    MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simpa [MvPolynomial.coeff_monomial] using ht_nat_cast_le16 (K := K) l

private lemma one_le_field_constant (K : Type) [Field K] [NumberField K] : 1 ≤ fieldConstant2 K := by
  have h1 : 0 ≤ Real.log (finrank ℚ K) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ logRootDiscriminant K := by
    unfold logRootDiscriminant
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  unfold fieldConstant2
  linarith

private lemma fourteen_mul_pow_eight_add_le_pow_ten (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma pow_add_pow_le_pow_of_two_le (X : ℝ) (hX : 2 ≤ X) {a b n : ℕ} (hab : b ≤ a) (han : a + 1 ≤ n) :
    X ^ a + X ^ b ≤ X ^ n := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ n := pow_le_pow_right₀ hX1 han
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma pow_mul_add_one_le_succ_pow_mul (X Y : ℝ) (k : ℕ) (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    X ^ k * Y + 1 ≤ X ^ (k + 1) * Y := by
  have h1 : 1 ≤ X ^ k * Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hY
  have h2 : 2 * (X ^ k * Y) ≤ X * (X ^ k * Y) := by gcongr
  have h3 : X * (X ^ k * Y) = X ^ (k + 1) * Y := by ring
  linarith

private lemma height_sum_le_pow_mul (x Y hg hp : ℝ) (hx : 2 ≤ x) (hY : 1 ≤ Y)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x + 2) ^ 16 * Y + 1) + (x + 2) ^ 16 * Y + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x + 2) ^ 210 * Y := by
  have hm : (14 * x ^ 8 + x + 2) ^ 14 ≤ (x + 2) ^ 140 := by
    calc (14 * x ^ 8 + x + 2) ^ 14 ≤ ((x + 2) ^ 10) ^ 14 :=
          pow_le_pow_left₀ (by positivity) (fourteen_mul_pow_eight_add_le_pow_ten x hx) 14
      _ = (x + 2) ^ 140 := by rw [← pow_mul]
  generalize hXEq10 : x + 2 = X at hm hg' ⊢
  have hX : 4 ≤ X := by linarith
  have h12 : X ^ 12 + 1 ≤ X ^ 13 := by
    have := pow_mul_add_one_le_succ_pow_mul X 1 12 (by linarith) le_rfl
    simpa using this
  have hΛ := pow_mul_add_one_le_succ_pow_mul X Y 16 (by linarith) hY
  have hL : X ^ 12 * (X ^ 16 * Y + 1) + X ^ 16 * Y + 1 ≤ X ^ 13 * (X ^ 17 * Y) := by
    have e : X ^ 12 * (X ^ 16 * Y + 1) + X ^ 16 * Y + 1 = (X ^ 12 + 1) * (X ^ 16 * Y + 1) := by ring
    rw [e]
    exact mul_le_mul h12 hΛ (by positivity) (by positivity)
  have hG : hg ≤ X ^ 170 * Y := by
    have h1 := mul_le_mul hm hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 17 * Y)) = X ^ 170 * Y := by ring
    linarith
  have hP : hp ≤ X ^ 5 * Y := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * Y := le_mul_of_one_le_right (by positivity) hY
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := pow_add_pow_le_pow_of_two_le X (by linarith) (a := 170) (b := 5) (n := 210) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Y)
  linarith

private lemma pow_mul_height_add_one_le (x H F : ℝ) (hx : 2 ≤ x) (hH : 0 ≤ H) (hF : 1 ≤ F) :
    (x + 2) ^ 6 * (H + 1) ≤ (x + 2) ^ 210 * (H + F) := by
  have hX : 1 ≤ x + 2 := by linarith
  exact mul_le_mul (pow_le_pow_right₀ hX (by norm_num)) (by linarith) (by linarith) (by positivity)

private lemma pow_mul_height_add_le_of_bound (x H F t : ℝ) (hx : 2 ≤ x) (hH : 0 ≤ H) (hF : 1 ≤ F)
    (ht : t ≤ (x + 2) ^ 16 * (H + F) + 1) :
    (x + 2) ^ 6 * (H + 1 + t) ≤ (x + 2) ^ 210 * (H + F) := by
  generalize hXEq10 : x + 2 = X at ht ⊢
  have hX : 4 ≤ X := by linarith
  have hY : 1 ≤ H + F := by linarith
  have hSixteenLe : 2 ≤ X ^ 16 := by
    calc (2 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hSixteenBound : 2 * (H + F) ≤ X ^ 16 * (H + F) := mul_le_mul_of_nonneg_right hSixteenLe (by linarith)
  have h2 : 2 * (X ^ 16 * (H + F)) ≤ X * (X ^ 16 * (H + F)) := by gcongr; linarith
  have e : X * (X ^ 16 * (H + F)) = X ^ 17 * (H + F) := by ring
  have hs : H + 1 + t ≤ X ^ 17 * (H + F) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ X ^ 6)
  have e2 : X ^ 6 * (X ^ 17 * (H + F)) = X ^ 23 * (H + F) := by ring
  have h3 : X ^ 23 * (H + F) ≤ X ^ 210 * (H + F) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem auxiliary_bound_of_extension_data : planeToCurveTransferReduction := by
  intro hExtension hU hGBound hCF hIndep hStandard δ K _ _ i G H hWeight hLargeHeight hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, hHomogeneous, hg2, hGenusAux, hPeriod⟩ := hExtension δ K i G H hWeight hLargeHeight hH
  obtain ⟨A, hA, hTauAux3⟩ := hGBound K δ _ M i Ω C y hgen
  have hValueProperty : C.IsGoodGenerator (PlaneModel2.value2 ((algebraMap PlaneModel2.AlgNumbers Ω).comp i) C.t y A /
      PlaneModel2.value2 ((algebraMap PlaneModel2.AlgNumbers Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := hTauAux3
  set f : 𝓞 K →+* PlaneModel2.AlgNumbers := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set mappedDelta : PlaneModel2.AlgNumbers[X] := M.Δ.map f with hDeltaRat
  have hMappedNe : mappedDelta ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset PlaneModel2.AlgNumbers := mappedDelta.roots.toFinset with hS
  have hRamifiedMem : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e hOver he
    have h0 := (hU K δ _ M i Ω C y v b e hgen hOver he).1
    simp only [PlaneModel2.value2, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots hMappedNe, IsRoot.def, hDeltaRat, eval_map]
    exact h0
  have hDeltaDeg : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have hCardS : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' mappedDelta).trans ((natDegree_map_le (f := f)).trans hDeltaDeg))
  obtain ⟨combo, l, hl, hnorm⟩ := hIndep Ω C g _ S hg2 hGenusAux hHomogeneous hValueProperty hRamifiedMem
  have hDegLeDelta : C.coveringDegree ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := combo.trans hDegLeDelta
  have hl' : l ≤ 2 * δ ^ 4 := by
    calc l ≤ S.card * C.coveringDegree := hl
      _ ≤ 2 * δ ^ 3 * δ := Nat.mul_le_mul hCardS hDegLeDelta
      _ = 2 * δ ^ 4 := by ring
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', hEvalEq, hhLeG, hRoot, hPoint⟩ :=
    hCF K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C y A hgen hA hnm hValueProperty.1
  have ha : 2 * δ * (14 * δ ^ 8) = 28 * δ ^ 9 := by ring
  rw [ha] at hEvalEq
  have hOneLeBound : 1 ≤ 28 * δ ^ 9 := by have := Nat.one_le_pow 9 δ (by omega); omega
  have hStd := hStandard K i Ω C _ (28 * δ ^ 9) l G' hOneLeBound combo hEvalEq hValueProperty.2.1 hRoot hnorm
  have hx2 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have hF := one_le_field_constant K
  have hHNonneg : 0 ≤ H := (ht_nonneg _).trans (hH 0)
  refine ⟨C.coveringDegree, hDegLeDelta, G', 0, -1, _, hStd, ?_, ?_⟩
  · unfold inputHeight
    rw [ht_zero, ht_neg_one]
    have hp := source_hp_nat_cast_mul_X_pow_le2 (K := K) l (28 * δ ^ 9 - 1)
    have hlBound : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at hhLeG
    exact height_sum_le_pow_mul δ (H + fieldConstant2 K) _ _ hx2 (by linarith) hhLeG (hp.trans hlBound)
  · intro P hP j
    rcases hPeriod P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (pow_mul_height_add_one_le _ _ _ hx2 hHNonneg hF))
    · rcases hPoint t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (pow_mul_height_add_le_of_bound _ _ _ _ hx2 hHNonneg hF h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end ArithmeticCore.NumberFields
