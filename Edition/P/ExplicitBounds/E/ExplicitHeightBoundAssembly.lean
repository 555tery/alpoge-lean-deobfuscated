/- Reading edition
Combines a monic model, an adapted generator and a norm bound to obtain a weighted
equation with data height at most (δd + 2)^200(H + 1) and a pointwise height alternative.
-/

import P.ExplicitBounds.F.FunctionFieldModelReductionStatements

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

private lemma ht_zero {K : Type} [Field K] [NumberField K] : StatementData.ht (0 : K) = 0 := by
  simp [StatementData.ht, Height.logHeight₁_zero]

private lemma ht_neg_one {K : Type} [Field K] [NumberField K] : StatementData.ht (-1 : K) = 0 := by
  simp [StatementData.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ StatementData.ht x := by
  unfold StatementData.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_nat_cast_le3 {K : Type} [Field K] [NumberField K] (n : ℕ) :
    StatementData.ht (n : K) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := Height.logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    NumberField.totalWeight_eq_finrank, mul_zero, add_zero] at hsum
  unfold StatementData.ht
  rw [div_le_iff₀ hd]
  calc Height.logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := hsum
    _ ≤ finrank ℚ K * n := by gcongr; exact Real.log_le_self (Nat.cast_nonneg n)
    _ = n * finrank ℚ K := mul_comm _ _

private lemma sourceHP_natCast_mul_X_pow_le {K : Type} [Field K] [NumberField K] (l k : ℕ) :
    multivariateCoeffHeightSum (MvPolynomial.C (l : K) * MvPolynomial.X (0 : Fin 2) ^ k) ≤ l := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, multivariateCoeffHeightSum,
    MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simpa [MvPolynomial.coeff_monomial] using ht_nat_cast_le3 (K := K) l

private lemma degree_growth_le_tenth_power (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma scaled_base_lower_bounds (x degree8 : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ degree8) :
    x + 2 ≤ x * degree8 + 2 ∧ 4 ≤ x * degree8 + 2 := by
  have : 0 ≤ x * (degree8 - 1) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

private lemma add_pow_le_pow_two_hundred (X : ℝ) (hX : 2 ≤ X) {a b : ℕ} (hab : b ≤ a) (hac : a + 1 ≤ 200) :
    X ^ a + X ^ b ≤ X ^ 200 := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ 200 := pow_le_pow_right₀ hX1 hac
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma power_fourteen_add_one_le (X h : ℝ) (hX : 2 ≤ X) (hh : 0 ≤ h) :
    X ^ 14 * (h + 1) + 1 ≤ X ^ 15 * (h + 1) := by
  have h1 : 1 ≤ X ^ 14 * (h + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have h2 : 2 * (X ^ 14 * (h + 1)) ≤ X * (X ^ 14 * (h + 1)) := by gcongr
  have h3 : X * (X ^ 14 * (h + 1)) = X ^ 15 * (h + 1) := by ring
  linarith

private lemma degree_growth_pow_fourteen_le (x X : ℝ) (hx : 2 ≤ x) (hXAddTwoLe : x + 2 ≤ X) : (14 * x ^ 8 + x + 2) ^ 14 ≤
    X ^ 140 := by
  have h1 : 14 * x ^ 8 + x + 2 ≤ X ^ 10 :=
    (degree_growth_le_tenth_power x hx).trans (pow_le_pow_left₀ (by linarith) hXAddTwoLe 10)
  calc (14 * x ^ 8 + x + 2) ^ 14 ≤ (X ^ 10) ^ 14 := pow_le_pow_left₀ (by positivity) h1 14
    _ = X ^ 140 := by rw [← pow_mul]

private lemma power_twelve_add_one_le (x X : ℝ) (hx : 2 ≤ x) (hXAddTwoLe : x + 2 ≤ X) : (x + 2) ^ 12 + 1 ≤
    X ^ 13 := by
  have h1 : (x + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) hXAddTwoLe 12
  have h2 : 2 * X ^ 12 ≤ X * X ^ 12 := by gcongr; linarith
  have h3 : 1 ≤ X ^ 12 := one_le_pow₀ (by linarith)
  have h4 : X * X ^ 12 = X ^ 13 := by ring
  linarith

private lemma combined_polynomial_height_le (x degree8 h hg hp : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ degree8) (hh : 0 ≤ h)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x * degree8 + 2) ^ 14 * (h + 1) + 1) + (x * degree8 + 2) ^ 14 * (h + 1) + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x * degree8 + 2) ^ 200 * (h + 1) := by
  obtain ⟨hXAddTwoLe, hFourLe11⟩ := scaled_base_lower_bounds x degree8 hx hd
  generalize x * degree8 + 2 = X at hXAddTwoLe hFourLe11 hg' ⊢
  have hOneLeH4 : 1 ≤ h + 1 := by linarith
  have hL : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1 ≤
      X ^ 13 * (X ^ 15 * (h + 1)) := by
    have e : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1
        = ((x + 2) ^ 12 + 1) * (X ^ 14 * (h + 1) + 1) := by ring
    rw [e]
    exact mul_le_mul (power_twelve_add_one_le x X hx hXAddTwoLe) (power_fourteen_add_one_le X h (by linarith) hh) (by positivity)
      (by positivity)
  have hG : hg ≤ X ^ 168 * (h + 1) := by
    have h1 := mul_le_mul (degree_growth_pow_fourteen_le x X hx hXAddTwoLe) hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 15 * (h + 1))) = X ^ 168 * (h + 1) := by ring
    linarith
  have hP : hp ≤ X ^ 5 * (h + 1) := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * (h + 1) := le_mul_of_one_le_right (by positivity) hOneLeH4
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := add_pow_le_pow_two_hundred X (by linarith) (a := 168) (b := 5) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h + 1)
  linarith

private lemma sixth_power_height_le_two_hundredth_power (x degree8 h : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ degree8) (hh : 0 ≤ h) :
    (x + 2) ^ 6 * (h + 1) ≤ (x * degree8 + 2) ^ 200 * (h + 1) := by
  obtain ⟨hXAddTwoLe, hFourLe11⟩ := scaled_base_lower_bounds x degree8 hx hd
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact (pow_le_pow_left₀ (by linarith) hXAddTwoLe 6).trans (pow_le_pow_right₀ (by linarith) (by norm_num))

private lemma height_with_parameter_le (x degree8 h t : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ degree8) (hh : 0 ≤ h) (hTNonneg3 : 0 ≤ t)
    (ht : t ≤ (x * degree8 + 2) ^ 14 * (h + 1) + 1) :
    (x + 2) ^ 6 * (h + 1 + t) ≤ (x * degree8 + 2) ^ 200 * (h + 1) := by
  obtain ⟨hXAddTwoLe, hFourLe11⟩ := scaled_base_lower_bounds x degree8 hx hd
  generalize x * degree8 + 2 = X at hXAddTwoLe hFourLe11 ht ⊢
  have hΛ := power_fourteen_add_one_le X h (by linarith) hh
  have hOneLeH4 : h + 1 ≤ X ^ 15 * (h + 1) := le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by linarith))
  have hTwoMul : 2 * (X ^ 15 * (h + 1)) ≤ X * (X ^ 15 * (h + 1)) := by gcongr; linarith
  have e : X * (X ^ 15 * (h + 1)) = X ^ 16 * (h + 1) := by ring
  have hs : h + 1 + t ≤ X ^ 16 * (h + 1) := by linarith
  have hPowSix : (x + 2) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (by linarith) hXAddTwoLe 6
  have h1 := mul_le_mul hPowSix hs (by positivity) (by positivity)
  have e2 : X ^ 6 * (X ^ 16 * (h + 1)) = X ^ 22 * (h + 1) := by ring
  have h2 : X ^ 22 * (h + 1) ≤ X ^ 200 * (h + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem weighted_model_of_auxiliary_results : polynomialDataFromModelBounds := by
  intro hInitialModelExists hU hAdaptedGeneratorExists hCF hShiftedNormDenominators hDataOfNormDenominators δ
      K _ _ i G H hTotalDegreeLe hIrreducibleGenusAtLeastTwo hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, hSimplePolesAtInfinity, hg2, hGenusAux, hInitialPointAlternatives⟩ :=
      hInitialModelExists δ K i G H hTotalDegreeLe hIrreducibleGenusAtLeastTwo hH
  obtain ⟨A, hA, hValueProperty2⟩ := hAdaptedGeneratorExists K δ _ M i Ω C y hgen
  have hAdaptedQuotient : C.isAdaptedGenerator (evalBivariate ((algebraMap AlgNumbers Ω).comp i) C.t y A /
      evalBivariate ((algebraMap AlgNumbers Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := hValueProperty2
  set f : 𝓞 K →+* AlgNumbers := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set mappedDelta : AlgNumbers[X] := M.Δ.map f with hMappedDeltaDef
  have hMappedNe : mappedDelta ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset AlgNumbers := mappedDelta.roots.toFinset with hS
  have hRamifiedMem : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e hOver he
    have h0 := (hU K δ _ M i Ω C y v b e hgen hOver he).1
    simp only [evalBivariate, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots hMappedNe, IsRoot.def, hMappedDeltaDef, eval_map]
    exact h0
  have hDeltaDeg : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have hCardS : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' mappedDelta).trans
        ((natDegree_map_le (f := f)).trans hDeltaDeg))
  obtain ⟨hTwoLeCoveringDegree, l, hl, hnorm⟩ := hShiftedNormDenominators Ω C g _ S hg2 hGenusAux
      hSimplePolesAtInfinity hAdaptedQuotient hRamifiedMem
  have hDegLeDelta : C.coveringDegree ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := hTwoLeCoveringDegree.trans hDegLeDelta
  have hl' : l ≤ 2 * δ ^ 4 := by
    calc l ≤ S.card * C.coveringDegree := hl
      _ ≤ 2 * δ ^ 3 * δ := Nat.mul_le_mul hCardS hDegLeDelta
      _ = 2 * δ ^ 4 := by ring
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', hWeightedMonicForm, hCoeffHeightSumLe, hQuotientSatisfiesEquation, hSpecializationAlternatives⟩ :=
    hCF K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C y A hgen hA hnm hAdaptedQuotient.1
  have ha : 2 * δ * (14 * δ ^ 8) = 28 * δ ^ 9 := by ring
  rw [ha] at hWeightedMonicForm
  have hOneLeBound : 1 ≤ 28 * δ ^ 9 := by have := Nat.one_le_pow 9 δ (by omega); omega
  have hWeightedCurveData := hDataOfNormDenominators K i Ω C _ (28 * δ ^ 9) l G' hOneLeBound hTwoLeCoveringDegree
      hWeightedMonicForm hAdaptedQuotient.2.1 hQuotientSatisfiesEquation hnorm
  have hx2 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have hFinrankOne : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hHNonneg : 0 ≤ H := (ht_nonneg _).trans (hH 0)
  refine ⟨C.coveringDegree, hDegLeDelta, G', 0, -1, _, hWeightedCurveData, ?_, ?_⟩
  · rw [ht_zero, ht_neg_one]
    have hp := sourceHP_natCast_mul_X_pow_le (K := K) l (28 * δ ^ 9 - 1)
    have hlBound : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at hCoeffHeightSumLe
    exact combined_polynomial_height_le δ (finrank ℚ K) H _ _ hx2 hFinrankOne hHNonneg hCoeffHeightSumLe (hp.trans hlBound)
  · intro P hP j
    rcases hInitialPointAlternatives P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (sixth_power_height_le_two_hundredth_power _ _ _ hx2 hFinrankOne hHNonneg))
    · rcases hSpecializationAlternatives t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (height_with_parameter_le _ _ _ _ hx2 hFinrankOne hHNonneg (ht_nonneg t₀) h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end ArithBounds.FunctionFieldReduction
