/- Reading edition
Combines logarithmic house estimates with polynomial induction and denominator clearing to
obtain specialization bounds, common denominators and conditional approximation at
infinite places.
-/

module
public import P.Vojta.F.FinitePlacesAndSmallDenominators

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure
open NumberField Module StatementData
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

section Laws
variable {F : Type} [Field F] [NumberField F]

private lemma log_house_mul_le5 (additionLawsExistIff : HouseBoundsStatement) (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := ((additionLawsExistIff F).2 x y).1

private lemma log_house_add_le (additionLawsExistIff : HouseBoundsStatement) (x y : 𝓞 F) : logHouse (x + y) ≤ max (logHouse x) (logHouse y) + 1 :=
  ((additionLawsExistIff F).2 x y).2.1

private lemma log_norm_eq_sum_places (additionLawsExistIff : HouseBoundsStatement) (x : 𝓞 F) (hx : x ≠ 0) :
    integerLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.2.1 hx

private lemma log_house_le_iff (additionLawsExistIff : HouseBoundsStatement) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    logHouse x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.2.2.1 L hL

private lemma log_house_int_cast2 (additionLawsExistIff : HouseBoundsStatement) (n : ℤ) : logHouse (n : 𝓞 F) = integerLogHeight n := ((additionLawsExistIff F).2 0 0).2.2.2.2.2.2.2.2.2 n

private lemma log_house_zero (additionLawsExistIff : HouseBoundsStatement) : logHouse (0 : 𝓞 F) = 0 := by
  have h := log_house_int_cast2 additionLawsExistIff (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  norm_num [integerLogHeight]

private lemma log_house_int_cast_le_ceil_mul (additionLawsExistIff : HouseBoundsStatement) (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    logHouse (k : 𝓞 F) ≤ (⌈integerLogHeight k⌉₊ : ℝ) * L := by
  rw [log_house_int_cast2 additionLawsExistIff]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma log_house_add_le_sum_succ_mul (additionLawsExistIff : HouseBoundsStatement) {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : logHouse A ≤ N₁ * L)
    (h₂ : logHouse B ≤ N₂ * L) (hL : 1 ≤ L) : logHouse (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  refine (log_house_add_le additionLawsExistIff A B).trans ?_
  have hFirstNonneg : 0 ≤ (N₁ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hSecondAux9 : 0 ≤ (N₂ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hm : max (logHouse A) (logHouse B) ≤ (N₁ : ℝ) * L + N₂ * L := max_le (by linarith) (by linarith)
  push_cast
  linarith

private lemma log_house_mul_le_succ_mul (additionLawsExistIff : HouseBoundsStatement) {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : logHouse A ≤ N * L) (h₂ : logHouse B ≤ L) :
    logHouse (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (log_house_mul_le5 additionLawsExistIff A B).trans ?_
  push_cast
  linarith

end Laws

section Substitution
variable {γ α R : Type} [CommRing R]

private lemma specialize_const_int (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  unfold ArithmeticCore.V.QuotientClosure.specialize
  simp

private lemma specialize_add (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  unfold ArithmeticCore.V.QuotientClosure.specialize
  simp

private lemma specialize_mul_parameter (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  unfold ArithmeticCore.V.QuotientClosure.specialize
  simp

private lemma specialize_mul_variable (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  unfold ArithmeticCore.V.QuotientClosure.specialize
  simp

private lemma total_degree_variable_le_one (l : α) : (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans ?_
  simp

private lemma eval_params_vars_const_int (c : γ → R) (x : α → R) (k : ℤ) :
    evaluationHom2 c x (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = k := by
  simp [ArithmeticCore.V.evaluationHom2]

private lemma chart_eval_X_inl (c : γ → R) (x : α → R) (g : γ) :
    evaluationHom2 c x (MvPolynomial.X (.inl g) : MvPolynomial (γ ⊕ α) ℤ) = c g := by
  simp [ArithmeticCore.V.evaluationHom2]

private lemma chart_eval_X_inr (c : γ → R) (x : α → R) (l : α) :
    evaluationHom2 c x (MvPolynomial.X (.inr l) : MvPolynomial (γ ⊕ α) ℤ) = x l := by
  simp [ArithmeticCore.V.evaluationHom2]

end Substitution

theorem specialization_bounds_of_house_bounds (additionLawsExistIff : HouseBoundsStatement) : specializationSizeBounds := by
  intro γ α f
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈integerLogHeight k⌉₊, ?_, ?_⟩
    · intro R _ c
      rw [specialize_const_int, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro F _ _ c L hL _
      refine ⟨fun a => ?_, fun x _ => ?_⟩
      · rw [specialize_const_int, MvPolynomial.coeff_C]
        split_ifs
        · exact log_house_int_cast_le_ceil_mul additionLawsExistIff k hL
        · rw [log_house_zero additionLawsExistIff]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · rw [eval_params_vars_const_int]
        exact log_house_int_cast_le_ceil_mul additionLawsExistIff k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, ?_, ?_⟩
    · intro R _ c
      rw [specialize_add]
      have h₁ := hd₁ R c
      have h₂ := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · intro F _ _ c L hL hc
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [specialize_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact log_house_add_le_sum_succ_mul additionLawsExistIff ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
      · rw [map_add]
        exact log_house_add_le_sum_succ_mul additionLawsExistIff ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    rcases i with g | l
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [specialize_mul_parameter]
        have h := hd R c
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        omega
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [specialize_mul_parameter, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
          exact log_house_mul_le_succ_mul additionLawsExistIff ((hs F c L hL hc).1 a) (hc g)
        · rw [map_mul, chart_eval_X_inl]
          exact log_house_mul_le_succ_mul additionLawsExistIff ((hs F c L hL hc).2 x hx) (hc g)
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [specialize_mul_variable]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hd R c) (total_degree_variable_le_one l))
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [specialize_mul_variable, MvPolynomial.coeff_mul_X']
          split_ifs
          · refine ((hs F c L hL hc).1 _).trans ?_
            push_cast
            linarith
          · rw [log_house_zero additionLawsExistIff]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        · rw [map_mul, chart_eval_X_inr]
          exact log_house_mul_le_succ_mul additionLawsExistIff ((hs F c L hL hc).2 x hx) (hx l)

theorem hIndependent2 (additionLawsExistIff : HouseBoundsStatement) (modelExists : idealElementPlaceUpperBounds) : IdealLogApproximation := by
  intro F _ _ I hI t ht
  classical
  have hFinrankNonneg2 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hBasicBound : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have hLD : 1 ≤ onePlusLogAbsDiscriminant F := (additionLawsExistIff F).1
  have hSumMultEqFinrank : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hNBound : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have hProdPos8 : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast Nat.pos_of_ne_zero hNBound
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hDLeMul : (finrank ℚ F : ℝ) * (D / finrank ℚ F) = D := by field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Real.exp (D / finrank ℚ F)⌉₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ Real.exp (D / finrank ℚ F) := Real.one_le_exp (div_nonneg hD0 hFinrankNonneg2.le)
  have hMulLeX : Real.exp (D / finrank ℚ F) ≤ X := hX ▸ Nat.le_ceil _
  have hPos3 : (0 : ℝ) < X := by linarith
  have hSizeBound2 : (X : ℝ) ≤ 2 * Real.exp (D / finrank ℚ F) := by
    have := hX ▸ Nat.ceil_lt_add_one (Real.exp_pos (D / finrank ℚ F)).le
    linarith
  have hLeLogX : D / finrank ℚ F ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hMulLeX
    rwa [Real.log_exp] at this
  have hLogXLe2 : Real.log X ≤ D / finrank ℚ F + Real.log 2 := by
    have := Real.log_le_log hPos3 hSizeBound2
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have hProdBound : ∏ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult = (Ideal.absNorm I : ℝ) := by
    have e1 : ∀ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult =
        Real.exp (w.mult * (t w - D / finrank ℚ F)) := fun w => (Real.exp_nat_mul _ _).symm
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) = Real.log (Ideal.absNorm I) := by
      have e3 : ∀ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) =
          (w.mult : ℝ) * t w - (w.mult : ℝ) * (D / finrank ℚ F) := fun w => mul_sub _ _ _
      rw [Finset.sum_congr rfl (fun w _ => e3 w), Finset.sum_sub_distrib, ← Finset.sum_mul, hSumMultEqFinrank, hDLeMul, hD]
      ring
    rw [Finset.prod_congr rfl (fun w _ => e1 w), ← Real.exp_sum, e2, Real.exp_log hProdPos8]
  obtain ⟨u, huAux3, hu0, hUpperBound7⟩ :=
    modelExists F I hI (fun w => Real.exp (t w - D / finrank ℚ F)) (fun w => Real.exp_pos _) hProdBound.ge
  have hAdjoinAux : (u : F) ≠ 0 := by exact_mod_cast hu0
  have huPos : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => InfinitePlace.pos_iff.mpr hAdjoinAux
  have hInd2 : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ onePlusLogAbsDiscriminant F + (t w - D / finrank ℚ F) := by
    intro w
    have := Real.log_le_log (huPos w) (hUpperBound7 w)
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  have hnorm : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (u : F)) := by
    rw [← log_norm_eq_sum_places additionLawsExistIff u hu0]
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {u}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 huAux3)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have hNonzero : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hu0)
    have hle : (Ideal.absNorm I : ℝ) ≤ |((Algebra.norm ℤ u : ℤ) : ℝ)| := by
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hNonzero) hdvd
      have h' : ((Ideal.absNorm I : ℕ) : ℝ) ≤ (((Algebra.norm ℤ u).natAbs : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    unfold integerLogHeight
    exact Real.log_le_log hProdPos8 (hle.trans (le_max_right _ _))
  have hXNeZero : X ≠ 0 := by exact_mod_cast hPos3.ne'
  have hXZero : (X : 𝓞 F) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞 F => (z : F)) h
    simp only [map_natCast, map_zero] at h'
    exact hXNeZero (by exact_mod_cast h')
  have hw : ∀ w : InfinitePlace F, w (((X : 𝓞 F) * u : 𝓞 F) : F) = X * w (u : F) := by
    intro w
    have e : (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * (u : F) := by push_cast; ring
    rw [e, map_mul, InfinitePlace.map_natCast]
  have hLogBound12 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := by
    intro w
    rw [hw w, Real.log_mul hPos3.ne' (huPos w).ne']
  obtain ⟨e, he⟩ : ∃ e : InfinitePlace F → ℝ,
      ∀ w, e w = Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w := ⟨_, fun _ => rfl⟩
  have hNonneg : 0 ≤ onePlusLogAbsDiscriminant F + Real.log 2 := by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
  have heAux3 : ∀ w, e w ≤ onePlusLogAbsDiscriminant F + Real.log 2 := by
    intro w
    rw [he, hLogBound12]
    linarith [hInd2 w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * e w =
        (w.mult : ℝ) * Real.log X + ((w.mult : ℝ) * Real.log (w (u : F)) - (w.mult : ℝ) * t w) := by
      intro w
      rw [he, hLogBound12]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hSumMultEqFinrank]
    have h1 : D ≤ (finrank ℚ F : ℝ) * Real.log X := by
      have := mul_le_mul_of_nonneg_left hLeLogX hFinrankNonneg2.le
      rwa [hDLeMul] at this
    rw [hD] at h1
    linarith
  have hLow4 : ∀ w, -((finrank ℚ F : ℝ) * (onePlusLogAbsDiscriminant F + Real.log 2)) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v) (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (onePlusLogAbsDiscriminant F + Real.log 2) :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (heAux3 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) hNonneg)
    rw [← Finset.sum_mul, hSumMultEqFinrank] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h3 : -((finrank ℚ F : ℝ) * (onePlusLogAbsDiscriminant F + Real.log 2)) ≤ (w.mult : ℝ) * e w := by
      linarith
    by_cases hEvalNonneg : 0 ≤ e w
    · linarith [mul_nonneg hFinrankNonneg2.le hNonneg]
    · have hKey14 := not_le.mp hEvalNonneg
      nlinarith
  have hLogTwo : Real.log 2 ≤ onePlusLogAbsDiscriminant F := by linarith [Real.log_two_lt_d9]
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ huAux3, mul_ne_zero hXZero hu0, fun w => ?_⟩
  rw [← he, abs_le]
  constructor
  · have := hLow4 w
    nlinarith
  · have := heAux3 w
    nlinarith

theorem small_height_existence_of_house_bounds (additionLawsExistIff : HouseBoundsStatement) : SmallHeightExistence := by
  intro F ι _ _ _ x
  classical
  choose n hn hy hLogBound28 hw using fun i => exists_bounded_denominator (x i)
  choose y₀ hy₀ using hy
  have hHtNonneg : ∀ i, 0 ≤ ht (x i) := fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ ∑ j, ht (x j) := fun i => Finset.single_le_sum (fun j _ => hHtNonneg j) (Finset.mem_univ i)
  have hFinrankNonneg2 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hProdPos8 : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have hLogNormBound : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * ∑ i, ht (x i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hLogBound28 i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := by
    intro i
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, hProdPos8, hLogNormBound,
    fun i => ⟨hyx i, ?_⟩⟩
  have hL : 0 ≤ 2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j) :=
    mul_nonneg (mul_nonneg zero_le_two hFinrankNonneg2) (Finset.sum_nonneg fun j _ => hHtNonneg j)
  rw [log_house_le_iff additionLawsExistIff _ _ hL]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have hExpUpper : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have hpos : (0 : ℝ) < ((∏ j, n j : ℕ) : ℝ) := by exact_mod_cast hProdPos8
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hLogNormBound
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have h1 := hw i w
    have h2 : Real.log (max 1 (w (x i))) ≤ finrank ℚ F * ∑ j, ht (x j) :=
      h1.trans (mul_le_mul_of_nonneg_left (hH i) hFinrankNonneg2)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h2
    exact (le_max_right _ _).trans h2
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) * Real.exp (finrank ℚ F * ∑ j, ht (x j)) :=
        mul_le_mul hExpUpper hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j)) := by rw [← Real.exp_add]; ring_nf

theorem arithmetic_bounds_of_house_bounds : integerEstimateReduction := fun additionLawsExistIff => ⟨hIndependent2 additionLawsExistIff, specialization_bounds_of_house_bounds additionLawsExistIff, small_height_existence_of_house_bounds additionLawsExistIff⟩

end ArithmeticCore.V.QuotientClosure
