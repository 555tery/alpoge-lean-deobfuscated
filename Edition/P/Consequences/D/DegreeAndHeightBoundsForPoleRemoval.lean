/- Reading edition
Tracks degree and coefficient height growth through arithmetic and differentiation to
bound iterated pole removal applied to monomials divided by the model discriminant.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem degree_compatible_mono {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, ⟨hA₁, hA₂⟩, hFirstCond, hSecondCond, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA₁.trans hg, fun i => (hA₂ i).trans hg⟩, hFirstCond.trans hg,
    fun i j => (hSecondCond i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem ht_zero5 : ht (0 : F) = 0 := by
  unfold ht
  simp

private theorem ht_one5 : ht (1 : F) = 0 := by
  unfold ht
  simp

private theorem ht_coeff_one_le {H : ℝ} (hH : 0 ≤ H) (j : ℕ) : ht ((1 : F[X]).coeff j) ≤ H := by
  rw [coeff_one]
  split_ifs <;> simp [ht_zero5, ht_one5, hH]

private theorem degreeCompatible_zero (t y : K) (g : ℕ) {H : ℝ} (hH : 0 ≤ H) : DegreeCompatible F t y g H 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp,
    fun i j => by simp [ht_zero5, hH], ht_coeff_one_le hH, by simp⟩

private theorem degree_compatible_aeval (t y : K) (r : F[X]) {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hr : r.natDegree ≤ g) (hrc : ∀ j, ht (r.coeff j) ≤ H) : DegreeCompatible F t y g H (aeval t r) := by
  refine ⟨C r, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    ht_coeff_one_le hH, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hr]
  · rw [coeff_C]
    split_ifs
    · exact hrc j
    · simp [ht_zero5, hH]

private theorem degree_compatible_monomial_div (t y : K) (Δ : F[X]) (hΔ : Δ ≠ 0) (i j : ℕ) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hi : i ≤ g) (hj : j ≤ g) (hDeltaDeg : Δ.natDegree ≤ g)
    (hMulMem9 : ∀ k, ht (Δ.coeff k) ≤ H) : DegreeCompatible F t y g H (t ^ i * y ^ j / aeval t Δ) := by
  by_cases h0 : aeval t Δ = 0
  · rw [h0, div_zero]
    exact ⟨0, Δ, hΔ, ⟨by simp, fun k => by simp⟩, hDeltaDeg, fun k l => by simp [ht_zero5, hH], hMulMem9,
      by simp⟩
  · refine ⟨monomial j (monomial i 1), Δ, hΔ, ⟨(natDegree_monomial_le _).trans hj, fun k => ?_⟩,
      hDeltaDeg, fun k l => ?_, hMulMem9, ?_⟩
    · rw [coeff_monomial]
      split_ifs
      · exact (natDegree_monomial_le _).trans hi
      · simp
    · rw [coeff_monomial]
      split_ifs
      · rw [coeff_monomial]
        split_ifs <;> simp [ht_zero5, ht_one5, hH]
      · simp [ht_zero5, hH]
    · rw [eval₂_monomial]
      field_simp
      simp [mul_comm]

private theorem succ_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 1 ≤ G b :=
  ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem growth_mul_succ_le_growth_growth {G : ℕ → ℕ} (hG : Good G) (c : ℕ) : G c * (1 + c) ≤ G (G c) := by
  have h1 := succ_le_growth hG c
  have h2 := hG.2 (G c)
  have h3 : (G c + 2) ^ 2 ≤ (G c + 2) ^ (G c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem iterate_le_iterate_of_le7 {G : ℕ → ℕ} (hG : Good G) (g : ℕ) {s s' : ℕ} (h : s ≤ s') :
    G^[s] g ≤ G^[s'] g :=
  Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (succ_le_growth hG b)) h g

private theorem one_le_positive_growth_iterate {G : ℕ → ℕ} (hG : Good G) (g : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ G^[s] g := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_left 1 _).trans (succ_le_growth hG _)

variable {G : ℕ → ℕ} {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}

private theorem degree_compatible_iterate_mono (hG : Good G) (hH : 0 ≤ H) {s s' : ℕ} (h : s ≤ s') {f : K}
    (hf : DegreeCompatible F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    DegreeCompatible F t y (G^[s'] g) (G^[s'] g * (1 + H)) f := by
  have hle := iterate_le_iterate_of_le7 hG g h
  exact degree_compatible_mono hf hle (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith))

private theorem degree_compatible_add_mul_or_deriv (hG : Good G) (hL : FunctionArithmeticAndValueBounds G) (hP : importedIsModel P t y) (hD : D t = 1)
    (hIndexWeightEq : DegreeLe2 P g) (hH : height2 P ≤ H) (hHNonneg : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s) {a b : K}
    (ha : DegreeCompatible F t y (G^[s] g) (G^[s] g * (1 + H)) a)
    (hb : DegreeCompatible F t y (G^[s] g) (G^[s] g * (1 + H)) b) (f : K)
    (hf : f = a + b ∨ f = a * b ∨ f = D a) :
    DegreeCompatible F t y (G^[s + 2] g) (G^[s + 2] g * (1 + H)) f := by
  have e2 : G^[s + 2] g = G (G (G^[s] g)) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [e2]
  have hgLeIter : g ≤ G^[s] g := iterate_le_iterate_of_le7 hG g (Nat.zero_le s)
  have hc1 : (1 : ℝ) ≤ G^[s] g := by exact_mod_cast one_le_positive_growth_iterate hG g hs
  have hBoundedIter : DegreeLe2 P (G^[s] g) := ⟨hIndexWeightEq.1.trans hgLeIter, fun i => (hIndexWeightEq.2 i).trans hgLeIter⟩
  have hSizeLe : height2 P ≤ G^[s] g * (1 + H) := by nlinarith
  have key := ((hL F K P t y D (G^[s] g) (G^[s] g * (1 + H)) hP hD hBoundedIter hSizeLe).2 a b ha hb).1 f
    (by rcases hf with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
  refine degree_compatible_mono key ((Nat.le_succ _).trans (succ_le_growth hG _)) ?_
  have hm : ((G (G^[s] g) : ℕ) : ℝ) * (1 + (G^[s] g : ℝ)) ≤ (G (G (G^[s] g)) : ℝ) := by
    exact_mod_cast growth_mul_succ_le_growth_growth hG (G^[s] g)
  have hGNonneg : (0 : ℝ) ≤ G (G^[s] g) := Nat.cast_nonneg _
  calc (G (G^[s] g) : ℝ) * (1 + G^[s] g * (1 + H))
      ≤ (G (G^[s] g) : ℝ) * ((1 + G^[s] g) * (1 + H)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hGNonneg
    _ = ((G (G^[s] g) : ℝ) * (1 + G^[s] g)) * (1 + H) := by ring
    _ ≤ (G (G (G^[s] g)) : ℝ) * (1 + H) := mul_le_mul_of_nonneg_right hm (by linarith)

private theorem degree_compatible_nat_cast_mul (hG : Good G) (hL : FunctionArithmeticAndValueBounds G) (hP : importedIsModel P t y)
    (hD : D t = 1) (hIndexWeightEq : DegreeLe2 P g) (hH : height2 P ≤ H) (hHNonneg : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s)
    {x : K} (hx : DegreeCompatible F t y (G^[s] g) (G^[s] g * (1 + H)) x) (k : ℕ) :
    DegreeCompatible F t y (G^[s + 2 * k] g) (G^[s + 2 * k] g * (1 + H)) ((k : K) * x) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact degreeCompatible_zero t y _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  | succ k ih =>
    have hx' := degree_compatible_iterate_mono hG hHNonneg (show s ≤ s + 2 * k by omega) hx
    have h := degree_compatible_add_mul_or_deriv (D := D) hG hL hP hD hIndexWeightEq hH hHNonneg (s := s + 2 * k) (by omega) ih hx' _
      (Or.inl rfl)
    rw [show s + 2 * (k + 1) = s + 2 * k + 2 by ring]
    convert h using 1
    push_cast
    ring

private theorem degree_compatible_differential_factor (hG : Good G) (hL : FunctionArithmeticAndValueBounds G) (hP : importedIsModel P t y)
    (hD : D t = 1) (hIndexWeightEq : DegreeLe2 P g) (hH : height2 P ≤ H) (hHNonneg : 0 ≤ H) {r : F[X]}
    (hr : DegreeCompatible F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : DegreeCompatible F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {e i : ℕ}
    (he : e ≤ g) (hi : i ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : DegreeCompatible F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    DegreeCompatible F t y (G^[s + (2 * g + 6)] g) (G^[s + (2 * g + 6)] g * (1 + H))
      (weightedDerivative D t r e i f) := by
  have hrs := degree_compatible_iterate_mono hG hHNonneg (show 4 ≤ s + 2 by omega) hr
  have hMono := degree_compatible_iterate_mono hG hHNonneg (show 4 ≤ s by omega) hr'
  have h1 := degree_compatible_add_mul_or_deriv hG hL hP hD hIndexWeightEq hH hHNonneg (by omega) hf hf (D f) (Or.inr (Or.inr rfl))
  have h2 := degree_compatible_add_mul_or_deriv hG hL hP hD hIndexWeightEq hH hHNonneg (s := s + 2) (by omega) hrs h1 _
    (Or.inr (Or.inl rfl))
  have h3 := degree_compatible_nat_cast_mul hG hL hP hD hIndexWeightEq hH hHNonneg (s := s + 2 + 2) (by omega) h2 e
  have h4 := degree_compatible_add_mul_or_deriv hG hL hP hD hIndexWeightEq hH hHNonneg (by omega) hMono hf _ (Or.inr (Or.inl rfl))
  have h5 := degree_compatible_nat_cast_mul hG hL hP hD hIndexWeightEq hH hHNonneg (s := s + 2) (by omega) h4 i
  have hMonoE := degree_compatible_iterate_mono hG hHNonneg (show s + 2 + 2 + 2 * e ≤ s + 2 * g + 4 by omega) h3
  have hMonoI := degree_compatible_iterate_mono hG hHNonneg (show s + 2 + 2 * i ≤ s + 2 * g + 4 by omega) h5
  have hAux := degree_compatible_add_mul_or_deriv hG hL hP hD hIndexWeightEq hH hHNonneg (by omega) hMonoE hMonoI _ (Or.inl rfl)
  rw [show s + (2 * g + 6) = s + 2 * g + 4 + 2 by ring]
  exact hAux

private theorem degree_compatible_factor_chain (hG : Good G) (hL : FunctionArithmeticAndValueBounds G) (hP : importedIsModel P t y)
    (hD : D t = 1) (hIndexWeightEq : DegreeLe2 P g) (hH : height2 P ≤ H) (hHNonneg : 0 ≤ H) {r : F[X]}
    (hr : DegreeCompatible F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : DegreeCompatible F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {i : ℕ}
    (hi : i ≤ g) (n : ℕ) (hn : n ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : DegreeCompatible F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    DegreeCompatible F t y (G^[s + n * (2 * g + 6)] g) (G^[s + n * (2 * g + 6)] g * (1 + H))
      (iteratedWeightedDerivative2 D t r i n f) := by
  induction n with
  | zero => simpa [iteratedWeightedDerivative2] using hf
  | succ n ih =>
    have h := degree_compatible_differential_factor hG hL hP hD hIndexWeightEq hH hHNonneg hr hr' (e := n + 1) hn hi
      (show 4 ≤ s + n * (2 * g + 6) by omega) (ih (by omega))
    rw [show s + (n + 1) * (2 * g + 6) = s + n * (2 * g + 6) + (2 * g + 6) by ring]
    exact h

private theorem degree_compatible_pole_removal (hG : Good G) (hL : FunctionArithmeticAndValueBounds G) (hP : importedIsModel P t y)
    (hD : D t = 1) (hIndexWeightEq : DegreeLe2 P g) (hH : height2 P ≤ H) (hHNonneg : 0 ≤ H) {r : F[X]}
    (hr : DegreeCompatible F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : DegreeCompatible F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {n : ℕ}
    (hn : n ≤ g) (M : ℕ) (hM : M ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : DegreeCompatible F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    DegreeCompatible F t y (G^[s + M * (n * (2 * g + 6))] g) (G^[s + M * (n * (2 * g + 6))] g * (1 + H))
      (poleClearingOperator D t r n M f) := by
  induction M generalizing s f with
  | zero => simpa [poleClearingOperator] using hf
  | succ M ih =>
    have h1 := degree_compatible_factor_chain hG hL hP hD hIndexWeightEq hH hHNonneg hr hr' (i := M + 1) hM n hn hs hf
    have h2 := ih (by omega) (show 4 ≤ s + n * (2 * g + 6) by omega) h1
    rw [show s + (M + 1) * (n * (2 * g + 6)) = s + n * (2 * g + 6) + M * (n * (2 * g + 6)) by
      ring]
    exact h2

theorem pole_removal_monomial_bounds : ClearedMonomialSizeBounds := by
  intro G hG hL F K _ _ _ _ P t y r D g M H hP hD hIndexWeightEq hH hHNonneg hΔ hDeltaDeg hrd hM hMulMem9 hrc i j hi hj
  have hgLeIterFour : g ≤ G^[4] g := iterate_le_iterate_of_le7 hG g (Nat.zero_le 4)
  have h4 : 2 * g ≤ G^[4] g := by
    have h1 : G^[1] g ≤ G^[4] g := iterate_le_iterate_of_le7 hG g (by omega)
    have h2 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Function.iterate_one] at h1
    nlinarith
  have hc1 : (1 : ℝ) ≤ G^[4] g := by exact_mod_cast one_le_positive_growth_iterate hG g (by omega)
  have hHLe : H ≤ G^[4] g * (1 + H) := by nlinarith
  have hProdNonneg : 0 ≤ G^[4] g * (1 + H) := by nlinarith
  have hbase := degree_compatible_monomial_div (F := F) t y P.discr hΔ i j hProdNonneg (by omega)
    (by have := hIndexWeightEq.1; omega) (hDeltaDeg.trans hgLeIterFour) (fun k => (hMulMem9 k).trans hHLe)
  have hEvalBound : DegreeCompatible F t y (G^[2] g) (G^[2] g * (1 + H)) (aeval t r) := by
    have hg2 : g ≤ G^[2] g := iterate_le_iterate_of_le7 hG g (Nat.zero_le 2)
    have hOneLeIter : (1 : ℝ) ≤ G^[2] g := by exact_mod_cast one_le_positive_growth_iterate hG g (by omega)
    exact degree_compatible_aeval t y r (by nlinarith) (hrd.trans hg2) (fun k => (hrc k).trans (by nlinarith))
  have hr := degree_compatible_iterate_mono hG hHNonneg (show 2 ≤ 4 by omega) hEvalBound
  have hDerivEval : D (aeval t r) = aeval t (derivative r) := by
    rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
  have hr' := degree_compatible_add_mul_or_deriv hG hL hP hD hIndexWeightEq hH hHNonneg (s := 2) (by omega) hEvalBound hEvalBound _
    (Or.inr (Or.inr hDerivEval.symm))
  have h := degree_compatible_pole_removal hG hL hP hD hIndexWeightEq hH hHNonneg hr hr' hIndexWeightEq.1 M hM (le_refl 4) hbase
  refine degree_compatible_iterate_mono hG hHNonneg ?_ h
  have hDegMulLe : M * (P.natDegree * (2 * g + 6)) ≤ g * (g * (2 * g + 6)) :=
    Nat.mul_le_mul hM (Nat.mul_le_mul_right _ hIndexWeightEq.1)
  have hPowLe : (g + 2) ^ 4 ≤ (g + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  have hSumLePow : 4 + g * (g * (2 * g + 6)) ≤ (g + 2) ^ 4 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  omega

end ArithmeticResults.Curves2
