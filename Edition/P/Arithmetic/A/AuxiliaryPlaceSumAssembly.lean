/- Reading edition
Combines local choices of stages and exponents with prime class multipliers, exceptional
prime bounds, and archimedean scaling to establish the auxiliary place sum estimate.
-/

module
public import P.Arithmetic.V.ValuationModelReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open ArithmeticCore.UniformSelection.Core NumberField

section ValuationPowerRelation
variable {L : Type} [Field L] [NumberField L] {w : pairConsistencyIndicator L} {q : ℕ}

theorem normalized_order_one (hR : NormalizedOrderLaws) (hw : Over w q) : normalizedValue2 w q 1 = 0 := by
  have h := (hR L w q hw).1 1 one_ne_zero
  simpa using h

theorem normalized_order_inv (hR : NormalizedOrderLaws) (hw : Over w q) {y : L} (hy : y ≠ 0) :
    normalizedValue2 w q y⁻¹ = -normalizedValue2 w q y := by
  have h := (hR L w q hw).2.1 y⁻¹ y (inv_ne_zero hy) hy
  rw [inv_mul_cancel₀ hy, normalized_order_one hR hw] at h
  linarith

theorem normalized_order_pow (hR : NormalizedOrderLaws) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℕ) :
    normalizedValue2 w q (y ^ n) = n * normalizedValue2 w q y := by
  induction n with
  | zero => simp [normalized_order_one hR hw]
  | succ n ih =>
    rw [pow_succ, (hR L w q hw).2.1 _ _ (pow_ne_zero n hy) hy, ih]
    push_cast
    ring

theorem normalized_order_zpow (hR : NormalizedOrderLaws) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℤ) :
    normalizedValue2 w q (y ^ n) = n * normalizedValue2 w q y := by
  cases n with
  | ofNat m => simp [normalized_order_pow hR hw hy]
  | negSucc m =>
    rw [zpow_negSucc, normalized_order_inv hR hw (pow_ne_zero _ hy), normalized_order_pow hR hw hy, Int.cast_negSucc]
    push_cast
    ring

theorem normalized_order_div (hR : NormalizedOrderLaws) (hw : Over w q) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    normalizedValue2 w q (y / z) = normalizedValue2 w q y - normalizedValue2 w q z := by
  rw [div_eq_mul_inv, (hR L w q hw).2.1 _ _ hy (inv_ne_zero hz), normalized_order_inv hR hw hz]
  ring

end ValuationPowerRelation

open Classical in
theorem exists_local_stage_and_exponent (hFI : InertiaFixedValuationInteger) (hProp4 : NormalizedOrderDenominatorBound) (hArithmetic : NormalizedOrderLaws) (hConstBound3 : BoundedRounding)
    {Φ B : Type} {s A l c W D₀ classOffset δ : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {x : Φ → L} {inv : Φ → Φ} (fr : B → Fin s → Φ) (twistedBlock : B → Φ) {β₀ : B} {w : pairConsistencyIndicator L} {q : ℕ} {v E : ℤ}
    (hs : 0 < s) (hW : 0 < W) (hA : W + classOffset ≤ A) (hWitness : v ≠ 0) (hw : Over w q)
    (hx : ∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a))
    (huAux : ¬ (q : ℤ) ∣ E → ∀ i, IsFixedByInertia w (x (fr β₀ i))) :
    ∃ (f : PrimeClassIndex B s A) (k : ℕ), (q : ℤ) ∣ v → f.1 = β₀ ∧ k ≤ 2 * padicValInt q v ∧ f.2.1 ≠ 2 ∧
      (f.2.1 = 0 → δ < q ∧ ¬ (q : ℤ) ∣ E) ∧ (f.2.1 ≠ 0 → A < padicValInt q v ∨ (q : ℤ) ∣ E ∨ q ≤ δ) ∧
      ∀ u : ℚ, u ≠ 0 → padicValRat q u = k →
        ((∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1) ∧ w.valuation L ((v : ℚ) : L) ≤ 1 ∧
          w.valuation L (u : L) ≤ 1 ∧
          ∀ i, w.valuation L ((u : L) ^ (f.exponent17 i + f.firstErrorBound) * x (inv (fr f.1 i))) ≤ 1 ∧
            w.valuation L (x (fr f.1 i) * (u : L) ^ (-f.exponent17 i)) ≤ 1) ∧
        (l : ℝ) * (normalizedValue2 w q (x (twistedBlock β₀)) - if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) -
            (D₀ + s + c + 1) * (padicValInt q v : ℝ) - (if f.2.1 = 0 then 0 else (A : ℝ)) ≤
          normalizedValue2 w q (x (twistedBlock f.1) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ f.scalingExponent l c W)) - 1 -
            if f.2.1 = 0 then 0 else (classOffset : ℝ) := by
  by_cases hqv : (q : ℤ) ∣ v
  swap
  · exact ⟨(β₀, 0, fun _ => ⟨0, by simp⟩), 0, fun h => absurd h hqv⟩
  obtain ⟨h1, h2, h3⟩ := hArithmetic L w q hw
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  have hinv : ∀ a, normalizedValue2 w q (x (inv a)) = -normalizedValue2 w q (x a) := by
    intro a
    have h := h2 _ _ (hx0 a) (hx0 (inv a))
    rw [(hx a).1, normalized_order_one hArithmetic hw] at h
    linarith
  have hBounded3 : ∀ a, |normalizedValue2 w q (x a)| ≤ padicValInt q v := fun a =>
    hProp4 L w q v (x a) (x (inv a)) hw hWitness (hx a).1 (hx a).2 (hx (inv a)).2
  have hn1 : 1 ≤ padicValInt q v := by
    have : Fact q.Prime := ⟨hw.1⟩
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 hWitness) (Int.ofNat_dvd_left.1 hqv)
  have hP0 : ((v : ℚ) : L) ≠ 0 := by exact_mod_cast hWitness
  have hPderivDegree : normalizedValue2 w q ((v : ℚ) : L) = padicValInt q v := by
    rw [h1 _ (by exact_mod_cast hWitness), padicValRat.of_int]
    norm_cast
  have hOneLeVal : (1 : ℝ) ≤ padicValInt q v := by exact_mod_cast hn1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hsn : (padicValInt q v : ℝ) ≤ s * padicValInt q v := le_mul_of_one_le_left (by positivity) hsr
  have hComparison5 : (c : ℝ) ≤ c * padicValInt q v := le_mul_of_one_le_right hc0 hOneLeVal
  have hValEq14 : ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ normalizedValue2 w q y) := fun y hy => (h3 y hy).1
  have hIndNonneg : (0 : ℝ) ≤ (l : ℝ) * (if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) := by
    apply mul_nonneg (Nat.cast_nonneg l)
    split_ifs <;> norm_num
  have hb : ∀ (u : ℚ) (N : ℕ), u ≠ 0 → normalizedValue2 w q (x (twistedBlock β₀) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ N)) =
      l * normalizedValue2 w q (x (twistedBlock β₀)) - (D₀ * padicValInt q v + N * padicValRat q u) := by
    intro u N hu
    have hU3 : (u : L) ≠ 0 := by exact_mod_cast hu
    rw [normalized_order_div hArithmetic hw (pow_ne_zero _ (hx0 _)) (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ hU3)),
      h2 _ _ (pow_ne_zero _ hP0) (pow_ne_zero _ hU3), normalized_order_pow hArithmetic hw (hx0 _),
      normalized_order_pow hArithmetic hw hP0, normalized_order_pow hArithmetic hw hU3, hPderivDegree, h1 u hu]
  have hPx : ∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1 := by
    intro y
    rw [hValEq14 _ (mul_ne_zero hP0 (hx0 y)), h2 _ _ hP0 (hx0 y), hPderivDegree]
    linarith [(abs_le.1 (hBounded3 y)).1]
  have hPApply : w.valuation L ((v : ℚ) : L) ≤ 1 := by
    rw [hValEq14 _ hP0, hPderivDegree]
    positivity
  by_cases hAgreeOnMove : padicValInt q v ≤ A ∧ ¬ (q : ℤ) ∣ E ∧ δ < q
  · have hint : ∀ i, ∃ m : ℤ, normalizedValue2 w q (x (fr β₀ i)) = m := fun i => hFI L w q _ hw (huAux hAgreeOnMove.2.1 i)
    choose e he using hint
    have hElim2 : ∀ i, |e i| ≤ (padicValInt q v : ℤ) := by
      intro i
      have hb' := hBounded3 (fr β₀ i)
      rw [he i] at hb'
      exact_mod_cast hb'
    have heAux3 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (hElim2 i)
      have hA' := hAgreeOnMove.1
      constructor <;> omega
    obtain ⟨f, hf1, hBetaEq2, hfe⟩ : ∃ f : PrimeClassIndex B s A, f.2.1 = 0 ∧ f.1 = β₀ ∧ ∀ i, f.exponent17 i = e i :=
      ⟨(β₀, 0, fun i => ⟨e i, heAux3 i⟩), rfl, rfl, fun _ => rfl⟩
    have hFirstErrOne : f.firstErrorBound = 0 := by rw [PrimeClassIndex.firstErrorBound, ite_eq_left hf1]
    refine ⟨f, 1, fun _ => ⟨hBetaEq2, by omega, by rw [hf1]; decide, fun _ => ⟨hAgreeOnMove.2.2, hAgreeOnMove.2.1⟩,
      fun h => absurd hf1 h, ?_⟩⟩
    subst hBetaEq2
    intro u hu hku
    have hU3 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : normalizedValue2 w q (u : L) = 1 := by
      rw [h1 u hu, hku]
      norm_num
    refine ⟨⟨hPx, hPApply, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [hValEq14 _ hU3, hUo]
      norm_num
    · rw [hFirstErrOne, hfe i, hValEq14 _ (mul_ne_zero (zpow_ne_zero _ hU3) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ hU3) (hx0 _), normalized_order_zpow hArithmetic hw hU3, hUo, hinv, he i]
      push_cast
      linarith
    · rw [hfe i, hValEq14 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ hU3)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ hU3), normalized_order_zpow hArithmetic hw hU3, hUo, he i]
      push_cast
      linarith
    · rw [ite_eq_left hf1, ite_eq_left hf1, hb u _ hu, hku]
      by_cases hz : f.exponent17 = 0
      · have hInd2 : f.scalingExponent l c W = 0 := by rw [PrimeClassIndex.scalingExponent, ite_eq_left hf1, ite_eq_left hz]
        rw [hInd2]
        push_cast
        linarith
      · have hNonzero : ¬ ∀ i, w.valuation L (x (fr f.1 i)) = 1 := by
          intro imported_bound_spec
          apply hz
          funext i
          have h0 := (h3 _ (hx0 _)).2.1 (imported_bound_spec i)
          rw [he i] at h0
          rw [hfe i, Pi.zero_apply]
          exact_mod_cast h0
        have hsum : ∑ i, (f.exponent17 i).natAbs ≤ s * padicValInt q v := by
          have hle : ∀ i ∈ Finset.univ, (f.exponent17 i).natAbs ≤ padicValInt q v := fun i _ => by
            have h := hElim2 i
            rw [← hfe i, Int.abs_eq_natAbs] at h
            exact_mod_cast h
          simpa using Finset.sum_le_card_nsmul _ _ _ hle
        have hInd2 : f.scalingExponent l c W ≤ l + c + s * padicValInt q v := by
          rw [PrimeClassIndex.scalingExponent, ite_eq_left hf1, ite_eq_right hz]
          exact (min_le_left _ _).trans (by omega)
        have hExpLe18 : (f.scalingExponent l c W : ℝ) ≤ l + c + s * padicValInt q v := by exact_mod_cast hInd2
        rw [ite_eq_right hNonzero]
        push_cast
        linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = padicValInt q v / W + 1 := ⟨_, rfl⟩
    have hInW : padicValInt q v < W * k := hk ▸ Nat.lt_mul_div_succ _ hW
    have hMulLe41 : W * k ≤ padicValInt q v + W := by
      rw [hk, mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) W
    have hkBound6 : k ≤ 2 * padicValInt q v := by
      have := Nat.div_le_self (padicValInt q v) W
      omega
    have hDistLe2 : ∀ i, ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ normalizedValue2 w q (x (fr β₀ i)) - e * k ∧
        normalizedValue2 w q (x (fr β₀ i)) - e * k < k :=
      fun i => hConstBound3 _ _ _ W hW (hBounded3 _) (by exact_mod_cast hInW)
    choose e he1 hESq hSmallE using hDistLe2
    have heAux3 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (he1 i)
      constructor <;> omega
    obtain ⟨f, hf1, hBetaEq2, hfe⟩ : ∃ f : PrimeClassIndex B s A, f.2.1 = 1 ∧ f.1 = β₀ ∧ ∀ i, f.exponent17 i = e i :=
      ⟨(β₀, 1, fun i => ⟨e i, heAux3 i⟩), rfl, rfl, fun _ => rfl⟩
    have hfNeZero2 : f.2.1 ≠ 0 := by rw [hf1]; decide
    have hFirstErrOne : f.firstErrorBound = 1 := by rw [PrimeClassIndex.firstErrorBound, ite_eq_right hfNeZero2]
    refine ⟨f, k, fun _ => ⟨hBetaEq2, hkBound6, by rw [hf1]; decide, fun h => absurd h hfNeZero2, fun _ => ?_, ?_⟩⟩
    · by_contra hc
      push Not at hc
      exact hAgreeOnMove ⟨hc.1, hc.2.1, hc.2.2⟩
    subst hBetaEq2
    intro u hu hku
    have hU3 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : normalizedValue2 w q (u : L) = k := by
      rw [h1 u hu, hku]
      norm_cast
    have hRadical : (W : ℝ) * k ≤ padicValInt q v + W := by exact_mod_cast hMulLe41
    have hA' : (W : ℝ) + classOffset ≤ A := by exact_mod_cast hA
    refine ⟨⟨hPx, hPApply, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [hValEq14 _ hU3, hUo]
      positivity
    · rw [hFirstErrOne, hfe i, hValEq14 _ (mul_ne_zero (zpow_ne_zero _ hU3) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ hU3) (hx0 _), normalized_order_zpow hArithmetic hw hU3, hUo, hinv]
      push_cast
      linarith [hSmallE i]
    · rw [hfe i, hValEq14 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ hU3)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ hU3), normalized_order_zpow hArithmetic hw hU3, hUo]
      push_cast
      linarith [hESq i]
    · have hInd2 : f.scalingExponent l c W = W := by rw [PrimeClassIndex.scalingExponent, ite_eq_right hfNeZero2]
      rw [ite_eq_right hfNeZero2, ite_eq_right    hfNeZero2, hb u _ hu, hInd2, hku]
      push_cast
      linarith

theorem combine_weighted_place_bounds {ι : Type} (Ps : Finset ι) (X R Y n g : ι → ℝ) (l D₀ c s A W H Λ T T' symUnitMatrix : ℝ)
    (hValLe7 : ∀ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q ≤ R q * g q)
    (hn : ∑ q ∈ Ps, n q * g q = Λ) (hY : ∑ q ∈ Ps, Y q * g q ≤ Λ + A * symUnitMatrix) (hΛ : Λ ≤ H)
    (hK : 0 ≤ D₀ + s + c + 2) (hinf : -(l * T) - D₀ * (H + 1) - H - W ≤ -T') :
    l * ((∑ q ∈ Ps, X q * g q) - T) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * symUnitMatrix ≤
      (∑ q ∈ Ps, R q * g q) - T' := by
  have h := Finset.sum_le_sum hValLe7
  have e : ∑ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q =
      l * ∑ q ∈ Ps, X q * g q - (D₀ + s + c + 1) * ∑ q ∈ Ps, n q * g q - ∑ q ∈ Ps, Y q * g q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, hn] at h
  have hm := mul_le_mul_of_nonneg_left hΛ hK
  linarith

theorem valuation_bound_of_arithmetic_inputs : ValuationBoundOfArithmeticInputs := by
  intro hFI hProp4 hArithmetic hConstBound3 hMAux3 hCF hComponentAux
  unfold PrimeClassValuationInequality
  intro Φ B _ s A l c W D₀ classOffset δ L _ _ _ x inv fr twistedBlock w β τ βi v E H hs hW hA hWitness hE hInitial3 hx hwq
  classical
  have hLogHeight2 : 0 ≤ integerLogHeight v := Real.log_nonneg (le_max_left _ _)
  have hH : 0 ≤ H := hLogHeight2.trans hInitial3
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  obtain ⟨auxVars, auxVal, rowEquiv, huAux3, hIdealMem6, hRowSpec2, hEvalSpec10, heI, hEnergy2, hWeightSpec5, hIndicator2, hIndep25, hISum⟩ :=
    hComponentAux Φ s W D₀ l L x inv (fr βi) (twistedBlock βi) τ H hW hH fun a => ⟨(hx a).1, (hx a).2.2⟩
  have hRowRange : ∀ i, rowEquiv i ∈ Set.Icc (-(A : ℤ)) A := by
    intro i
    have := abs_le.1 (heI i)
    constructor <;> omega
  obtain ⟨bounds_pull, hStageFst, hStageTwo, hStageExp⟩ : ∃ bounds_pull : PrimeClassIndex B s A, bounds_pull.1 = βi ∧ bounds_pull.2.1 = 2 ∧ ∀ i, bounds_pull.exponent17 i = rowEquiv i :=
    ⟨(βi, 2, fun i => ⟨rowEquiv i, hRowRange i⟩), rfl, rfl, fun _ => rfl⟩
  have hStageNeZero : bounds_pull.2.1 ≠ 0 := by rw [hStageTwo]; decide
  have key := fun q : Nat.Primes => exists_local_stage_and_exponent hFI hProp4 hArithmetic hConstBound3 (l := l) (c := c) (D₀ := D₀)
    (δ := δ) fr twistedBlock hs hW hA hWitness (hwq q).1 (fun a => ⟨(hx a).1, (hx a).2.1⟩) (hwq q).2
  choose cls multiplier4 hRel using key
  obtain ⟨Ps, hCoordNeZero, hPs, hsum, hum, hValEq14⟩ :=
    hMAux3 (PrimeClassIndex B s A) v cls multiplier4 hWitness fun q hq => (hRel q hq).2.1
  obtain ⟨U, hUAt, hUo⟩ : ∃ U : PrimeClassIndex B s A → ℚ, U bounds_pull = auxVars ∧ ∀ f, f ≠ bounds_pull → U f = hCoordNeZero f :=
    ⟨fun f => if f = bounds_pull then auxVars else hCoordNeZero f, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  obtain ⟨P, hPAt, hPderivDegree⟩ : ∃ P : PrimeClassIndex B s A → ℚ, P bounds_pull = auxVal ∧ ∀ f, f ≠ bounds_pull → P f = v :=
    ⟨fun f => if f = bounds_pull then auxVal else v, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  have hNonzero : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → cls q ≠ bounds_pull := fun q hq h =>
    (hRel q hq).2.2.1 (by rw [h]; exact hStageTwo)
  have hloc : ∀ q ∈ Ps, _ := fun q hq => ((hRel q ((hPs q).1 hq)).2.2.2.2.2 (hCoordNeZero (cls q))
    (by exact_mod_cast (hum (cls q)).1.ne') (by rw [padicValRat.of_nat, hValEq14 q hq]))
  refine ⟨fun n => cond n.2 (P n.1) (U n.1), Ps, cls, bounds_pull, ?_⟩
  dsimp only [Bool.cond_true, Bool.cond_false]
  refine ⟨?_, hPs, ?_, ?_, ?_⟩
  · rintro ⟨f, _ | _⟩
    · simp only [Bool.cond_false]
      by_cases hf : f = bounds_pull
      · rw [hf, hUAt]
        exact ⟨huAux3, hRowSpec2⟩
      · rw [hUo f hf]
        have h1 : 1 ≤ hCoordNeZero f := (hum f).1
        have hHeight : Height.logHeight₁ ((hCoordNeZero f : ℕ) : ℚ) = Real.log (hCoordNeZero f) := by
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_eq_left h1]
        refine ⟨by exact_mod_cast (hum f).1.ne', ?_⟩
        rw [hHeight]
        linarith [(hum f).2]
    · simp only [Bool.cond_true]
      by_cases hf : f = bounds_pull
      · rw [hf, hPAt]
        exact ⟨hIdealMem6, hEvalSpec10⟩
      · rw [hPderivDegree f hf]
        have hHeight : Height.logHeight₁ ((v : ℤ) : ℚ) = integerLogHeight v := by
          show _ = Real.log (max 1 |(v : ℝ)|)
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_comm]
        refine ⟨by exact_mod_cast hWitness, ?_⟩
        rw [hHeight]
        linarith
  · intro q hq
    have hqv := (hPs q).1 hq
    rw [hUo _ (hNonzero q hqv), hPderivDegree _ (hNonzero q hqv)]
    exact ⟨(hRel q hqv).1, (hloc q hq).1, (hRel q hqv).2.2.2.1⟩
  · rw [hUAt, hPAt, hStageFst]
    refine ⟨hEnergy2, hWeightSpec5, hIndicator2, fun i => ?_⟩
    have hStageFirstErr : bounds_pull.firstErrorBound = 1 := by rw [PrimeClassIndex.firstErrorBound, ite_eq_right hStageNeZero]
    rw [hStageExp i, hStageFirstErr, Nat.cast_one]
    exact hIndep25 i
  · rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
    swap
    · intro q hq
      by_contra hqAux2
      apply hq
      have hqv : ¬ ((q : ℕ) : ℤ) ∣ v := fun h => hqAux2 ((hPs q).2 h)
      have hR := hArithmetic L (w q) q (hwq q).1
      have h0 : ∀ a, normalizedValue2 (w q) q (x a) = 0 := fun a => by
        have hb := hProp4 L (w q) q v (x a) (x (inv a)) (hwq q).1 hWitness (hx a).1 (hx a).2.1 (hx (inv a)).2.1
        rw [padicValInt.eq_zero_of_not_dvd hqv] at hb
        simpa using hb
      have h1 : ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 := fun i =>
        ((hR.2.2 _ (hx0 _)).2).2 (h0 _)
      simp [h0, h1]
    have hStageLog : bounds_pull.scalingExponent l c W = W := by rw [PrimeClassIndex.scalingExponent, ite_eq_right hStageNeZero]
    rw [hUAt, hPAt, hStageFst, hStageLog]
    refine combine_weighted_place_bounds Ps _ _ (fun q => if (cls q).2.1 = 0 then 0 else (A : ℝ))
      (fun q => (padicValInt q v : ℝ)) _ _ _ _ _ _ _ _ _ _ _ _ ?_ hsum ?_ hInitial3 ?_ hISum
    · intro q hq
      have hqv := (hPs q).1 hq
      rw [hUo _ (hNonzero q hqv), hPderivDegree _ (hNonzero q hqv)]
      exact mul_le_mul_of_nonneg_right (hloc q hq).2
        (Real.log_nonneg (by exact_mod_cast q.2.one_lt.le))
    · have hNonneg : 0 < A := by omega
      have hUpper2 := hCF v E A δ (Ps.filter fun q => (cls q).2.1 ≠ 0) hWitness hE hNonneg (by
        intro q hq
        rw [Finset.mem_filter]    at hq
        exact (hRel q ((hPs q).1 hq.1)).2.2.2.2.1 hq.2)
      have e : ∑ q ∈ Ps, (if (cls q).2.1 = 0 then 0 else (A : ℝ)) * Real.log (q : ℕ) =
          A * ∑ q ∈ Ps.filter fun q => (cls q).2.1 ≠ 0, Real.log (q : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : (cls q).2.1 = 0 <;> simp [h]
      rw [e]
      have hALe : (0 : ℝ) < A := by exact_mod_cast hNonneg
      have hANeZero2 : (A : ℝ) ≠ 0 := hALe.ne'
      have hDivEq2 : (A : ℝ) * (integerLogHeight v / A) = integerLogHeight v := by field_simp
      have hm := mul_le_mul_of_nonneg_left hUpper2 hALe.le
      rw [mul_add, mul_add, hDivEq2] at hm
      linarith
    · positivity

end ArithmeticCore.UniformSelection.Approximation3
