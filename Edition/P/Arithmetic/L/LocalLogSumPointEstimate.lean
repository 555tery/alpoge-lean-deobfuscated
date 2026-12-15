/- Reading edition
Combines logarithmic height arithmetic, unit adjustment and an exponent inequality to
bound a negative local logarithm sum under the stated point hypotheses.
-/

module
public import P.Arithmetic.A.AuxiliarySystemForPlaceRelation
public import P.Vojta.G.GrowthIterationAndJumpClosure

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory NumberField Module StatementData ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate ArithmeticCore.V.QuotientClosure MvPolynomial
open ArithmeticCore.UniformSelection.SplitGadget (QuantitativeInputs)
open AuxVars ExtVars
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

private lemma ht_div_le {F : Type} [Field F] [NumberField F] (x y : F) :
    StatementData.ht (x / y) ≤ StatementData.ht x + StatementData.ht y := by
  have h := Height.logHeight₁_mul_le x y⁻¹
  rw [Height.logHeight₁_inv, ← div_eq_mul_inv] at h
  unfold StatementData.ht
  rw [← add_div]
  gcongr

private lemma log_ceil_exp_le_two_mul {x : ℝ} (hx : 1 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ 2 * x := by
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le (Nat.le_ceil _)
  rw [Real.log_le_iff_le_exp hpos]
  have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hlt := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private lemma point_estimate_growth_bounds {G : ℕ → ℕ} (hG : Good G) {g a b c : ℕ} (h : c + b + a ≤ g) :
    13 * a + 4 * a * b + c + 5 ≤ G (5 * g + 2) + 2 ∧ 2 * g + 2 * a + 6 ≤ G (5 * g + 2) + 2 ∧
      G (G (5 * g + 2) + 2) ≤ G^[99] g ∧
      2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) ≤ G^[99] g := by
  have hPowBound8 := hG.2 (5 * g + 2)
  have hsq : (5 * g + 2 + 2) ^ 2 ≤ (5 * g + 2 + 2) ^ (5 * g + 2 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hab : a * b ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨-, -, -, hmono, hBounded2, hGrowth, -⟩ := growth_closure_properties_hold G hG
  have up : ∀ {i j x}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij =>
    hx.trans (hmono _ _ g g hij le_rfl)
  have hg : ∀ i, g ≤ G^[i] g := fun i => up (i := 0) le_rfl (Nat.zero_le i)
  have hc : ∀ {m}, m ≤ 10 ^ 9 → ∀ i, 3 ≤ i → m ≤ G^[i] g := fun hm i hi => up (hm.trans (hGrowth g)) hi
  have hgIterateBound : 5 * g ≤ G^[4] g := (hBounded2 3 g 5 g (hc (by norm_num) 3 le_rfl) (hg 3)).2.1
  have hgm : 5 * g + 2 ≤ G^[5] g := (hBounded2 4 g _ 2 hgIterateBound (hc (by norm_num) 4 (by norm_num))).1
  have hX : G (5 * g + 2) ≤ G^[6] g := (hBounded2 5 g _ _ hgm hgm).2.2.2.2.2
  have hg₁ : G (5 * g + 2) + 2 ≤ G^[7] g := (hBounded2 6 g _ 2 hX (hc (by norm_num) 6 (by norm_num))).1
  have hGg1Le : G (G (5 * g + 2) + 2) ≤ G^[8] g := (hBounded2 7 g _ _ hg₁ hg₁).2.2.2.2.2
  have hg1 : g + 1 ≤ G^[7] g := (hBounded2 6 g g 1 (hg 6) (hc (by norm_num) 6 (by norm_num))).1
  have h1 : (g + 1) * G (5 * g + 2) ≤ G^[8] g := (hBounded2 7 g _ _ hg1 (up hX (by norm_num))).2.1
  have h4 : 4 * g ≤ G^[7] g := (hBounded2 6 g 4 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1
  have hFourMulBound : 4 * g * g ≤ G^[8] g := (hBounded2 7 g _ _ h4 (hg 7)).2.1
  have hs : (g + 1) * G (5 * g + 2) + 4 * g * g ≤ G^[9] g := (hBounded2 8 g _ _ h1 hFourMulBound).1
  have h2 : 2 * g ≤ G^[9] g :=
    up ((hBounded2 6 g 2 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1) (by norm_num)
  exact ⟨by nlinarith, by nlinarith, up hGg1Le (by norm_num),
    up (hBounded2 9 g _ _ h2 hs).2.1 (by norm_num)⟩

private lemma exists_unit_adjusted_norm_estimate {G : ℕ → ℕ} (additionLawsExistIff : HouseBoundsStatement) (merge : AuxiliaryLinearCombinationNormBound G) {ζ φ : Type}
    [Fintype ζ] [Fintype φ] {g : ℕ} (hcard : card ζ + card φ ≤ g) {F : Type} [Field F]
    [NumberField F] (hd : finrank ℚ F ≤ g) {J r : ℝ} {z : φ → ζ → F} {β : φ → F}
    {a : InfinitePlace F → φ} {b : FinitePlace F → φ} (hr : onePlusLogAbsDiscriminant F ≤ r) (hrLe3 : r ≤ J)
    (hz : ∀ f i, StatementData.ht (z f i) ≤ g * J) (hβ : ∀ f, β f ≠ 0 ∧ StatementData.ht (β f) ≤ g * J)
    (hfin : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hinf : ∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ Real.exp r) :
    ∃ N ≤ G (5 * g + 2), ∃ (n : φ × Bool → Bool → 𝓞 F) (w : φ × Bool → Bool → ζ → 𝓞 F)
      (y c : φ × Bool → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHouse (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f.1 i ∧ logHouse (w f s i) ≤ ν + 2 * r) ∧
      (∀ f, logHouse (y f) ≤ ν' ∧ logHouse (c f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ logHouse U ≤ N * J ∧
      M ≠ 0 ∧ logHouse M ≤ N * onePlusLogAbsDiscriminant F ∧ logHouse μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 =
        U * (∑ f, (c f : F) * n f false ^ (2 * g) / β f.1 +
          μ * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1) ∧
      finrank ℚ F * (ν' + 2 * g * ν) + negativeLocalLogSum β a b ≤ integerLogHeight (Algebra.norm ℤ U) + N * onePlusLogAbsDiscriminant F := by
  obtain ⟨hD1, hlh⟩ := additionLawsExistIff F
  have hr1 : 1 ≤ r := hD1.trans hr
  set q : ℕ := ⌈Real.exp r⌉₊
  have hq : Real.exp r ≤ q := Nat.le_ceil _
  have hqPos2 : (0 : ℝ) < q := (Real.exp_pos _).trans_le hq
  have hLogHouseBound3 : logHouse (q : 𝓞 F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hint⟩ := hlh 0 0
    have h := hint q
    rw [Int.cast_natCast] at h
    rw [h, ArithmeticCore.integerLogHeight, Int.cast_natCast, abs_of_nonneg hqPos2.le, max_eq_right (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))]
    exact log_ceil_exp_le_two_mul hr1
  have hHeightQ2 : StatementData.ht (q : F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, hHeight, -⟩ := hlh (q : 𝓞 F) 0
    simpa using hHeight.trans hLogHouseBound3
  let z' : φ × Bool → ζ → F := fun f i => if f.2 then z f.1 i / q else z f.1 i
  have hz' : ∀ f i, StatementData.ht (z' f i) ≤ ((g : ℝ) + 2) * J := by
    rintro ⟨f, _ | _⟩ i
    · simp only [z', Bool.false_eq_true, ↓reduceIte]
      nlinarith [hz f i]
    · simp only [z', ↓reduceIte]
      nlinarith [ht_div_le (z f i) q, hz f i]
  have ha' : ∀ (v : InfinitePlace F) i, v (z' (a v, true) i) ≤ 1 := by
    intro v i
    simp only [z', ↓reduceIte, map_div₀, InfinitePlace.map_natCast]
    exact (div_le_one hqPos2).mpr ((hinf v i).trans hq)
  have hb' : ∀ (w : FinitePlace F) i, w (z' (b w, false) i) ≤ 1 := by
    simpa [z'] using hfin
  have hFintypeCard : card ζ + card (φ × Bool) + finrank ℚ F + 2 * g ≤ 5 * g + 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  have hcSpec2 : (g : ℝ) + 2 ≤ ((5 * g + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨N, hNBound27, hN⟩ := merge ζ (φ × Bool) _ (2 * g) _ _ hFintypeCard hcSpec2
  obtain ⟨n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', -, hUBound20, hM, hMuBound12, hCBound17, hΘ, hrel, hBudget10⟩ :=
    hN F rfl J z' (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false))
      (hr.trans hrLe3) hz' (fun f => ⟨(hβ f.1).1, (hβ f.1).2.trans (by nlinarith)⟩) hb' ha'
  let w' : φ × Bool → Bool → ζ → 𝓞 F := fun f s i => if f.2 then (q : 𝓞 F) * w f s i else w f s i
  have hw' : ∀ f s i, (w' f s i : F) = n f s * z f.1 i ∧ logHouse (w' f s i) ≤ ν + 2 * r := by
    rintro ⟨f, _ | _⟩ s i
    · refine ⟨by simpa [w', z'] using ((hn (f, false) s).2.2 i).1, ?_⟩
      simp only [w', Bool.false_eq_true, ↓reduceIte]
      linarith [((hn (f, false) s).2.2 i).2]
    · have h : (w (f, true) s i : F) = n (f, true) s * (z f i / q) := ((hn (f, true) s).2.2 i).1
      have hq' : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hqPos2.ne')
      refine ⟨?_, ?_⟩
      · calc ((w' (f, true) s i : 𝓞 F) : F) = (q : F) * (w (f, true) s i : F) := by
              simp only [w', ↓reduceIte]
              push_cast
              ring
          _ = _ := by rw [h]; field_simp
      · simp only [w', ↓reduceIte]
        linarith [(hlh (q : 𝓞 F) (w (f, true) s i)).1, ((hn (f, true) s).2.2 i).2]
  refine ⟨N, hNBound27, n, w', y, c, U, M, μ, ν, ν', fun f s => ⟨(hn f s).1, (hn f s).2.1,
    fun i => hw' f s i⟩, hyc, hν, hν', hUBound20, hM, hMuBound12, hCBound17, hΘ, hrel, ?_⟩
  have horder : ArithmeticCore.V.negativeLocalLogSum (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false)) =
      negativeLocalLogSum β a b := rfl
  rw [horder] at hBudget10
  push_cast at hBudget10
  exact hBudget10

private lemma mul_error_lt_total {g d N X E J r L O P γ ν ν' g₁ : ℝ} (hg : 0 ≤ g) (hd : d ≤ g)
    (hNNonneg12 : 0 ≤ N) (hNX : N ≤ X) (hLGe : 1 ≤ L) (hLr : L ≤ r) (hErEq : E * r = J)
    (hT : 2 * g * ((g + 1) * X + 4 * g * g) ≤ E) (hg₁ : 2 * g ≤ g₁) (hJPos6 : 0 < J)
    (hGammaMulJ : γ * J = N * L + ν' + 2 * g * (ν + 2 * r)) (hP : P < d * γ * J + J / g₁)
    (hBudget10 : d * (ν' + 2 * g * ν) + O ≤ P + N * L) : g * O < J := by
  have hdTrans : d * γ * J = d * (N * L + ν' + 2 * g * (ν + 2 * r)) := by rw [mul_assoc, hGammaMulJ]
  have hO : O < (d + 1) * N * L + 4 * d * g * r + J / g₁ := by linarith
  rcases hg.eq_or_lt with hg0 | hgPos
  · rw [← hg0, zero_mul]
    exact hJPos6
  have hG1Ne : 0 < g₁ := by linarith
  have h1 : (d + 1) * N * L ≤ (g + 1) * X * r :=
    mul_le_mul (mul_le_mul (by linarith) hNX hNNonneg12 (by linarith)) hLr (by linarith) (by nlinarith)
  have h2 : 4 * d * g * r ≤ 4 * g * g * r := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h3 : g * (J / g₁) ≤ J / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hG1Ne two_pos]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ r)
  rw [hErEq] at h4
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hgPos.le
  calc g * O < g * ((d + 1) * N * L + 4 * d * g * r + J / g₁) := mul_lt_mul_of_pos_left hO hgPos
    _ ≤ J := by linarith

theorem point_estimate_of_unit_adjustment : placeSumBoundStep := by
  intro additionLawsExistIff jump_iterate_property G G' hL merge gram2 ι ζ φ _ _ _ S z β g hcard hS hForms F _ _ hd J t a b hIndexJ
    hVanish58 hz hβ hfin hinf
  obtain ⟨hsize, hnum, hGg1Le, hTotalBound2⟩ := point_estimate_growth_bounds hL.1 (a := card φ) (b := card ζ)
    (c := card ι) (by omega)
  obtain ⟨hD1, hlh⟩ := additionLawsExistIff F
  have hEBound : (1 : ℝ) ≤ G' g := by
    obtain ⟨hlt, -, -, hmono, -⟩ := growth_closure_properties_hold G hL.1
    have h1 : G^[1] g ≤ G^[99] g := hmono 1 99 g g (by norm_num) le_rfl
    have h2 := hlt g
    simp only [Function.iterate_one] at h1
    exact_mod_cast (show 1 ≤ G' g by have := hL.2 g; omega)
  have hENonneg : (0 : ℝ) < G' g := by linarith
  have hJPos6 : 0 < J := by nlinarith
  obtain ⟨r, hrDef⟩ : ∃ r : ℝ, r = J / G' g := ⟨_, rfl⟩
  have hErEq : (G' g : ℝ) * r = J := by rw [hrDef, mul_div_cancel₀ _ hENonneg.ne']
  have hr : onePlusLogAbsDiscriminant F ≤ r := by rw [hrDef, le_div_iff₀ hENonneg]; linarith
  have hrLe3 : r ≤ J := by nlinarith
  have hArchBound : ∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp r := by
    intro v i
    by_cases h0 : v (t (z (a v) i)) = 0
    · rw [h0]
      exact (Real.exp_pos r).le
    · have hlog : Real.log (v (t (z (a v) i))) ≤ r := by
        rw [hrDef, le_div_iff₀ hENonneg]
        linarith [hinf v i]
      calc _ ≤ |v (t (z (a v) i))| := le_abs_self _
        _ = Real.exp (Real.log _) := (Real.exp_log_eq_abs h0).symm
        _ ≤ Real.exp r := Real.exp_le_exp.2 hlog
  obtain ⟨N, hNBound27, n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', hUBound20, hM, hMuBound12, hCBound17, hΘ, hrel,
    hBudget10⟩ := exists_unit_adjusted_norm_estimate additionLawsExistIff merge (by omega) hd hr hrLe3 hz hβ hfin hArchBound
  let x : AuxVars ζ φ → 𝓞 F := Sum.elim (fun q => n q.1 q.2) <|
    Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]
  have hzero' := extendedSystem_solution (S := S) (z := z) (A := 2 * g) hVanish58 (fun f => (hβ f).1)
    (fun f s => (hn f s).1) (fun f s i => ((hn f s).2.2 i).1) hM rfl hΘ hrel
  have hNX : (N : ℝ) ≤ G (5 * g + 2) := by exact_mod_cast hNBound27
  have hNNonneg12 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hxs : ∀ l, logHouse (x l) ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
    have hAbsNormNeZero : (N : ℝ) * onePlusLogAbsDiscriminant F ≤ N * J := mul_le_mul_of_nonneg_left (hr.trans hrLe3) hNNonneg12
    have hPowLe : (N : ℝ) * J + 2 * J ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith
    rintro (⟨f, s⟩ | ⟨f, s, i⟩ | f | f | j)
    · exact ((hn f s).2.1.trans hν).trans (by linarith)
    · exact ((hn f s).2.2 i).2.trans (by linarith)
    · exact ((hyc f).1.trans hν').trans (by linarith)
    · exact (hyc f).2.trans (by linarith)
    · fin_cases j
      · exact hUBound20.trans (by linarith)
      · exact hMuBound12.trans (by linarith)
      · exact hCBound17.trans (by linarith)
  let τ : AuxVars ζ φ → ℝ := fun l => logHouse (x l) / J
  set γ : ℝ := (N * onePlusLogAbsDiscriminant F + ν' + 2 * g * (ν + 2 * r)) / J with hγ
  have hMult := extended_system_witness (S := S) (z := z) (β := β) (k' := G (5 * g + 2) + 2)
    (τ := τ) (s := (ν + 2 * r) / J) (γ := γ) jump_iterate_property hForms (by omega) (fun f => ⟨?_, fun i => ?_⟩)
    (fun f => ?_)
  rotate_left
  · exact div_le_div_of_nonneg_right ((hn f true).2.1.trans (by linarith)) hJPos6.le
  · exact div_le_div_of_nonneg_right ((hn f true).2.2 i).2 hJPos6.le
  · have key : logHouse M + logHouse (y f) + 2 * g * (ν + 2 * r) ≤ N * onePlusLogAbsDiscriminant F + ν' + 2 * g * (ν + 2 * r) := by
      linarith [(hyc f).1]
    calc logHouse M / J + logHouse (y f) / J + 2 * (g : ℕ) * ((ν + 2 * r) / J)
        = (logHouse M + logHouse (y f) + 2 * g * (ν + 2 * r)) / J := by ring
      _ ≤ γ := div_le_div_of_nonneg_right key hJPos6.le
  obtain ⟨f₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΘ
  have hSignBound : 0 ≤ ν := (hlh _ 0).2.2.2.1.trans (hn f₀ true).2.1
  have hNonnegAux2 : 0 ≤ ν' := (hlh _ 0).2.2.2.1.trans (hyc f₀).1
  have hGamma : 0 ≤ γ := by
    have : 0 ≤ (N : ℝ) * onePlusLogAbsDiscriminant F := mul_nonneg hNNonneg12 (by linarith)
    exact div_nonneg (add_nonneg (add_nonneg this hNonnegAux2) (mul_nonneg (by positivity)
      (by linarith))) hJPos6.le
  have hGJ : ((G (G (5 * g + 2) + 2) : ℕ) : ℝ) * onePlusLogAbsDiscriminant F ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hGg1Le.trans (hL.2 g)) (by linarith)).trans hIndexJ
  have hU : integerLogHeight (Algebra.norm ℤ U) < _ := gram2 (AuxVars ζ φ) (ExtVars ι φ)
    (extendedSystem3 S z β (2 * g)) varU (G (5 * g + 2) + 2) (by rw [card_aux_vars]; exact hsize)
    (extendedSystem_bounded hS (by omega) (by rw [Fintype.card_prod, Fintype.card_bool]; omega))
    F (by omega) J γ x _ τ hGJ hzero'
    (fun l => ⟨by rw [div_mul_cancel₀ _ hJPos6.ne'], by rw [div_le_iff₀ hJPos6]; exact hxs l⟩) hGamma hMult
  have hT : ((2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast hTotalBound2.trans (hL.2 g)
  push_cast at hT
  refine mul_error_lt_total (Nat.cast_nonneg g) (by exact_mod_cast hd) hNNonneg12 hNX hD1 hr hErEq hT
    (g₁ := ((G (5 * g + 2) + 2 : ℕ) : ℝ)) (γ := γ) (P := integerLogHeight (Algebra.norm ℤ U))
    (by exact_mod_cast (show 2 * g ≤ G (5 * g + 2) + 2 by omega)) hJPos6
    (by rw [hγ, div_mul_cancel₀ _ hJPos6.ne']) (by rw [add_mul, one_div_mul_eq_div] at hU; exact hU)
    hBudget10

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
