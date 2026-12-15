/- Reading edition
Uses discrete valuation estimates and the addition law on a short Weierstrass curve to
rule out simultaneous singular reduction of the first four multiples under the stated
hypotheses.
-/

module
public import P.Consequences.S.ShortCurveNonsingularReductionCriteria

public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero

section Values

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}

private structure ValuationStep (v : Valuation K ℤᵐ⁰) (γ : ℤᵐ⁰) : Prop where
  ne_zero : γ ≠ 0
  lt_one : γ < 1
  step : ∀ (z : K) (k : ℕ), v z < γ ^ k → v z ≤ γ ^ (k + 1)

private lemma ValuationStep.pow_lt_pow_of_lt (hγ : ValuationStep v γ) {i j : ℕ} (hij : i < j) : γ ^ j < γ ^ i :=
  pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hγ.ne_zero) hγ.lt_one hij

private lemma ValuationStep.mono (hγ : ValuationStep v γ) {a : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hij : j ≤ i) : v a ≤ γ ^ j := by
  rcases hij.eq_or_lt with rfl | h
  · exact ha
  · exact ha.trans (hγ.pow_lt_pow_of_lt h).le

private lemma valuation_mul_le_pow_add {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i) (hb : v b ≤ γ ^ j) :
    v (a * b) ≤ γ ^ (i + j) := by
  rw [map_mul, pow_add]
  exact mul_le_mul' ha hb

private lemma valuation_pow_le_pow_mul {a : K} {i : ℕ} (ha : v a ≤ γ ^ i) (n : ℕ) :
    v (a ^ n) ≤ γ ^ (i * n) := by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le ha n

private lemma valuation_mul_le_pow_of_le_one {a c : K} {i : ℕ} (hc : v c ≤ 1) (ha : v a ≤ γ ^ i) :
    v (c * a) ≤ γ ^ i := by
  rw [map_mul]
  calc v c * v a ≤ 1 * γ ^ i := mul_le_mul' hc ha
    _ = γ ^ i := one_mul _

private lemma ValuationStep.add (hγ : ValuationStep v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a + b) ≤ γ ^ min i j :=
  v.map_add_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma ValuationStep.sub2 (hγ : ValuationStep v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a - b) ≤ γ ^ min i j :=
  v.map_sub_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma ValuationStep.valuation_le_pow_succ_of_pow_le (hγ : ValuationStep v γ) {a : K} {n m k : ℕ} (ha : v (a ^ n) ≤ γ ^ m)
    (hm : n * k < m) : v a ≤ γ ^ (k + 1) := by
  apply hγ.step
  by_contra h
  push Not at h
  have h1 : (γ ^ k) ^ n ≤ v a ^ n := pow_le_pow_left₀ zero_le h n
  rw [← pow_mul, ← map_pow, mul_comm] at h1
  exact absurd (h1.trans ha) (not_le.mpr (hγ.pow_lt_pow_of_lt hm))

private lemma valuation_le_pow_of_sum_and_sub (hVSpec3 : v 2 = 1) {y y' : K} {k : ℕ} (h₁ : v (y' + y) ≤ γ ^ k)
    (h₂ : v (y' - y) ≤ γ ^ k) : v y ≤ γ ^ k := by
  have h := v.map_sub_le h₁ h₂
  rwa [show y' + y - (y' - y) = 2 * y by ring, map_mul, hVSpec3, one_mul] at h

private lemma exists_negative_exp_valuation_step (v : Valuation K ℤᵐ⁰) {z₀ : K} (hz₀ : z₀ ≠ 0) (hWitness : v z₀ < 1) :
    ∃ n : ℤ, n < 0 ∧ ValuationStep v (WithZero.exp n) := by
  have hNonzero : v z₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₀
  have hlog : WithZero.log (v z₀) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hNonzero, WithZero.exp_zero]
    exact hWitness
  obtain ⟨n, ⟨π, hPiNeZero, hπ, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => ∃ z : K, z ≠ 0 ∧ v z = WithZero.exp n ∧ n < 0)
    ⟨0, fun _ ⟨_, _, _, h⟩ => h.le⟩
    ⟨WithZero.log (v z₀), z₀, hz₀, (WithZero.exp_log hNonzero).symm, hlog⟩
  refine ⟨n, hn, WithZero.exp_ne_zero, ?_, ?_⟩
  · rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr hn
  intro z k hz
  by_cases hZero : z = 0
  · simp [hZero]
  set w := z / π ^ k with hw
  have hw0 : w ≠ 0 := div_ne_zero hZero (pow_ne_zero _ hPiNeZero)
  have hvw : v w = WithZero.exp (WithZero.log (v w)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hw0)).symm
  have hzAux2 : v z = WithZero.exp (WithZero.log (v w) + k • n) := by
    rw [show z = w * π ^ k by rw [hw, div_mul_cancel₀ _ (pow_ne_zero _ hPiNeZero)], map_mul, map_pow,
      hvw, hπ]
    simp
  rw [hzAux2, ← WithZero.exp_nsmul] at hz
  rw [hzAux2, ← WithZero.exp_nsmul]
  have hm : WithZero.log (v w) < 0 := by
    have := WithZero.exp_lt_exp.mp hz
    omega
  have := hmax _ ⟨w, hw0, hvw, hm⟩
  apply WithZero.exp_le_exp.mpr
  rw [add_smul, one_smul]
  linarith

end Values

section CurveCells

variable {K : Type} [Field K] {A B : K}

private lemma short_curve_neg_y (x y : K) : (shortWeierstrassCurve2 A B).toAffine.negY x y = -y := by
  simp [shortWeierstrassCurve2]

private lemma exists_slope_of_three_points_sum_zero [DecidableEq K] {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : (shortWeierstrassCurve2 A B).toAffine.Nonsingular x₁ y₁}
    {h₂ : (shortWeierstrassCurve2 A B).toAffine.Nonsingular x₂ y₂}
    {h₃ : (shortWeierstrassCurve2 A B).toAffine.Nonsingular x₃ y₃}
    (h : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ ℓ : K, x₁ + x₂ + x₃ = ℓ ^ 2 ∧ y₂ - y₁ = ℓ * (x₂ - x₁) ∧ y₃ - y₁ = ℓ * (x₃ - x₁) ∧
      (x₁ = x₂ → y₁ = y₂ → 2 * ℓ * y₁ = 3 * x₁ ^ 2 + A) := by
  have e₃ := eq_neg_of_add_eq_zero_right h
  by_cases hxy : x₁ = x₂ ∧ y₁ = (shortWeierstrassCurve2 A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, neg_zero] at e₃
    exact absurd e₃ (by simp)
  rw [Point.add_some hxy, Point.neg_some, Point.some.injEq] at e₃
  obtain ⟨rfl, rfl⟩ := e₃
  refine ⟨(shortWeierstrassCurve2 A B).toAffine.slope x₁ x₂ y₁ y₂, ?_, ?_, ?_, ?_⟩
  · simp [shortWeierstrassCurve2]
  · by_cases hx : x₁ = x₂
    · have hy := Y_eq_of_Y_ne h₁.1 h₂.1 hx (fun h => hxy ⟨hx, h⟩)
      subst hx hy
      ring
    · rw [slope_of_X_ne hx]
      field_simp [sub_ne_zero.mpr hx]
      ring
  · simp [Affine.addY, shortWeierstrassCurve2]
  · intro hx hy
    subst hx hy
    have hNonzero : y₁ ≠ (shortWeierstrassCurve2 A B).toAffine.negY x₁ y₁ := fun h => hxy ⟨rfl, h⟩
    rw [slope_of_Y_ne rfl hNonzero]
    have h2 : y₁ - (shortWeierstrassCurve2 A B).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hNonzero
    rw [short_curve_neg_y] at h2 ⊢
    have hy0 : y₁ ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
    have htwo : (2 : K) ≠ 0 := fun h0 => h2 (by rw [sub_neg_eq_add, ← two_mul, h0, zero_mul])
    simp only [shortWeierstrassCurve2]
    field_simp
    linear_combination (3 * x₁ ^ 2 + A) * inv_mul_cancel₀ htwo

private lemma exists_affine_coords_valuation_le_step {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : ValuationStep v γ) (hVal : v 3 = 1) (hA : v A < 1) {P : (shortWeierstrassCurve2 A B).toAffine.Point}
    (hP : HasSingularReduction2 v P) :
    ∃ x y : K, ∃ h : (shortWeierstrassCurve2 A B).toAffine.Nonsingular x y, P = .some x y h ∧
      v x ≤ γ ^ 1 ∧ v y ≤ γ ^ 1 ∧ y ^ 2 = x ^ 3 + A * x + B := by
  rcases P with _ | ⟨x, y, h⟩
  · exact hP.elim
  obtain ⟨-, hy, hb⟩ := hP
  have hLogBound33 : v (3 * x ^ 2) < 1 := by
    have := Valuation.map_sub v (3 * x ^ 2 + A) A
    rw [add_sub_cancel_right] at this
    exact this.trans_lt (max_lt hb hA)
  have hx : v x < 1 := by
    rw [map_mul, hVal, one_mul, map_pow] at hLogBound33
    by_contra hx
    exact absurd hLogBound33 (not_lt.mpr (one_le_pow₀ (not_lt.mp hx)))
  refine ⟨x, y, h, rfl, hγ.step x 0 (by simpa using hx), hγ.step y 0 (by simpa using hy), ?_⟩
  have he := (equation_iff x y).mp h.1
  simp only [shortWeierstrassCurve2] at he
  linear_combination he

private lemma not_all_four_multiples_singular [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : ValuationStep v γ) (hVSpec3 : v 2 = 1) (hVal : v 3 = 1) (hA : v A < 1)
    (hReductionBound : ¬ (v A ≤ γ ^ 4 ∧ v B ≤ γ ^ 6)) (P : (shortWeierstrassCurve2 A B).toAffine.Point)
    (h₁ : HasSingularReduction2 v P) (h₂ : HasSingularReduction2 v (2 • P))
    (h₃ : HasSingularReduction2 v (3 • P)) (h₄ : HasSingularReduction2 v (4 • P)) : False := by
  obtain ⟨x₁, y₁, n₁, e₁, hx₁, hy₁, c₁⟩ := exists_affine_coords_valuation_le_step hγ hVal hA h₁
  obtain ⟨x₂, y₂, n₂, e₂, hx₂, hy₂, c₂⟩ := exists_affine_coords_valuation_le_step hγ hVal hA h₂
  obtain ⟨x₃, y₃, n₃, e₃, hx₃, -, -⟩ := exists_affine_coords_valuation_le_step hγ hVal hA h₃
  obtain ⟨x₄, y₄, n₄, e₄, hxFour, -, -⟩ := exists_affine_coords_valuation_le_step hγ hVal hA h₄
  have k₁ : P + P + -(2 • P) = 0 := by abel
  have k₂ : P + 2 • P + -(3 • P) = 0 := by abel
  have k₃ : 2 • P + 2 • P + -(4 • P) = 0 := by abel
  rw [e₂, e₁, Point.neg_some] at k₁
  rw [e₃, e₂, e₁, Point.neg_some] at k₂
  rw [e₄, e₂, Point.neg_some] at k₃
  obtain ⟨ellFirst, s₁, -, l₁, t₁⟩ := exists_slope_of_three_points_sum_zero k₁
  obtain ⟨ellSecond, s₂, l₂, -, -⟩ := exists_slope_of_three_points_sum_zero k₂
  obtain ⟨ellSecond2, s₃, -, -, t₃⟩ := exists_slope_of_three_points_sum_zero k₃
  rw [short_curve_neg_y] at l₁
  have t₁' := t₁ rfl rfl
  have hDist17 := t₃ rfl rfl
  have hℓ₁ : v ellFirst ≤ γ ^ 1 := hγ.valuation_le_pow_succ_of_pow_le (n := 2) (m := 1) (k := 0)
    (by rw [← s₁]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₁) hx₂) (by norm_num)) (by norm_num)
  have hℓ₂ : v ellSecond ≤ γ ^ 1 := hγ.valuation_le_pow_succ_of_pow_le (n := 2) (m := 1) (k := 0)
    (by rw [← s₂]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₂) hx₃) (by norm_num)) (by norm_num)
  have hEllSecond : v ellSecond2 ≤ γ ^ 1 := hγ.valuation_le_pow_succ_of_pow_le (n := 2) (m := 1) (k := 0)
    (by rw [← s₃]; exact hγ.mono (hγ.add (hγ.add hx₂ hx₂) hxFour) (by norm_num)) (by norm_num)
  have eA : A = 2 * ellFirst * y₁ - 3 * x₁ ^ 2 := by linear_combination -t₁'
  have eB : B = y₁ ^ 2 - x₁ ^ 3 - A * x₁ := by linear_combination -c₁
  have hEqS : y₂ + y₁ = -(ellFirst * (x₂ - x₁)) := by linear_combination -l₁
  have hA2 : v A ≤ γ ^ 2 := by
    rw [eA]
    exact hγ.mono (hγ.sub2 (valuation_mul_le_pow_add (valuation_mul_le_pow_of_le_one hVSpec3.le hℓ₁) hy₁)
      (valuation_mul_le_pow_of_le_one hVal.le (valuation_pow_le_pow_mul hx₁ 2))) (by norm_num)
  have hTwoLe : v B ≤ γ ^ 2 := by
    rw [eB]
    exact hγ.mono (hγ.sub2 (hγ.sub2 (valuation_pow_le_pow_mul hy₁ 2) (valuation_pow_le_pow_mul hx₁ 3)) (valuation_mul_le_pow_add hA2 hx₁))
      (by norm_num)
  have hProbBound : v B ≤ γ ^ 3 := by
    by_contra hProbBound
    have hp : v (y₂ + y₁) ≤ γ ^ 2 := by
      rw [hEqS, Valuation.map_neg]
      exact hγ.mono (valuation_mul_le_pow_add hℓ₁ (hγ.sub2 hx₂ hx₁)) (by norm_num)
    have hm : v (y₂ - y₁) ≤ γ ^ 2 := by
      rw [l₂]
      exact hγ.mono (valuation_mul_le_pow_add hℓ₂ (hγ.sub2 hx₂ hx₁)) (by norm_num)
    have hy : v y₁ ≤ γ ^ 2 := valuation_le_pow_of_sum_and_sub hVSpec3 hp hm
    exact hProbBound (by
      rw [eB]
      exact hγ.mono (hγ.sub2 (hγ.sub2 (valuation_pow_le_pow_mul hy 2) (valuation_pow_le_pow_mul hx₁ 3)) (valuation_mul_le_pow_add hA2 hx₁))
        (by norm_num))
  have hy1Le : v y₁ ≤ γ ^ 2 := by
    refine hγ.valuation_le_pow_succ_of_pow_le (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₁]
    exact hγ.mono (hγ.add (hγ.add (valuation_pow_le_pow_mul hx₁ 3) (valuation_mul_le_pow_add hA2 hx₁)) hProbBound) (by norm_num)
  have hy2Le : v y₂ ≤ γ ^ 2 := by
    refine hγ.valuation_le_pow_succ_of_pow_le (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₂]
    exact hγ.mono (hγ.add (hγ.add (valuation_pow_le_pow_mul hx₂ 3) (valuation_mul_le_pow_add hA2 hx₂)) hProbBound) (by norm_num)
  by_cases hT : v A ≤ γ ^ 3 ∧ v B ≤ γ ^ 4
  · obtain ⟨hAuxBound3, hBSq⟩ := hT
    have hx1Le : v x₁ ≤ γ ^ 2 := by
      refine hγ.valuation_le_pow_succ_of_pow_le (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₁ ^ 3 = y₁ ^ 2 - A * x₁ - B by linear_combination -c₁]
      exact hγ.mono (hγ.sub2 (hγ.sub2 (valuation_pow_le_pow_mul hy1Le 2) (valuation_mul_le_pow_add hAuxBound3 hx₁)) hBSq) (by norm_num)
    have hx₂' : v x₂ ≤ γ ^ 2 := by
      refine hγ.valuation_le_pow_succ_of_pow_le (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₂ ^ 3 = y₂ ^ 2 - A * x₂ - B by linear_combination -c₂]
      exact hγ.mono (hγ.sub2 (hγ.sub2 (valuation_pow_le_pow_mul hy2Le 2) (valuation_mul_le_pow_add hAuxBound3 hx₂)) hBSq) (by norm_num)
    by_cases hBBound7 : v B ≤ γ ^ 5
    ·
      have hy : v y₁ ≤ γ ^ 3 := by
        refine hγ.valuation_le_pow_succ_of_pow_le (n := 2) (m := 5) (k := 2) ?_ (by norm_num)
        rw [c₁]
        exact hγ.mono (hγ.add (hγ.add (valuation_pow_le_pow_mul hx1Le 3) (valuation_mul_le_pow_add hAuxBound3 hx1Le)) hBBound7) (by norm_num)
      have hAFour : v A ≤ γ ^ 4 := by
        rw [eA]
        exact hγ.mono (hγ.sub2 (valuation_mul_le_pow_add (valuation_mul_le_pow_of_le_one hVSpec3.le hℓ₁) hy)
          (valuation_mul_le_pow_of_le_one hVal.le (valuation_pow_le_pow_mul hx1Le 2))) (by norm_num)
      refine hReductionBound ⟨hAFour, ?_⟩
      rw [eB]
      exact hγ.mono (hγ.sub2 (hγ.sub2 (valuation_pow_le_pow_mul hy 2) (valuation_pow_le_pow_mul hx1Le 3)) (valuation_mul_le_pow_add hAFour hx1Le))
        (by norm_num)
    ·
      have hp : v (y₂ + y₁) ≤ γ ^ 3 := by
        rw [hEqS, Valuation.map_neg]
        exact hγ.mono (valuation_mul_le_pow_add hℓ₁ (hγ.sub2 hx₂' hx1Le)) (by norm_num)
      have hm : v (y₂ - y₁) ≤ γ ^ 3 := by
        rw [l₂]
        exact hγ.mono (valuation_mul_le_pow_add hℓ₂ (hγ.sub2 hx₂' hx1Le)) (by norm_num)
      have hy : v y₁ ≤ γ ^ 3 := valuation_le_pow_of_sum_and_sub hVSpec3 hp hm
      exact hBBound7 (by
        rw [eB]
        exact hγ.mono (hγ.sub2 (hγ.sub2 (valuation_pow_le_pow_mul hy 2) (valuation_pow_le_pow_mul hx1Le 3)) (valuation_mul_le_pow_add hAuxBound3 hx1Le))
          (by norm_num))
  ·
    apply hT
    have u₁ : v (3 * x₁ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← t₁']
      exact hγ.mono (valuation_mul_le_pow_add (valuation_mul_le_pow_of_le_one hVSpec3.le hℓ₁) hy1Le) (by norm_num)
    have secondVolume : v (3 * x₂ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← hDist17]
      exact hγ.mono (valuation_mul_le_pow_add (valuation_mul_le_pow_of_le_one hVSpec3.le hEllSecond) hy2Le) (by norm_num)
    have exists_prod : x₂ = ellFirst ^ 2 - 2 * x₁ := by linear_combination s₁
    have hScaleEstimate2 : 3 * (3 * x₁ ^ 2) = (3 * x₂ ^ 2 + A) - (3 * x₁ ^ 2 + A) - 3 * ellFirst ^ 4
        + 2 * (2 * (3 * (ellFirst ^ 2 * x₁))) := by
      linear_combination (-3 * (x₂ + ellFirst ^ 2 - 2 * x₁)) * exists_prod
    have hGrowth : v (x₁ ^ 2) ≤ γ ^ 3 := by
      have := hγ.add (hγ.sub2 (hγ.sub2 secondVolume u₁) (valuation_mul_le_pow_of_le_one hVal.le (valuation_pow_le_pow_mul hℓ₁ 4)))
        (valuation_mul_le_pow_of_le_one hVSpec3.le (valuation_mul_le_pow_of_le_one hVSpec3.le (valuation_mul_le_pow_of_le_one hVal.le
          (valuation_mul_le_pow_add (valuation_pow_le_pow_mul hℓ₁ 2) hx₁))))
      rw [← hScaleEstimate2, map_mul, hVal, one_mul, map_mul, hVal, one_mul] at this
      exact hγ.mono this (by norm_num)
    have hx1Le : v x₁ ≤ γ ^ 2 := hγ.valuation_le_pow_succ_of_pow_le (n := 2) (m := 3) (k := 1) hGrowth (by norm_num)
    have hAuxBound3 : v A ≤ γ ^ 3 := by
      rw [show A = (3 * x₁ ^ 2 + A) - 3 * x₁ ^ 2 by ring]
      exact hγ.mono (hγ.sub2 u₁ (valuation_mul_le_pow_of_le_one hVal.le (valuation_pow_le_pow_mul hx1Le 2))) (by norm_num)
    refine ⟨hAuxBound3, ?_⟩
    rw [eB]
    exact hγ.mono (hγ.sub2 (hγ.sub2 (valuation_pow_le_pow_mul hy1Le 2) (valuation_pow_le_pow_mul hx1Le 3)) (valuation_mul_le_pow_add hAuxBound3 hx1Le))
      (by norm_num)

end CurveCells

theorem four_multiples_of_subgroup_condition : ShortTwelveOfSubClosure := by
  intro hsub K _ _ v A B hVSpec3 hVal hA hB hReductionBound P
  have hZeroTerm : ¬ HasSingularReduction2 v (0 : (shortWeierstrassCurve2 A B).toAffine.Point) := fun h => h
  have hneg : ∀ Q : (shortWeierstrassCurve2 A B).toAffine.Point,
      ¬ HasSingularReduction2 v Q → ¬ HasSingularReduction2 v (-Q) := fun Q hQ => by
    simpa using hsub K v A B hVSpec3 hVal hA.le hB.le 0 Q hZeroTerm hQ
  have hAdd2 : ∀ Q R : (shortWeierstrassCurve2 A B).toAffine.Point, ¬ HasSingularReduction2 v Q →
      ¬ HasSingularReduction2 v R → ¬ HasSingularReduction2 v (Q + R) := fun Q R hQ hR => by
    simpa using hsub K v A B hVSpec3 hVal hA.le hB.le Q (-R) hQ (hneg R hR)
  have hSmulCompat : ∀ (n : ℕ) (Q : (shortWeierstrassCurve2 A B).toAffine.Point),
      ¬ HasSingularReduction2 v Q → ¬ HasSingularReduction2 v (n • Q) := by
    intro n Q hQ
    induction n with
    | zero => simpa using hZeroTerm
    | succ n ih => rw [succ_nsmul]; exact hAdd2 _ _ ih hQ
  intro h12
  have key : ∀ k m : ℕ, k * m = 12 → HasSingularReduction2 v (k • P) := fun k m hkm2 => by
    by_contra h
    have := hSmulCompat m _ h
    rw [smul_smul, (mul_comm m k).trans hkm2] at this
    exact this h12
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact hReductionBound ⟨by simp, by simp⟩
  obtain ⟨z₀, hz₀, hzSmall⟩ : ∃ z : K, z ≠ 0 ∧ v z < 1 := by
    rcases hAB with h | h
    · exact ⟨A, h, hA⟩
    · exact ⟨B, h, hB⟩
  obtain ⟨n, hn, hγ⟩ := exists_negative_exp_valuation_step v hz₀ hzSmall
  have hReduction26 : ¬ (v A ≤ WithZero.exp n ^ 4 ∧ v B ≤ WithZero.exp n ^ 6) := by
    rintro ⟨h4, h6⟩
    refine hReductionBound ⟨h4.trans ?_, h6.trans ?_⟩
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
  exact not_all_four_multiples_singular hγ hVSpec3 hVal hA hReduction26 P (by simpa using key 1 12 rfl)
    (key 2 6 rfl) (key 3 4 rfl) (key 4 3 rfl)

end ArithmeticResults
