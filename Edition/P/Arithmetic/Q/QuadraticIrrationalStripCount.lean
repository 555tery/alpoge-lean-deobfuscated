/- Reading edition
Combines a separation estimate with a lattice count for quadratic irrational slopes to
bound constrained integer points in a dyadic strip by C y⁴².
-/

module
public import P.Arithmetic.D.DyadicStripCountingNearTwoLines
public import P.Arithmetic.D.DyadicDecompositionCounting

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace QuadraticIrrationalStrip
open MvPolynomial

theorem quadratic_irrational_strip_bound (a : ℝ) (ha : Irrational a) (hdeg : (minpoly ℚ a).natDegree = 2)
    (hRegion : IrrationalLineCount) : ∃ IsKeyConsistent : ℝ, 0 ≤ IsKeyConsistent ∧ ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ IsKeyConsistent * (1 + l * (w + w)) := by
  obtain ⟨IsKeyConsistent, hEval6⟩ := hRegion a 1 ha (by rw [hdeg])
  have hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ IsKeyConsistent * (1 + l * (w + w)) := by
    intro s t w l T hw hl hT
    have h := hEval6 s t w l T hw hl hT
    simpa using h
  refine ⟨IsKeyConsistent, ?_, hR⟩
  have h := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
  simpa using h

theorem shifted_linear_form_abs_le (a b κ B u v : ℝ) (hWitness : v ≤ 2 * B) (hκ : 0 ≤ κ) (hu : |u - a * v| ≤ κ * v) :
    |u - a * v - b| ≤ 2 * κ * B + |b| := by
  have h1 : |u - a * v - b| ≤ |u - a * v| + |b| := abs_sub _ _
  nlinarith

theorem card_quadratic_irrational_strip_le (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (a b a' b' κ smallCols Γ : ℝ) (hk : 2 ≤ k)
    (ha : Irrational a) (hdeg : (minpoly ℚ a).natDegree = 2) (hDep2 : a' ≠ a) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1 / 4) (hKappaAux3 : κ ≤ |a' - a| / 4)
    (hsupp : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (htop : ∃ m ∈ F.support, m 0 = k ∧ m 1 = k) (hProduct3 : EvenCaseSpacingBound) (hRegion : IrrationalLineCount) :
    ∃ C : ℝ, ∀ (y B : ℝ) (T : Finset (ℤ × ℤ)), 1 ≤ y → 1 ≤ B →
      (∀ z ∈ T, B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B ∧ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧
        |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ smallCols * y ^ 49 ∧
        |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
          Γ * B ^ (k - 2) * y ^ 49) →
      (T.card : ℝ) ≤ C * y ^ 42 := by
  obtain ⟨IsKeyConsistent, hInductiveBound, hR⟩ := quadratic_irrational_strip_bound a ha hdeg hRegion
  obtain ⟨K, B₀, GateVarIndex, hK, hcc⟩ :=
    dyadic_strip_count_bound F k a b a' b' κ smallCols Γ IsKeyConsistent hk hDep2 hκ hκ₁ hKappaAux3 hsupp htop hProduct3 hR
  obtain ⟨C₄, hC4_2⟩ := exists_dyadic_depth_linear (smallCols / K) 17
  have hC4Lower : 1 ≤ C₄ := by
    obtain ⟨J, -, hIndexJ⟩ := hC4_2 1 le_rfl
    have : (0 : ℝ) ≤ J := J.cast_nonneg
    linarith
  set l₀ : ℝ := max 1 B₀ with hl₀
  set w₀ : ℝ := 2 * κ * l₀ + |b| with hw₀
  have hLZeroLower : 1 ≤ l₀ := le_max_left _ _
  have hWZeroNonneg2 : 0 ≤ w₀ := by positivity
  set A₁ : ℝ := IsKeyConsistent * (1 + l₀ * (w₀ + w₀))
  set A₂ : ℝ := IsKeyConsistent * (1 + 2 * K)
  set A₃ : ℝ := 2 * C₄ * max GateVarIndex 0
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hAThree2 : 0 ≤ A₃ := by positivity
  refine ⟨A₁ + A₂ + A₃, fun y B T hy hB hT => ?_⟩
  have hy0 : 0 < y := by linarith
  have hYPowBound2 : 1 ≤ y ^ 42 := one_le_pow₀ hy
  have hB0 : 0 < B := by linarith
  by_cases hBs : B < B₀
  · have h1 : (T.card : ℝ) ≤ A₁ := by
      refine hR b (3 * B / 2) w₀ l₀ T hWZeroNonneg2 hLZeroLower fun z hz => ?_
      obtain ⟨h1, h2, h3, -⟩ := hT z hz
      have hs := shifted_linear_form_abs_le a b κ B z.1 z.2 h2 hκ.le h3
      have hAbsLogLe : B ≤ l₀ := le_trans hBs.le (le_max_right _ _)
      refine ⟨by nlinarith, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  · push Not at hBs
    obtain ⟨J, hJ1, hJ2⟩ := hC4_2 y hy
    have hPowerEstimate12 : 0 < K * y ^ 32 := by positivity
    have hSigmaZero : 0 < K * y ^ 32 / B := by positivity
    have hMainBound := card_le_dyadic_decomposition T (fun z => (z.1 : ℝ) - a * z.2 - b) (K * y ^ 32 / B)
      (IsKeyConsistent * (1 + 2 * K * y ^ 32)) (max GateVarIndex 0 * y ^ 41) J hSigmaZero ?_ ?_ ?_
    · have hIndexJ : ((J : ℝ) + 1) ≤ C₄ * y := hJ2
      have hPowThirtyTwoLe : y ^ 32 ≤ y ^ 42 := pow_le_pow_right₀ hy (by norm_num)
      have hQ : 0 ≤ max GateVarIndex 0 * y ^ 41 := by positivity
      have e1 : IsKeyConsistent * (1 + 2 * K * y ^ 32) ≤ A₂ * y ^ 42 := by
        have : 1 + 2 * K * y ^ 32 ≤ (1 + 2 * K) * y ^ 42 := by nlinarith
        calc IsKeyConsistent * (1 + 2 * K * y ^ 32) ≤ IsKeyConsistent * ((1 + 2 * K) * y ^ 42) :=
              mul_le_mul_of_nonneg_left this hInductiveBound
          _ = A₂ * y ^ 42 := by ring
      have e2 : 2 * ((J : ℝ) + 1) * (max GateVarIndex 0 * y ^ 41) ≤ A₃ * y ^ 42 := by
        calc 2 * ((J : ℝ) + 1) * (max GateVarIndex 0 * y ^ 41) ≤ 2 * (C₄ * y) * (max GateVarIndex 0 * y ^ 41) := by
              gcongr
          _ = A₃ * y ^ 42 := by ring
      have e3 : 0 ≤ A₁ * y ^ 42 := by positivity
      calc (T.card : ℝ) ≤ IsKeyConsistent * (1 + 2 * K * y ^ 32) + 2 * ((J : ℝ) + 1) * (max GateVarIndex 0 * y ^ 41) := by
            exact_mod_cast hMainBound
        _ ≤ (A₁ + A₂ + A₃) * y ^ 42 := by nlinarith
    · intro z hz
      obtain ⟨h1, -, -, h4, -⟩ := hT z hz
      have hWitness : (0 : ℝ) < z.2 := by linarith
      have hCs : 0 ≤ smallCols * y ^ 49 := le_trans (by positivity) h4
      rw [show K * y ^ 32 / B * 2 ^ (J + 1) = K * y ^ 32 * 2 ^ (J + 1) / B by ring, lt_div_iff₀ hB0]
      have e1 : |(z.1 : ℝ) - a * z.2 - b| * B ≤ smallCols * y ^ 49 :=
        le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h4
      have e2 : smallCols * y ^ 49 = smallCols / K * y ^ 17 * (K * y ^ 32) := by
        field_simp
      have e3 : smallCols / K * y ^ 17 * (K * y ^ 32) < 2 ^ (J + 1) * (K * y ^ 32) :=
        mul_lt_mul_of_pos_right hJ1 hPowerEstimate12
      linarith
    · refine le_trans (hR b (3 * B / 2) (K * y ^ 32 / B) B _ hSigmaZero.le hB fun z hz => ?_) (le_of_eq ?_)
      · rw [Finset.mem_filter] at hz
        obtain ⟨h1, h2, -⟩ := hT z hz.1
        refine ⟨hz.2.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith
      · congr 1
        field_simp
        ring
    · intro σ hσ
      constructor
      · refine le_trans (hcc y B σ 1 _ hy hBs hB hσ (Or.inl rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _
      · refine le_trans (hcc y B σ (-1) _ hy hBs hB hσ (Or.inr rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _

end QuadraticIrrationalStrip
end ArithmeticCore.Deduction2.BinaryValues2
