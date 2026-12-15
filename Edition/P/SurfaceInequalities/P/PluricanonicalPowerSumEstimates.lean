/- Reading edition
Collects finite-family monotone bound merging, a power-sum inequality for exponents in (0,
2], and an embedding-wise bound of a pluricanonical coefficient by a weighted sum of
squared derivative sizes.
-/

import P.SurfaceInequalities.A.ArchimedeanBoundsOnIntegralClosure

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.FiniteMassBound
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurveData
open scoped ENNReal NNReal TensorProduct

lemma exists_uniform_bound_finset_of_mono {ι : Type} (P : ι → ℝ → Prop) (mono : ∀ i r r', r ≤ r' → P i r → P i r') (s : Finset ι)
    (h : ∀ i ∈ s, ∃ r, P i r) : ∃ r, ∀ i ∈ s, P i r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨r1, h1⟩ := h j (Finset.mem_insert_self j s)
    obtain ⟨r2, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max r1 r2, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ (le_max_left _ _) h1
    · exact mono _ _ _ (le_max_right _ _) (h2 i hi)

lemma sum_rpow_le_card_succ_mul_sum_rpow {ι : Type} (s : Finset ι) (x : ι → ℝ≥0∞) (p : ℝ) (hp0 : 0 < p) (hp2 : p ≤ 2) :
    (∑ i ∈ s, x i) ^ p ≤ (s.card + 1 : ℝ≥0∞) * ∑ i ∈ s, x i ^ p := by
  classical
  rcases le_total p 1 with hp1 | hp1
  · have hsub : (∑ i ∈ s, x i) ^ p ≤ ∑ i ∈ s, x i ^ p := by
      induction s using Finset.induction_on with
      | empty => simp [ENNReal.zero_rpow_of_pos hp0]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add le_rfl ih)
    refine hsub.trans ?_
    calc ∑ i ∈ s, x i ^ p = 1 * ∑ i ∈ s, x i ^ p := (one_mul _).symm
      _ ≤ _ := by gcongr; exact le_add_self
  · refine (ENNReal.rpow_sum_le_const_mul_sum_rpow s x hp1).trans ?_
    gcongr
    calc (s.card : ℝ≥0∞) ^ (p - 1) ≤ (s.card + 1 : ℝ≥0∞) ^ (p - 1) :=
          ENNReal.rpow_le_rpow le_self_add (by linarith)
      _ ≤ (s.card + 1 : ℝ≥0∞) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le le_add_self (by linarith)
      _ = _ := ENNReal.rpow_one _

variable {E K : Type} [Field E] [Field K] [Algebra E K]

lemma exists_embedding_rpow_bound_of_sum (σ : E →+* ℂ) (d : Derivation E K K) (m : ℕ) (hm : 0 < m) (φ u : K) {ι : Type} (s : Finset ι)
    (a b : ι → K) (ha : ∀ i ∈ s, a i ∈ integralClosureAdjoin E u) (hb : ∀ i ∈ s, b i ∈ integralClosureAdjoin E u)
    (hφ : ∑ i ∈ s, b i * d (a i) ^ m = φ) :
    ∃ (C : ℝ≥0∞) (R : ℝ), C < ⊤ ∧ ∀ χ : embeddingsOver K σ, ‖χ.1 u‖ ≤ 1 →
      ‖χ.1 φ‖ₑ ^ (2 / m : ℝ) ≤
        C * ∑ i ∈ s, ‖χ.1 (d (a i))‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1 (a i)) := by
  obtain ⟨R, hR⟩ := exists_uniform_bound_finset_of_mono (fun i r => ∀ χ : embeddingsOver K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 (a i)‖ ≤ r)
    (fun i r r' h hP χ hχ => (hP χ hχ).trans h) s (fun i hi => closure_element_bounded_on_unit_disc σ u _ (ha i hi))
  obtain ⟨B, hB⟩ := exists_uniform_bound_finset_of_mono (fun i r => ∀ χ : embeddingsOver K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 (b i)‖ ≤ r)
    (fun i r r' h hP χ hχ => (hP χ hχ).trans h) s (fun i hi => closure_element_bounded_on_unit_disc σ u _ (hb i hi))
  have hSign2 : (0 : ℝ) < 2 / m := by positivity
  have hp0 : (0 : ℝ) ≤ 2 / m := hSign2.le
  have hp2 : (2 / m : ℝ) ≤ 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨(s.card + 1 : ℝ≥0∞) * ENNReal.ofReal B ^ (2 / m : ℝ), R, ?_, fun χ hχ => ?_⟩
  · exact ENNReal.mul_lt_top (by simp [ENNReal.add_lt_top])
      (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
  set y : ι → ℝ≥0∞ := fun i => ‖χ.1 (d (a i))‖ₑ
  have h1 : ‖χ.1 φ‖ₑ ≤ ENNReal.ofReal B * ∑ i ∈ s, y i ^ m := by
    rw [← hφ, map_sum, Finset.mul_sum]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [map_mul, map_pow, enorm_mul, enorm_pow]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB i hi χ hχ)
  have h2 : ∀ i ∈ s, (y i ^ m) ^ (2 / m : ℝ) =
      y i ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1 (a i)) := by
    intro i hi
    rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 (hR i hi χ hχ)), Pi.one_apply, mul_one,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (m : ℝ) * (2 / m) = ((2 : ℕ) : ℝ) := by
      have : (m : ℝ) ≠ 0 := by positivity
      field_simp; norm_num
    rw [this, ENNReal.rpow_natCast]
  calc ‖χ.1 φ‖ₑ ^ (2 / m : ℝ) ≤ (ENNReal.ofReal B * ∑ i ∈ s, y i ^ m) ^ (2 / m : ℝ) :=
        ENNReal.rpow_le_rpow h1 hp0
    _ = ENNReal.ofReal B ^ (2 / m : ℝ) * (∑ i ∈ s, y i ^ m) ^ (2 / m : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ hp0
    _ ≤ ENNReal.ofReal B ^ (2 / m : ℝ) * ((s.card + 1 : ℝ≥0∞) * ∑ i ∈ s, (y i ^ m) ^ (2 / m : ℝ)) := by
        gcongr; exact sum_rpow_le_card_succ_mul_sum_rpow s _ _ hSign2 hp2
    _ = _ := by
        rw [Finset.sum_congr rfl h2]; ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.FiniteMassBound
