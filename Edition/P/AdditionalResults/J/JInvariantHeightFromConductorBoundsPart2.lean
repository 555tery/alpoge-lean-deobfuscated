/- Reading edition
Combines a height versus conductor inequality with place-set estimates to bound the height
of a j-invariant, and chooses an explicit pole cutoff making the resulting coefficient
strictly less than one.
-/

module
public import P.AdditionalResults.J.JInvariantRadicalBoundPart2
public import P.AdditionalResults.H.HeightsOfIntegersAndShifts

@[expose] public section

namespace NumberFieldHeights

open NumberField IsDedekindDomain Real Module StatementData

variable {F : Type} [Field F] [NumberField F]

theorem heightConductor_of_hyp {d : ℕ} {ε A : ℝ} (h : FieldInequalityAt d ε A) (hd : finrank ℚ F = d) :
    HeightRadicalBound F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx0 hx1 => h F hd x hx0 hx1

theorem height_j_le {κ c : ℝ} (habc : HeightRadicalBound F κ c) (hκ : 0 ≤ κ) {j : F} (hj0 : j ≠ 0)
    (hj1 : j ≠ 1728) {n M : ℕ} (h6 : 6 ∣ n) (hn : n ≠ 0) (hM : 0 < M) {η : ℝ}
    (hE : normalizedLogNormSum3 (smallZeroPlaces n j) + normalizedLogNormSum3 (boundedPolePlaces n M j) ≤ η * (ht j + 1))
    (hθ : κ * (5 / 6 + 1 / M + η) < 1) :
    ht j ≤ (κ * (log n + η + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + η)) := by
  set x : F := j / 1728 with hxDef
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := div_ne_zero hj0 h1728
  have hx1 : x ≠ 1 := by
    intro h
    apply hj1
    rw [hxDef, div_eq_one_iff_eq h1728] at h
    exact h
  have h1 := habc x hx0 hx1
  have h2 := logRadical_j_div_1728_le hj0 hj1 h6 hn hM
  have h3 : ht j ≤ ht x + log 1728 := by
    have := ht_le_ht_div_natCast_add j (n := 1728) (by norm_num)
    simpa using this
  have hInt2 : 0 < 1 - κ * (5 / 6 + 1 / M + η) := by linarith
  rw [le_div_iff₀ hInt2]
  nlinarith [mul_le_mul_of_nonneg_left h2 hκ, mul_le_mul_of_nonneg_left hE hκ]

noncomputable def poleCutoff (κ : ℝ) : ℕ := ⌈36 * κ / (6 - 5 * κ)⌉₊ + 1

theorem poleCutoff_spec {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 6 / 5) :
    0 < poleCutoff κ ∧
      κ * (5 / 6 + 1 / poleCutoff κ + 2 / poleCutoff κ) ≤ 1 - (6 - 5 * κ) / 12 := by
  have hpos : 0 < 6 - 5 * κ := by linarith
  have hM : 36 * κ / (6 - 5 * κ) < (poleCutoff κ : ℝ) := by
    unfold poleCutoff
    push_cast
    linarith [Nat.le_ceil (36 * κ / (6 - 5 * κ))]
  have hMPos : (0 : ℝ) < poleCutoff κ :=
    lt_of_le_of_lt (div_nonneg (by linarith) hpos.le) hM
  refine ⟨by exact_mod_cast hMPos, ?_⟩
  have hlt : 36 * κ < poleCutoff κ * (6 - 5 * κ) := by rwa [div_lt_iff₀ hpos] at hM
  have key : 3 * κ / poleCutoff κ < (6 - 5 * κ) / 12 := by
    rw [div_lt_div_iff₀ hMPos (by norm_num)]
    nlinarith
  have e : κ * (5 / 6 + 1 / (poleCutoff κ : ℝ) + 2 / poleCutoff κ) =
      5 * κ / 6 + 3 * κ / poleCutoff κ := by ring
  rw [e]
  linarith

end NumberFieldHeights
