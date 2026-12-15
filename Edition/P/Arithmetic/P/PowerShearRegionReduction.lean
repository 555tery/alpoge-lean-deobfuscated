/- Reading edition
Uses polynomial shears of opposite signs to cover a power-shaped region and transfer
counting estimates from one-sided regions and their common boundary.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial

namespace PowerShearReduction

theorem rpow_rat_nat_cast (x : ℝ) (n : ℕ) : x ^ (((n : ℚ)) : ℝ) = x ^ n := by
  rw [Rat.cast_natCast, Real.rpow_natCast]

variable {σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2} {n : ℕ} {a s : ℚ}

theorem shear_mem_power_region_iff (hσ : ∀ z, automorphismPointMap σ z = (s * z.1 + a * z.2 ^ n, z.2)) (κ c : ℝ) (w : ℚ × ℚ) :
    automorphismPointMap σ w ∈ curveNeighborhood n a κ c ↔ |(s : ℝ)| * |(w.1 : ℝ)| ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [curveNeighborhood, Set.mem_ofPred_eq, hσ, rpow_rat_nat_cast]
  push_cast
  rw [add_sub_cancel_right, abs_mul]

theorem mem_positive_power_region_iff (κ c : ℝ) (w : ℚ × ℚ) :
    w ∈ powerSector n κ c ↔ 0 < w.1 ∧ (w.1 : ℝ) ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [powerSector, Set.mem_ofPred_eq, rpow_rat_nat_cast]

theorem power_shear_fixes_zero (hσ : ∀ z, automorphismPointMap σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) :
    automorphismPointMap σ 0 = 0 := by
  rw [hσ]
  simp [zero_pow (Nat.one_le_iff_ne_zero.1 hn)]

theorem shear_apply_inverse (hσ : ∀ z, automorphismPointMap σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) (z : ℚ × ℚ) :
    automorphismPointMap σ ((z.1 - a * z.2 ^ n) / s, z.2) = z := by
  rw [hσ]
  ext
  · simp only
    field_simp
    ring
  · rfl

theorem shear_surjective_on_int_points (hσ : ∀ z, automorphismPointMap σ z = (s * z.1 + a * z.2 ^ n, z.2)) (e : ℤ)
    (hs : s * (e * a.den) = 1) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, automorphismPointMap σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(e * (a.den * z.1 - a.num * z.2 ^ n), z.2), ?_⟩
  rw [hσ]
  ext
  · simp only
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination ((z.1 : ℚ) - a * (z.2 : ℚ) ^ n) * hs
  · rfl

theorem positive_region_subset_shear_preimage (hσ : ∀ z, automorphismPointMap σ z = (s * z.1 + a * z.2 ^ n, z.2)) {r κ c : ℝ} (hr : 0 < r)
    (hs : |(s : ℝ)| = r) {S : Set (ℚ × ℚ)} (hS : curveNeighborhood n a κ c ⊆ S) :
    powerSector n (κ / r) c ⊆ automorphismPointMap σ ⁻¹' S := by
  intro w hw
  rw [mem_positive_power_region_iff] at hw
  obtain ⟨h0, h1, h2⟩ := hw
  refine hS ((shear_mem_power_region_iff hσ κ c w).2 ⟨?_, h2⟩)
  have hAtZero : (0 : ℝ) < w.1 := by exact_mod_cast h0
  rw [hs, abs_of_pos hAtZero]
  calc r * (w.1 : ℝ) ≤ r * (κ / r * (w.2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1 hr.le
    _ = κ * (w.2 : ℝ) ^ n := by field_simp

theorem wide_preimage_of_power_region (hσ : ∀ z, automorphismPointMap σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 2 ≤ n) {κ c : ℝ}
    (hκ : 0 < κ)
    {S : Set (ℚ × ℚ)} (hS : curveNeighborhood n a κ c ⊆ S) : ContainsVerticalConeTails (automorphismPointMap σ ⁻¹' S) := by
  intro A
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max c 1) (|(s : ℝ)| * |(A : ℝ)| / κ))
  refine ⟨N, fun z hz hcz => hS ((shear_mem_power_region_iff hσ κ c z).2 ⟨?_, ?_⟩)⟩
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    have h1 : 1 < (z.2 : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (hN.trans h2)
    have hA : |(z.1 : ℝ)| ≤ |(A : ℝ)| * z.2 := by
      have : |z.1| ≤ A * z.2 := hz
      have : |(z.1 : ℝ)| ≤ A * z.2 := by exact_mod_cast this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    have hB : |(s : ℝ)| * |(A : ℝ)| < κ * z.2 := by
      rw [mul_comm κ, ← div_lt_iff₀ hκ]
      exact (le_max_right _ _).trans_lt (hN.trans h2)
    calc |(s : ℝ)| * |(z.1 : ℝ)| ≤ |(s : ℝ)| * (|(A : ℝ)| * z.2) :=
          mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      _ = (|(s : ℝ)| * |(A : ℝ)|) * z.2 := by ring
      _ ≤ (κ * z.2) * z.2 := mul_le_mul_of_nonneg_right hB.le (by linarith)
      _ = κ * (z.2 : ℝ) ^ 2 := by ring
      _ ≤ κ * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hn) hκ.le
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (hN.trans h2)

theorem power_region_subset_shear_images {σ₁ σ₂ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2} (hSigmaOneApply : ∀ z,
    automorphismPointMap σ₁ z = (s * z.1 + a * z.2 ^ n, z.2))
    (hPowerRelation : ∀ z, automorphismPointMap σ₂ z = (-s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) {κ₁ κ₂ c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) :
    curveNeighborhood n a (min κ₁ κ₂ * |(s : ℝ)|) (max c₁ c₂) ⊆
      automorphismPointMap σ₁ '' powerSector n κ₁ c₁ ∪ automorphismPointMap σ₂ '' powerSector n κ₂ c₂ ∪
          automorphismPointMap σ₁ '' {z | |z.1| ≤ 0} := by
  intro z hz
  have hs' : (0 : ℝ) < |(s : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  have key : ∀ (τ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (t : ℚ) (κ' c' : ℝ), |(t : ℝ)| = |(s : ℝ)| → min κ₁ κ₂ ≤ κ' →
      c' ≤ max c₁ c₂ →
      (∀ w, automorphismPointMap τ w = (t * w.1 + a * w.2 ^ n, w.2)) → 0 < (z.1 - a * z.2 ^ n) / t →
      ((z.1 - a * z.2 ^ n) / t, z.2) ∈ powerSector n κ' c' := by
    intro τ t κ' c' ht hκ' hc' hτ hpos
    have htne : t ≠ 0 := by
      rintro rfl
      simp at hpos
    have hz' := hz
    rw [← shear_apply_inverse hτ htne z, shear_mem_power_region_iff hτ, ht] at hz'
    obtain ⟨hb, hz2⟩ := hz'
    have hzLower : (0 : ℝ) < z.2 := lt_of_le_of_lt (le_max_of_le_left hc₁) hz2
    rw [mem_positive_power_region_iff]
    refine ⟨hpos, ?_, lt_of_le_of_lt hc' hz2⟩
    have hb' : |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := by
      simp only at hb
      have h3 : |(s : ℝ)| * |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤
          |(s : ℝ)| * (min κ₁ κ₂ * (z.2 : ℝ) ^ n) := by linarith
      exact le_of_mul_le_mul_left h3 hs'
    calc (((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)
          ≤ |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| := le_abs_self _
      _ ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := hb'
      _ ≤ κ' * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hκ' (by positivity)
  rcases lt_trichotomy ((z.1 - a * z.2 ^ n) / s) 0 with h | h | h
  · refine Or.inl (Or.inr ⟨_, key σ₂ (-s) κ₂ c₂ (by push_cast; exact abs_neg _) (min_le_right _ _)
      (le_max_right _ _) hPowerRelation ?_, shear_apply_inverse hPowerRelation (neg_ne_zero.2 hs) z⟩)
    rw [div_neg]
    exact neg_pos.2 h
  · refine Or.inr ⟨_, ?_, shear_apply_inverse hSigmaOneApply hs z⟩
    simp only [Set.mem_ofPred_eq, h, abs_zero, le_refl]
  · exact Or.inl (Or.inl ⟨_, key σ₁ s κ₁ c₁ rfl (min_le_left _ _) (le_max_left _ _) hSigmaOneApply h,
      shear_apply_inverse hSigmaOneApply hs z⟩)

theorem exceptional_or_power_saving_shear_images (hL : PowerSavingClosure) (hT : CoordinateChangeTransport) {f :
    BinaryPolynomial2} {S : Set (ℚ × ℚ)} {κ c r : ℝ}
    (hσ : ∀ z, automorphismPointMap σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) (hr : 0 < r)
    (hsr : |(s : ℝ)| = r) (hκ : 0 < κ) (hc : 0 < c) (hS : curveNeighborhood n a κ c ⊆ S)
    (hSmallDist : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, automorphismPointMap σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (hdeg : 3 ≤ f.totalDegree) (hCases : n = 1 ∨ 2 ≤ f.degreeOf 0)
    (hDegreeBound5 : (σ f).degreeOf 0 = f.degreeOf 0) (hDegree : n = 1 → (σ f).totalDegree = f.totalDegree)
    (hst : SectorConclusion (σ f) n) :
    SectorExceptionalCase f S ∨ ∃ κ' c' : ℝ, 0 < κ' ∧ 0 < c' ∧ HasPowerSavingCount f (automorphismPointMap σ '' powerSector n κ' c') ∧
      HasPowerSavingCount f (automorphismPointMap σ '' {z | |z.1| ≤ 0}) := by
  have h0 := power_shear_fixes_zero hσ hn
  have hpre : (3 ≤ (σ f).totalDegree ∧ ((n : ℚ)) ≤ 1) ∨ ContainsVerticalConeTails (automorphismPointMap σ ⁻¹' S) := by
    by_cases h1 : n = 1
    · subst h1
      exact Or.inl ⟨(hDegree rfl).symm ▸ hdeg, by norm_num⟩
    · exact Or.inr (wide_preimage_of_power_region hσ (by omega) hκ hS)
  rcases hst (automorphismPointMap σ ⁻¹' S) ⟨κ / r, c, div_pos hκ hr, hc, positive_region_subset_shear_preimage hσ hr hsr hS⟩ hpre with
    ⟨κ', c', hκ', hc', homogeneous_eq_span_variable_pow⟩ | h | ⟨h1, h2⟩
  · exact Or.inr ⟨κ', c', hκ', hc', (hT σ f _ h0).2.2.2.2.2.2 hSmallDist homogeneous_eq_span_variable_pow,
      (hT σ f _ h0).2.2.2.2.2.2 hSmallDist ((hL (σ f)).2.2 0).1⟩
  · exact Or.inl ((hT σ f S h0).2.2.2.2.2.1 h)
  · exfalso
    by_cases hn1 : n = 1
    · subst hn1
      exact h1 ⟨(hDegree rfl).symm ▸ hdeg, by norm_num⟩
    · have := hCases.resolve_left hn1
      omega

end PowerShearReduction

open PowerShearReduction in
theorem power_region_reduction : IntegerSlopeAssembly := by
  intro hL hT hC f n μ a S hf hn hWord hdeg hCases hCaseSplit
  obtain ⟨κ, c, hκ, hc, hS⟩ := hWord
  have hd : (0 : ℚ) < a.den := by exact_mod_cast a.pos
  have hs : (1 / (a.den : ℚ)) ≠ 0 := by positivity
  obtain ⟨σ₁, hSigmaOneApply, hGenerates, hSigmaOneSpec, hDegreeAux, hSigmaOneBound⟩ := hC f n μ a (1 / a.den) hf hn hs
  obtain ⟨σ₂, hPowerRelation, hSigmaTwoGenerates, hSigmaTwoSpec2, hTotalDegLe2, hSigmaTwoBound⟩ :=
      hC f n μ a (-(1 / a.den)) hf hn (neg_ne_zero.2 hs)
  have hr : (0 : ℝ) < |((1 / (a.den : ℚ) : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  rcases exceptional_or_power_saving_shear_images hL hT hSigmaOneApply hn hr rfl hκ hc hS
      (shear_surjective_on_int_points hSigmaOneApply 1 (by push_cast; field_simp))
      hdeg hCases hDegreeAux hSigmaOneBound (hCaseSplit _ hGenerates hSigmaOneSpec) with h | ⟨κ₁, c₁, hκ₁, hc₁, h₁, hl⟩
  · exact Or.inr h
  rcases exceptional_or_power_saving_shear_images hL hT hPowerRelation hn hr (by rw [Rat.cast_neg, abs_neg]) hκ hc hS
      (shear_surjective_on_int_points hPowerRelation (-1) (by push_cast; field_simp)) hdeg hCases hTotalDegLe2 hSigmaTwoBound
      (hCaseSplit _ hSigmaTwoGenerates hSigmaTwoSpec2) with h | ⟨κ₂, c₂, hκ₂, -, h₂, -⟩
  · exact Or.inr h
  refine Or.inl
    ⟨min κ₁ κ₂ * |((1 / (a.den : ℚ) : ℚ) : ℝ)|, max c₁ c₂, ?_, lt_max_of_lt_left hc₁, ?_⟩
  · exact mul_pos (lt_min hκ₁ hκ₂) hr
  · exact (hL f).1 _ _ (power_region_subset_shear_images hSigmaOneApply hPowerRelation hs hc₁.le)
      ((hL f).2.1 _ _ ((hL f).2.1 _ _ h₁ h₂) hl)
end ArithmeticCore.Deduction2.BinaryValues2
