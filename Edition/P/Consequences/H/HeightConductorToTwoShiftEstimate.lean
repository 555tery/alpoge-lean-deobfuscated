/- Reading edition
Combines valuation bounds outside a finite prime set with a height-conductor hypothesis at
exponent 1/4 to obtain a two-shift estimate with constant 20|A| + 100.
-/

module
public import P.Consequences.U.UniformAbcDiophantineConsequences
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport
public import P.Consequences.L.LogarithmicRadicalValuationBounds
public import P.Consequences.H.HeightInvarianceAndRootBound
public import P.Consequences.P.PrimeSupportUnderFieldExtension
public import P.Consequences.B.BoundedDegreeRootExtension

@[expose] public section

namespace ArithmeticResults

open NumberField IsDedekindDomain Module Polynomial StatementData

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_le_one_of_isIntegral3 (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private theorem valuation_le_exp_neg_of_outside_set {S : Finset (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    {z : F} (h : HasPowerValuationsOutside S m z) {v : HeightOneSpectrum (𝓞 F)} (hWitness : v ∉ S)
    (hz : v.valuation F z < 1) : v.valuation F z ≤ WithZero.exp (-(m : ℤ)) := by
  obtain ⟨w, hw0, hw⟩ := h v hWitness
  have hvw : v.valuation F w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw0
  have hz' : v.valuation F z = v.valuation F w ^ m := by
    rw [map_div₀, map_pow] at hw
    exact (div_eq_one_iff_eq (pow_ne_zero _ hvw)).mp hw
  rw [hz'] at hz ⊢
  have hlt : v.valuation F w < 1 := by
    by_contra hControl4
    rw [not_lt] at hControl4
    exact absurd hz (not_lt.mpr (one_le_pow_of_one_le' hControl4 m))
  have hle : v.valuation F w ≤ WithZero.exp (-1) := by
    rw [← WithZero.exp_log hvw] at hlt ⊢
    rw [WithZero.exp_lt_one_iff] at hlt
    rw [WithZero.exp_le_exp]
    omega
  calc v.valuation F w ^ m ≤ WithZero.exp (-1) ^ m := pow_le_pow_left' hle m
    _ = WithZero.exp (-(m : ℤ)) := by
      rw [← WithZero.exp_nsmul]
      congr 1
      simp

theorem two_shift_bound_of_height_conductor : TwoPowerBoundOfHeightConductor := by
  classical
  intro d A hA F _ _ hd S m e₁ e₂ x hm he₁ he₂ he hx hx₁ hx₂ hp₁ hp₂
  set δ := e₂ - e₁ with hδ
  have hDeltaNonneg : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  set ξ := (x - e₁) / δ with hξ
  have hXiNeZero : ξ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₁) hDeltaNonneg
  have hXiSubOne : ξ - 1 = (x - e₂) / δ := by
    rw [hξ, div_sub_one hDeltaNonneg, hδ]
    ring
  have hXi4 : ξ ≠ 1 := by
    intro h
    have : (x - e₂) / δ = 0 := by rw [← hXiSubOne, h, sub_self]
    exact div_ne_zero (sub_ne_zero.mpr hx₂) hDeltaNonneg this
  have hxEq2 : x = e₁ + ξ * δ := by
    rw [hξ, div_mul_cancel₀ _ hDeltaNonneg]
    ring
  set T := S ∪ valuationSupport δ with hT
  have hValOne : ∀ v ∉ T, v.valuation F δ = 1 := by
    intro v hWitness
    simp only [hT, Finset.mem_union, not_or] at hWitness
    by_contra h
    exact hWitness.2 ((mem_valuationSupport_iff hDeltaNonneg).mpr h)
  have hST : ∀ v ∉ T, v ∉ S := fun v hWitness hMem => hWitness (Finset.mem_union_left _ hMem)
  have hsub : ∀ v ∉ T, ∀ e : F, IsIntegral ℤ e → v.valuation F (x - e) ≤ 1 := by
    intro v hWitness e heBound2
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (hx v (hST v hWitness)) (valuation_le_one_of_isIntegral3 v heBound2))
  have hValXi2 : ∀ v ∉ T, v.valuation F ξ = v.valuation F (x - e₁) := by
    intro v hWitness
    rw [hξ, map_div₀, hValOne v hWitness, div_one]
  have hValXiSubOne : ∀ v ∉ T, v.valuation F (ξ - 1) = v.valuation F (x - e₂) := by
    intro v hWitness
    rw [hXiSubOne, map_div₀, hValOne v hWitness, div_one]
  have hm0 : 0 < m := by omega
  set r : ℕ := ⌈ht ξ⌉₊ + 1 with hr
  have hr0 : 0 < r := Nat.succ_pos _
  have hRadicalLe2 := radical_le_of_valuation_thresholds hXiNeZero hXi4 T m m r hm0 hm0 hr0
    (fun v hWitness h => by
      rw [hValXi2 v hWitness] at h ⊢
      exact valuation_le_exp_neg_of_outside_set hp₁ (hST v hWitness) h)
    (fun v hWitness h => by
      rw [hValXi2 v hWitness] at h
      exact absurd (hsub v hWitness e₁ he₁) (not_le.mpr h))
    (fun v hWitness h => by
      rw [hValXiSubOne v hWitness] at h ⊢
      exact valuation_le_exp_neg_of_outside_set hp₂ (hST v hWitness) h)
  have hHtXiNonneg := ht_nonneg ξ
  have hHtE1Nonneg := ht_nonneg e₁
  have hHtE2Nonneg := ht_nonneg e₂
  have hZeroMem := normalized_log_norm_nonneg S
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLogTwoLtOne : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hCubeLe : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : ht ξ / r ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hr0), hr]
    push_cast
    linarith [Nat.le_ceil (ht ξ)]
  have hHtXiDiv : ht ξ / m ≤ ht ξ / 3 := div_le_div_of_nonneg_left hHtXiNonneg (by norm_num) hCubeLe
  have hHtXiSubOne : ht (ξ - 1) ≤ ht ξ + Real.log 2 := by
    simpa using ht_sub_le ξ 1
  have hHtXiSubOneDiv : ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / 3 := by
    calc ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / m := by gcongr
      _ ≤ (ht ξ + Real.log 2) / 3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hCubeLe
  have hDeltaHeight2 : ht δ ≤ ht e₂ + ht e₁ + Real.log 2 := ht_sub_le e₂ e₁
  have hTLe3 : normalizedLogNormSum T ≤ normalizedLogNormSum S + 2 * ht δ :=
    le_trans (normalized_log_norm_union_le _ _) (by linarith [support_log_norm_le_twice_ht δ])
  have habc := hA F hd ξ hXiNeZero hXi4
  have hxh : ht x ≤ ht e₁ + ht ξ + ht δ + Real.log 2 := by
    rw [hxEq2]
    linarith [ht_add_le e₁ (ξ * δ), ht_mul_le ξ δ]
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hAbsA := abs_nonneg A
  nlinarith [mul_nonneg hAbsA hHtE1Nonneg, mul_nonneg hAbsA hHtE2Nonneg, mul_nonneg hAbsA hZeroMem,
    mul_nonneg hAbsA hD]

end ArithmeticResults
