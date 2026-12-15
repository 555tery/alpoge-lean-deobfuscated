/- Reading edition
Finds a nonzero lattice vector with squared norm at most twice the covolume, and uses it
to convert a period lower bound into a covolume lower bound.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

public section

noncomputable section

namespace ArithmeticResults

open Real

private theorem exists_short_lattice_combination (α β : ℝ) (hβ : β ≠ 0) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ ((m : ℝ) + n * α) ^ 2 + (n * β) ^ 2 ≤ 2 * |β| := by
  have hb : 0 < |β| := abs_pos.mpr hβ
  rcases le_or_gt 1 |β| with h1 | h1
  · exact ⟨1, 0, Or.inl one_ne_zero, by norm_num; linarith⟩
  set s := √|β| with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hb
  have hss : s ^ 2 = |β| := Real.sq_sqrt hb.le
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]; simpa using h1
  set Q : ℕ := ⌊s⁻¹⌋₊ with hQ
  have hQPos : 0 < Q := by
    rw [hQ, Nat.floor_pos]; exact (one_le_inv₀ hs0).mpr hs1.le
  have hQBound3 : (Q : ℝ) * s ≤ 1 := by
    have := Nat.floor_le (inv_nonneg.mpr hs0.le) (a := s⁻¹)
    rw [← hQ] at this
    calc (Q : ℝ) * s ≤ s⁻¹ * s := by gcongr
      _ = 1 := inv_mul_cancel₀ hs0.ne'
  have hFloorMulGtOne : 1 < ((Q : ℝ) + 1) * s := by
    have := Nat.lt_floor_add_one s⁻¹
    rw [← hQ] at this
    calc (1 : ℝ) = s⁻¹ * s := (inv_mul_cancel₀ hs0.ne').symm
      _ < ((Q : ℝ) + 1) * s := by gcongr
  obtain ⟨j, k, hkReal, hQAux4, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hQPos
  refine ⟨-j, k, Or.inr hkReal.ne', ?_⟩
  have hQLower : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hFirst : ((-j : ℤ) + (k : ℝ) * α) ^ 2 ≤ s ^ 2 := by
    have hlt : 1 / ((Q : ℝ) + 1) < s := by
      rw [div_lt_iff₀ hQLower]; linarith
    have habs : |((-j : ℤ) : ℝ) + (k : ℝ) * α| ≤ s := by
      have : ((-j : ℤ) : ℝ) + (k : ℝ) * α = (k : ℝ) * α - j := by push_cast; ring
      rw [this]; linarith
    calc ((-j : ℤ) + (k : ℝ) * α) ^ 2 = |((-j : ℤ) : ℝ) + (k : ℝ) * α| ^ 2 := (sq_abs _).symm
      _ ≤ s ^ 2 := by gcongr
  have h2' : ((k : ℝ) * β) ^ 2 ≤ s ^ 2 := by
    have hk : (k : ℝ) ≤ Q := by exact_mod_cast hQAux4
    have hkCast : (0 : ℝ) ≤ k := by exact_mod_cast hkReal.le
    have hKindsBound : (k : ℝ) * |β| ≤ s := by
      calc (k : ℝ) * |β| = (k : ℝ) * s * s := by rw [mul_assoc, ← sq, hss]
        _ ≤ Q * s * s := by gcongr
        _ ≤ 1 * s := by gcongr
        _ = s := one_mul s
    calc ((k : ℝ) * β) ^ 2 = ((k : ℝ) * |β|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      _ ≤ s ^ 2 := by gcongr
  rw [← hss]; linarith

private theorem exists_short_lattice_vector (L : PeriodPair) :
    ∃ v ∈ L.lattice, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ 2 * periodCovolume L := by
  have hω₁ : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  set z := L.ω₂ / L.ω₁ with hz
  have hω₂ : L.ω₂ = z * L.ω₁ := by rw [hz, div_mul_cancel₀ _ hω₁]
  have hMapAux4 : z.im ≠ 0 := by
    intro h0
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have := (LinearIndependent.pair_iff.mp L.indep) z.re (-1) (by
      rw [hω₂, hzr]; simp [Complex.real_smul])
    norm_num at this
  obtain ⟨m, n, hmn, hle⟩ := exists_short_lattice_combination z.re z.im hMapAux4
  have hWitness : (m : ℂ) * L.ω₁ + n * L.ω₂ = ((m : ℂ) + n * z) * L.ω₁ := by rw [hω₂]; ring
  have hTailBound : ((m : ℂ) + n * z).re = (m : ℝ) + n * z.re := by simp
  have hIm : ((m : ℂ) + n * z).im = n * z.im := by simp
  have hCovolumePos2 : periodCovolume L = |z.im| * Complex.normSq L.ω₁ := by
    have : (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(z.im * Complex.normSq L.ω₁) := by
      rw [hω₂]; simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re]; ring
    rw [periodCovolume, this, abs_neg, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
  refine ⟨(m : ℂ) * L.ω₁ + n * L.ω₂, L.mem_lattice.mpr ⟨m, n, rfl⟩, ?_, ?_⟩
  · rw [hWitness]
    refine mul_ne_zero (fun h ↦ ?_) hω₁
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    rw [hIm, Complex.zero_im] at h1
    rw [hTailBound, Complex.zero_re] at h2
    have hn : (n : ℝ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hMapAux4
    have hm : (m : ℝ) = 0 := by rw [hn] at h2; simpa using h2
    rcases hmn with h | h
    · exact h (by exact_mod_cast hm)
    · exact h (by exact_mod_cast hn)
  · rw [hWitness, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, hTailBound, hIm,
      hCovolumePos2]
    have := Complex.normSq_nonneg L.ω₁
    nlinarith

theorem covolume_bound_of_period_bound : CovolumeBoundOfPeriodBound := by
  intro hS W L hL
  obtain ⟨v, hFactorEq13, hNz2, hValMax⟩ := exists_short_lattice_vector L
  have hsize : 0 ≤ invariantSize W := le_max_of_le_left (by positivity)
  have hρ := hS W L hL v hFactorEq13 hNz2
  have hsq : invariantSize W ^ (-(1 / 6 : ℝ)) = (invariantSize W ^ (-(1 / 12 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsize]; norm_num
  have h0 : 0 ≤ invariantSize W ^ (-(1 / 12 : ℝ)) := Real.rpow_nonneg hsize _
  have : (invariantSize W ^ (-(1 / 12 : ℝ))) ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
  rw [hsq]; linarith

end ArithmeticResults
