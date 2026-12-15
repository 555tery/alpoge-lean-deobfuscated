/- Reading edition
Combines extended adic absolute values and torsion product estimates over algebraically
closed fields to derive nonvanishing and local valuation bounds for products descending to
number fields.
-/

module

public import P.Consequences.L.LocalTorsionProductReductionStatements

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve

private theorem jInv_baseChange {F K : Type} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) : jInv2 (W.baseChange K) = algebraMap F K (jInv2 W) := by
  simp [jInv2, baseChange, map_c₄, map_Δ]

private theorem trivial_abs_apply {K : Type} [Field K] [DecidablePred fun x : K => x = 0] (x : K) :
    AbsoluteValue.trivial (S := ℝ) x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]

private theorem trivial_abs_nonarchimedean {K : Type} [Field K] [DecidablePred fun x : K => x = 0] :
    IsNonarchimedean (AbsoluteValue.trivial (R := K) (S := ℝ)) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · exact (trivial_abs_apply _).trans
      ((AbsoluteValue.trivial_apply (S := ℝ) hx).symm.le.trans (le_max_left _ _))

private theorem projectiveVanishingOrder_zero {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    projectiveVanishingOrder w (0 : F) = 0 := by
  simp [projectiveVanishingOrder]

theorem geometric_bounds_of_closed_field : ClosedFieldImpliesGeometricBounds := by
  classical
  intro hLimit4 hint hclosed F _ _ W p T ρ hΔ hp hp3 hT hρ
  have hDiscriminantNe2 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have hRhoPos : ρ ≠ 0 := by
    rintro rfl
    have h := hint _ AbsoluteValue.trivial _ trivial_abs_nonarchimedean hDiscriminantNe2 (trivial_abs_apply _)
      (trivial_abs_apply _) (trivial_abs_apply _) (trivial_abs_apply _) p T hp hp3 hT
    rw [← hρ, map_zero, map_zero, AbsoluteValue.trivial_apply hDiscriminantNe2, one_pow] at h
    norm_num at h
  refine ⟨hRhoPos, fun w => ?_⟩
  obtain ⟨v, q, hWitness, hq, hvx⟩ := hLimit4 F w
  have hPowBound8 (x : F) (n : ℕ) (hx : x ≠ 0) :
      v (algebraMap F _ x) ^ n = q ^ (-(n * projectiveVanishingOrder w x)) := by
    rw [hvx x hx, ← zpow_natCast, ← zpow_mul]
    ring_nf
  have hle (m n : ℤ) : q ^ m ≤ q ^ n ↔ m ≤ n := zpow_le_zpow_iff_right₀ hq
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by have := hp.one_le; omega
  obtain ⟨hUpper, hEstimate4⟩ := hclosed _ v _ hWitness hDiscriminantNe2 p T hp hp3 hT
  rw [jInv_baseChange, ← hρ] at hUpper hEstimate4
  constructor
  · intro hj
    have hj1 : v (algebraMap F _ (jInv2 W)) ≤ 1 := by
      by_cases hj0 : jInv2 W = 0
      · simp [hj0]
      · rw [hvx _ hj0]
        exact zpow_le_one_of_nonpos₀ hq.le (by omega)
    have h := hUpper hj1
    rw [← map_ofNat (algebraMap F (AlgebraicClosure F)) 6, hPowBound8 _ _ (by norm_num), hvx _ hRhoPos,
      hle] at h
    push_cast [hp1] at h
    linarith
  · intro hj
    have hj0 : jInv2 W ≠ 0 := fun h => by simp [h, projectiveVanishingOrder_zero] at hj
    rcases hEstimate4 (by rw [hvx _ hj0]; exact one_lt_zpow₀ hq (by omega)) with h | h
    · left
      rw [hPowBound8 _ _ hj0, hvx _ hRhoPos, hle, hp1] at h
      linarith
    · right
      rw [hPowBound8 _ _ hRhoPos, hPowBound8 _ _ hj0, ← zpow_add₀ (one_pos.trans hq).ne', ← zpow_zero q] at h
      have := zpow_right_injective₀ (one_pos.trans hq) hq.ne' h
      rw [hp1] at this
      linarith

end ArithmeticResults
