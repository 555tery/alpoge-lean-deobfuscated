/- Reading edition
Combines determinant and multiplication formulas for a column update of the identity with
pivoted triangular factorization to establish torsion scale admissibility.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField ArithmeticCore.UniformExplicitBoundsForm

namespace TorsionScaleAdmissibility
variable {F : Type} [Field F]

theorem det_one_update_col {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → F) :
    ((1 : Matrix ι ι F).updateCol i₀ c).det = c i₀ := by
  have h : c = fun k => ∑ i, c i • (1 : Matrix ι ι F) k i := by
    ext k; simp [Matrix.one_apply]
  conv_lhs => rw [h]
  rw [Matrix.det_updateCol_sum, Matrix.det_one]
  simp

theorem one_update_col_mul_apply {ι κ : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → F)
    (M : Matrix ι κ F) (l : ι) (k : κ) :
    ((1 : Matrix ι ι F).updateCol i₀ c * M) l k = c l * M i₀ k + if l = i₀ then 0 else M l k := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [Matrix.updateCol_self]
  congr 1
  rw [Finset.sum_congr rfl fun m hm => by
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hm)]]
  simp [Matrix.one_apply]

theorem scaled_entry_of_updated_col_inverse {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (i₀ : ι) (a : ι → F)
    (u : F) (hu : u ≠ 0) (ha : a i₀ ≠ 0) (N : Matrix ι κ F) (Y : Matrix ι κ F)
    (B : Matrix κ κ F)
    (h : ((1 : Matrix ι ι F).updateCol i₀ fun l => a l / u)⁻¹ * N = Y * B) (l : ι) (k : κ) :
    u * N l k = ∑ i, (u * (if l = i₀ then 0 else Y l i) + a l * Y i₀ i) * B i k := by
  set A := (1 : Matrix ι ι F).updateCol i₀ fun l => a l / u with hA
  have hDetUnit : IsUnit A.det := by
    rw [hA, det_one_update_col]
    exact (div_ne_zero ha hu).isUnit
  have hN : N = A * (Y * B) := by
    rw [← h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDetUnit, Matrix.one_mul]
  rw [hN, hA, one_update_col_mul_apply]
  simp only [Matrix.mul_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  split_ifs
  · simp
    field_simp
  · field_simp
    ring

theorem chosen_factorization_upper_triangular (hD : TriangularFactorization) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) :
    M = (reductionPair M τ).1 * (reductionPair M τ).2 ∧ ∀ i k, k < i → (reductionPair M τ).2 i k = 0 := by
  unfold reductionPair
  split_ifs with h
  · have hex : ∃ p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F, PivotedFactorizationConditions M τ p.1 p.2 := by
      obtain ⟨Y, B, hYB⟩ := hD F ι n M τ h
      exact ⟨(Y, B), hYB⟩
    have := Classical.epsilon_spec hex
    exact ⟨this.1, this.2.1⟩
  · exact ⟨(Matrix.mul_one M).symm, fun i k hik => Matrix.one_apply_ne hik.ne'⟩

end TorsionScaleAdmissibility

open TorsionScaleAdmissibility in
theorem torsion_scale_admissibility : TorsionScaleAdmissibility := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  have hx : ∀ l, d.x l ≠ 0 := hP.2.2.2.2.2.2.2.2.2.2.2.1.ne_zero
  have hu : ∀ a, d.u a ≠ 0 := fun a => (hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 a).1
  have hNe : ∀ b, d.inverseScale2 b ≠ 0 := by
    intro b
    unfold HeightSetup.inverseScale2
    split_ifs
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne')
    · exact one_ne_zero
  refine ⟨by simp [HeightSetup.stageRepresentatives, HeightSetup.inverseScale2], fun f => ?_⟩
  dsimp only [HeightSetup.exists_routing, HeightSetup.stageRepresentatives]
  refine ⟨fun l => ⟨?_, ?_⟩, rfl, fun j => ⟨?_, ?_, fun l k' => ?_, ?_⟩⟩
  · have hz : d.u (ch.shape f).real ^ (-((ch.shape f).e l)) =
        d.u (ch.shape f).real ^ (-((ch.shape f).e l)).toNat /
          d.u (ch.shape f).real ^ ((ch.shape f).e l).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hu _)]
      congr 1
      omega
    rw [hz]
    have := pow_ne_zero ((ch.shape f).e l).toNat (hu (ch.shape f).real)
    field_simp
  · exact div_mul_cancel₀ _ (mul_ne_zero (hx l) (zpow_ne_zero _ (hu _)))
  · intro h i
    simp [h]
  · intro q hq
    exact (chosen_factorization_upper_triangular hD _ _).2 _ _ hq
  · have hfr : (d.exists_routing ch).eventual_base_mem (d.stageRepresentatives ch e) j l k' = d.eventual_base_mem (ch.π j) j l k' := rfl
    change _ * _ * (d.exists_routing ch).eventual_base_mem (d.stageRepresentatives ch e) j l k' = _
    rw [hfr]
    have hM : d.scaledStageMatrix ch (ch.shape f) j =
        (d.stageFactorization ch f j).1 * (d.stageFactorization ch f j).2 :=
      (chosen_factorization_upper_triangular hD _ _).1
    unfold HeightSetup.scaledStageMatrix at hM
    rw [Matrix.mul_assoc] at hM
    by_cases hk : (ch.shape f).kind = 1
    · simp only [rectanglePlaceMatrix, hk, ↓reduceIte] at hM
      have hApplied := scaled_entry_of_updated_col_inverse (ch.shape f).i₀ (fun l => ((ch.shape f).e l : F)) _ (hu _)
        (by exact_mod_cast (hC.1 f).2.2 hk) _ _ _ hM l k'
      rw [Matrix.mul_diagonal] at hApplied
      simp only [hk, true_and, ↓reduceIte]
      linear_combination hApplied
    · simp only [rectanglePlaceMatrix, hk, ↓reduceIte, Matrix.one_mul] at hM
      have h3 := congrFun (congrFun hM l) k'
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at h3
      simp only [hk, false_and, ↓reduceIte, mul_zero, add_zero, mul_assoc, ← Finset.mul_sum, ← h3]
      ring
  · rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hNe _)))
end ArithmeticCore.FixedDegree2
