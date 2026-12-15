/- Reading edition
Computes interlacing tails and the mass difference κ for adjacent level weights to
specialize the row interpolation Gram bound to scaled shear inputs.
-/

import P.NumberFields.T.TwoRowInterpolationBoundAssemblyPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace TwoRowInterpolationGramLowerBound

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem isFrame_shear {A : Type} (t : ResidueClosureWittVectors p) {w : Matrix Bool A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) :
    IsFrame2 (twoRowShear t w) := by
  unfold IsFrame2 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (twoRowShear t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [twoRowShear, inverseBasisMatrix, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have hEval := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := hEval false
  have h1 := hEval true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem adjacent_false_tail {n : ℕ} (j : Fin n) (l : ℕ) :
    level2 (fun i => adjacentLevelWeights j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold level2 adjacentLevelWeights
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem adjacent_true_tail {n : ℕ} (j : Fin n) (l : ℕ) :
    level2 (fun i => adjacentLevelWeights j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold level2 adjacentLevelWeights
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have hNonzero : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [hNonzero]

theorem adjacent_tails_interlace {n : ℕ} (j : Fin n) :
    InterlacingTails (fun i => adjacentLevelWeights j (false, i)) fun i => adjacentLevelWeights j (true, i) := by
  intro l
  rw [adjacent_false_tail, adjacent_false_tail, adjacent_true_tail]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem adjacent_mass_sub_eq_kappa {n : ℕ} (j : Fin n) (κ : ℝ) :
    EffectiveMixedShimuraModelForm.mass2 n κ (fun i => adjacentLevelWeights j (false,
        i)) - EffectiveMixedShimuraModelForm.mass2 n κ (fun i => adjacentLevelWeights j (true, i)) = κ := by
  have hX : EffectiveMixedShimuraModelForm.mass2 n κ (fun i => adjacentLevelWeights j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold EffectiveMixedShimuraModelForm.mass2 adjacentLevelWeights
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : EffectiveMixedShimuraModelForm.mass2 n κ (fun i => adjacentLevelWeights j (true, i)) = (j : ℕ) * κ := by
    unfold EffectiveMixedShimuraModelForm.mass2 adjacentLevelWeights
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have hNonzero : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [hNonzero]
  rw [hX, hY]; ring

theorem adjacent_norm_eq_of_frames {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
    {ξ : WittFrameCombination W n} {κ : ℝ}
    (hR : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n))
    {w w' : Matrix Bool A (ResidueClosureWittVectors p)} (j : Fin n) (hDataZ : Uniform2 (fun ω α =>
        Z α ω)) (hw : IsFrame2 w) (hw' : IsFrame2 w') :
    norm2 (ξ Z w (adjacentLevelWeights j)) = norm2 (ξ Z w' (adjacentLevelWeights j)) := by
  have h := hR.gram Z w (adjacentLevelWeights j) (adjacentLevelWeights j) hDataZ hw
  have h' := hR.gram Z w' (adjacentLevelWeights j) (adjacentLevelWeights j) hDataZ hw'
  rw [MetricCone2.inner_self] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (MetricCone2.normOf_nonneg _) (MetricCone2.normOf_nonneg _) two_ne_zero).1 h

theorem dist_smul_self_of_le_one {X : Type*} [MetricSpace X] [MetricCone X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * norm2 x := by
  have h := MetricCone.dist_scale c 1 x
  rw [one_smul] at h
  rw [h, MetricCone.norm2, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end TwoRowInterpolationGramLowerBound

open TwoRowInterpolationGramLowerBound in
theorem adjacent_gram_bound_of_row_bound : TwoRowInterpolationGramLowerBound := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s hDataZ hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (adjacentLevelWeights j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j)) s hDataZ hw inj
    (fun _ => adjacent_tails_interlace j) hN hs
  have hNormInvar : ∀ t : ResidueClosureWittVectors p, norm2 (ξ Z (twoRowShear t w) (adjacentLevelWeights j)) =
      norm2 (ξ Z w (adjacentLevelWeights j)) :=
    fun t => adjacent_norm_eq_of_frames hR Z j hDataZ (isFrame_shear t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, adjacent_mass_sub_eq_kappa]
  change _ = ∑ v, norm2 (ξ Z w (adjacentLevelWeights j)) * (norm2 (ξ Z w (adjacentLevelWeights j)) -
    dist (c v • ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j)) (ξ Z (twoRowShear (N v :
        ResidueClosureWittVectors p) w) (adjacentLevelWeights j))) - κ
  simp only [dist_smul_self_of_le_one (hc _), hNormInvar, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
