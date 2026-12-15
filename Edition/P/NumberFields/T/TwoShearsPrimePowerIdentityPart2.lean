/- Reading edition
Combines adjacent level filtrations from two shears whose parameters differ by a unit to
obtain the prime power filtration for any shear parameter.
-/

import P.NumberFields.T.TwoRowInterpolationBoundAssemblyPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace TwoRowShearBoxIdentity

variable {p : ℕ} [Fact p.Prime]

def transformRowPair {A : Type} (a b c d : ResidueClosureWittVectors p) (w : Matrix Bool A (ResidueClosureWittVectors p)) : Matrix Bool A (ResidueClosureWittVectors p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem shear_eq_transform_row_pair {A : Type} (t : ResidueClosureWittVectors p) (w : Matrix Bool A (ResidueClosureWittVectors p)) :
    twoRowShear t w = transformRowPair 1 t 0 1 w := by
  funext α l
  cases α <;> simp [twoRowShear, inverseBasisMatrix, transformRowPair]

theorem isFrame_transform_of_isUnit_det {A : Type} {w : Matrix Bool A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) {a b c d : ResidueClosureWittVectors p}
    (h : IsUnit (a * d - b * c)) : IsFrame2 (transformRowPair a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold IsFrame2 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, transformRowPair, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have hKeyTrue := key true
  have hKeyFalse := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at hKeyTrue hKeyFalse
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * hKeyFalse - c.coeff 0 * hKeyTrue
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * hKeyTrue - b.coeff 0 * hKeyFalse
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}

theorem combination_eq_shear_of_tail_le (hξ : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) {M M' : Matrix Bool A (ResidueClosureWittVectors p)}
    (hM : IsFrame2 M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : ResidueClosureWittVectors p) (hαγ : α ≠ γ)
    (hDominates4 : ∀ m, level2 (fun i => a (α, i)) m ≤ level2 (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.shearMatrix Z M a α γ 0 χ hαγ hDataZ hM (fun m => by simpa using hDominates4 m)
  simpa only [pow_zero, one_mul] using this.symm

theorem combination_unit_row_scale (hξ : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) {M M' : Matrix Bool A (ResidueClosureWittVectors p)}
    (hM : IsFrame2 M) (a : Bool × Fin n → ℝ≥0) (u : Bool → ResidueClosureWittVectors p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u hDataZ hM hu

theorem adjacent_true_tail_le_false (j : Fin n) (m : ℕ) :
    level2 (fun i => adjacentLevelWeights j (true, i)) m ≤ level2 (fun i => adjacentLevelWeights j (false, i)) m := by
  have hr : level2 (fun i => adjacentLevelWeights j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold level2 adjacentLevelWeights
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold level2 adjacentLevelWeights
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem adjacent_shear_eq_pair_transform (hξ : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) {w : Matrix Bool A (ResidueClosureWittVectors p)}
    (hw : IsFrame2 w) (j : Fin n) {N N' : ResidueClosureWittVectors p} (h : IsUnit (N' - N)) :
    ξ Z (twoRowShear N w) (adjacentLevelWeights j) = ξ Z (transformRowPair 1 N 1 N' w) (adjacentLevelWeights j) := by
  set χ : ResidueClosureWittVectors p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have hChiUnit : IsUnit χ := h.unit⁻¹.isUnit
  rw [shear_eq_transform_row_pair]
  calc ξ Z (transformRowPair 1 N 0 1 w) (adjacentLevelWeights j) = ξ Z (transformRowPair 1 N χ (χ * N') w) (adjacentLevelWeights j) :=
        combination_eq_shear_of_tail_le (M := transformRowPair 1 N 0 1 w) hξ hDataZ (isFrame_transform_of_isUnit_det hw (by simp)) _ true false χ (by decide)
          (adjacent_true_tail_le_false j) (by
            funext α l
            cases α
            · simp [transformRowPair, Matrix.updateRow_apply]
            · simp [transformRowPair, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (transformRowPair 1 N 1 N' w) (adjacentLevelWeights j) :=
        combination_unit_row_scale (M := transformRowPair 1 N 1 N' w) hξ hDataZ (isFrame_transform_of_isUnit_det hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [hChiUnit])
          (by
            funext α l
            cases α
            · simp [transformRowPair]
            · simp [transformRowPair]
              ring)

theorem pair_transform_swap_weights (hξ : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) {w : Matrix Bool A (ResidueClosureWittVectors p)}
    {N N' : ResidueClosureWittVectors p} (hM : IsFrame2 (transformRowPair 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (transformRowPair 1 N' 1 N w) a = ξ Z (transformRowPair 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (transformRowPair 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩ (fun q => a (!q.1, q.2)) hDataZ hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (transformRowPair 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id = transformRowPair 1 N' 1 N w := by
    funext α l
    cases α <;> simp [transformRowPair]
  rw [hsub]
  congr 1
  funext q
  simp

theorem adjacent_add_swap_eq_prime_power (j : Fin n) :
    (adjacentLevelWeights j + fun q => adjacentLevelWeights j (!q.1, q.2)) = adjacentLevelWeights2 j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [adjacentLevelWeights, adjacentLevelWeights2, add_comm]

theorem prime_power_pair_eq_shear (hξ : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) {w : Matrix Bool A (ResidueClosureWittVectors p)}
    (hw : IsFrame2 w) (j : Fin n) {N N' : ResidueClosureWittVectors p} (h : IsUnit (N' - N)) (s : ResidueClosureWittVectors p) :
    ξ Z (transformRowPair 1 N 1 N' w) (adjacentLevelWeights2 j) = ξ Z (twoRowShear s w) (adjacentLevelWeights2 j) := by
  rw [shear_eq_transform_row_pair]
  calc ξ Z (transformRowPair 1 N 1 N' w) (adjacentLevelWeights2 j) = ξ Z (transformRowPair 1 N 0 (N' - N) w) (adjacentLevelWeights2 j) :=
        combination_eq_shear_of_tail_le (M := transformRowPair 1 N 1 N' w) hξ hDataZ (isFrame_transform_of_isUnit_det hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [transformRowPair, Matrix.updateRow_apply]
            · simp [transformRowPair, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (transformRowPair 1 N 0 1 w) (adjacentLevelWeights2 j) :=
        combination_unit_row_scale (M := transformRowPair 1 N 0 1 w) hξ hDataZ (isFrame_transform_of_isUnit_det hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [transformRowPair]
            · simp [transformRowPair])
    _ = ξ Z (transformRowPair 1 s 0 1 w) (adjacentLevelWeights2 j) :=
        combination_eq_shear_of_tail_le (M := transformRowPair 1 N 0 1 w) hξ hDataZ (isFrame_transform_of_isUnit_det hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [transformRowPair, Matrix.updateRow_apply]
              ring
            · simp [transformRowPair, Matrix.updateRow_apply])

end TwoRowShearBoxIdentity

open TwoRowShearBoxIdentity in
theorem adjacent_shears_box_eq_prime_power : TwoRowShearBoxIdentity := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s hDataZ hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : IsFrame2 (transformRowPair 1 N 1 N' w) := isFrame_transform_of_isUnit_det hw (by convert h' using 1; ring)
  rw [adjacent_shear_eq_pair_transform hξ hDataZ hw j h', adjacent_shear_eq_pair_transform hξ hDataZ hw j h, pair_transform_swap_weights hξ hDataZ hM, ← hξ.add Z _ _ _ hDataZ hM,
    adjacent_add_swap_eq_prime_power, prime_power_pair_eq_shear hξ hDataZ hw j h' s]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
