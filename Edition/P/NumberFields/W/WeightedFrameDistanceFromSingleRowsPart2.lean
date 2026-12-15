/- Reading edition
Extends a single-row distance estimate to arbitrary frame weights by restricting to
individual rows and summing the resulting bounds with their weights.
-/

import P.NumberFields.W.WittRowDistanceAndFrameContinuityPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace FrameDistanceOfSingleRow

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ}

theorem dist_single_weight_le (rule : WittFrameCombinationLaws ζ ξ κ) {l : ℝ≥0} (one : SingleRowDistanceBound ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p))
    (hDataZ : Uniform2 fun ω α => Z α ω) (hZ' : Uniform2 fun ω α => Z' α ω) (hw : IsFrame2 w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have hSingleOff : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have hqNeX : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne hqNeX 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) = (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : IsFrame2 (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ hDataZ hw hSingleOff, rule.sub Z' w i _ hZ' hw hSingleOff, restrict]
  exact one Z Z' _ x.2 hDataZ hZ' frame

theorem combination_zero_eq_zero_smul (rule : WittFrameCombinationLaws ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (hY : Uniform2 fun ω α => Y α ω) (hw : IsFrame2 w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem dist_le2 (rule : WittFrameCombinationLaws ζ ξ κ) {l : ℝ≥0} (one : SingleRowDistanceBound ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (a : σ × Fin n → ℝ≥0)
    (hDataZ : Uniform2 fun ω α => Z α ω) (hZ' : Uniform2 fun ω α => Z' α ω) (hw : IsFrame2 w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, combination_zero_eq_zero_smul rule Z w hDataZ hw, combination_zero_eq_zero_smul rule Z' w hZ' hw, MetricCone.dist_smul_smul]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ hDataZ hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ hDataZ hw, rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [MetricCone.dist_smul_smul]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤ a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (dist_single_weight_le rule one Z Z' w hDataZ hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end FrameDistanceOfSingleRow

theorem frame_distance_of_single_row : FrameDistanceOfSingleRow := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a hDataZ hZ' hw
  exact FrameDistanceOfSingleRow.dist_le2 rule one Z Z' w a hDataZ hZ' hw

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
