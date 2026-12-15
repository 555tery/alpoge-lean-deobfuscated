/- Reading edition
Proves product, degeneration, tagging and pushforward bounds for weighted tensor
valuations, together with joint convexity, translation invariance and conditional positive
homogeneity.
-/

module

public import P.Auxiliary.S.SubsetTaggedTensorConstructions
import P.Auxiliary.W.WeightedTensorValueInequalities
import P.Auxiliary.C.CopyingCommonTensorLabels
import P.Auxiliary.W.WeightedValueOfIndexedTensorSums

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open MultiplicitySlices
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section TensorValuation3
variable (F : TensorValuation P)

theorem weighted_val_tensor {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (ofFlat F y).weightedValue (tensor2 S T) (fun v a => ws v a.1 + wt v a.2) =
      (ofFlat F y).weightedValue S ws + (ofFlat F y).weightedValue T wt :=
  le_antisymm ((ofFlat F y).weighted_tensor_le hS hT ws wt) (add_weighted_value_le_tensor F y hS hT ws wt)

theorem weighted_val_le_of_degeneration {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : DegeneratesWith A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (ofFlat F y).weightedValue S ws ≤ (ofFlat F y).weightedValue T wt :=
        MultiplicitySlices.weighted_val_le_of_degeneration F y A e h h0 hw

theorem log_sum_exp_le_weighted_val_tagged {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (m₀ : M) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((ofFlat F y).weightedValue (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (ofFlat F y).weightedValue (subsetTaggedSum S m₀ T) wt := MultiplicitySlices.log_sum_exp_le_weighted_val_tagged F y hT hg wt

theorem weighted_val_push {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (ofFlat F y).weightedValue (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (ofFlat F (y ∘ h)).weightedValue T wt :=
  le_antisymm (weighted_value_push_le F h h0 y wt) (weighted_value_le_push F h h0 y wt)

theorem weighted_val_update_le {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (ofFlat F (Function.update y v q)).weightedValue T wt ≤
      (ofFlat F y).weightedValue T wt + Real.log A.card * F.d (y v) q := by
  refine WeightedValuationBounds.weighted_val_le_of_slice_bounds _ h0 wt fun n τ hτ => ?_
  have h1 := (ofFlat F y).val_typeClass_add_le (fun _ a => a) wt T n τ hτ
  have h2 := F.move (coordinateSubmodule (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((of_multiplicity_slice_ne_zero hx).2 i)
  rw [Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h2
  simp only [ofFlat_val] at h1 ⊢
  linarith

theorem weighted_val_copy_color_le {M : Type} [Fintype M] [DecidableEq M] {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (ofFlat F y).weightedValue (copyColorToTag S q c T) (fun v a => wt v a.1) ≤ (ofFlat F y).weightedValue T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) :=
  MultiplicitySlices.weighted_val_copy_color_le F h0 y wt hS hc q

end TensorValuation3

section flat
variable (F : Flat)

theorem weighted_val_joint_convex {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → EuclideanPlane) × (∀ v, X v → ℝ) => (ofFlat F.toTensorValuation p.1).weightedValue T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => WeightedValuationBounds.weighted_val_le_of_slice_bounds _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((ofFlat F.toTensorValuation p.1).val_typeClass_add_le (fun _ a => a) p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((ofFlat F.toTensorValuation q.1).val_typeClass_add_le (fun _ a => a) q.2 T n τ hτ) hb
  have h1 := (F.convexOn_val (coordinateSubmodule (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : frequencyWeight (a • p + b • q).2 τ = a * frequencyWeight p.2 τ + b * frequencyWeight q.2 τ := by
    simp [frequencyWeight, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [ofFlat_val, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem weighted_val_translate {T : (∀ v, X v) → ℚ} (y : V → EuclideanPlane) (wt : ∀ v, X v → ℝ) (c : EuclideanPlane) :
    (ofFlat F.toTensorValuation fun v => y v + c).weightedValue T wt = (ofFlat F.toTensorValuation y).weightedValue T wt := by
  have h (n : ℕ) (R : (∀ v, Fin n → X v) → ℚ) : F.val (mkLabeled R fun v => y v + c) = F.val (mkLabeled R y) :=
    F.val_translate (mkLabeled R y) c
  simp only [WeightedValuationBounds.weightedValue, ofFlat_val, h]

theorem weighted_val_nonneg_smul (hF : F.PositivelyHomogeneous) {T : (∀ v, X v) → ℚ} (y : V →
    EuclideanPlane) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (ofFlat F.toTensorValuation fun v => t • y v).weightedValue T (fun v a => t * wt v a) =
        t * (ofFlat F.toTensorValuation y).weightedValue T wt := by
  have h (n : ℕ) (τ : ∀ v, X v → ℕ) (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (mkLabeled R fun v => t • y v) + frequencyWeight (fun v a => t * wt v a) τ) / n =
        t * ((F.val (mkLabeled R y) + frequencyWeight wt τ) / n) := by
    have h1 : F.val (mkLabeled R fun v => t • y v) = t * F.val (mkLabeled R y) := hF (mkLabeled R y) t ht
    have h2 : frequencyWeight (fun v a => t * wt v a) τ = t * frequencyWeight wt τ := by simp only [frequencyWeight, mul_sum, mul_assoc]
    rw [h1, h2, ← mul_add, mul_div_assoc]
  simp only [WeightedValuationBounds.weightedValue, ofFlat_val, h]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext r
  constructor
  · rintro ⟨n, τ, hn, hτ, rfl⟩
    exact ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
    exact ⟨n, τ, hn, hτ, rfl⟩
end flat

end AuxiliaryTheory.PlanarValuation
