/- Reading edition
Bounds the radius and valuation of an insertion construction and compares its pairings
with stacked and scaled compatibility data.
-/

module

public import P.Auxiliary.U.UltrafilterBreakpointConfigurations
public import P.Auxiliary.P.PairingProductsAndRowComparison
import P.Auxiliary.R.RowToSymmetricTensorComparison

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open CoordinateSplitting2
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : Compatibility A) (n : ℕ) {δ h R : ℝ}

theorem insertion_radius_le (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (selectionConfig c n δ h).radius2 ≤ δ + h + c.radius2 := by
  have h0 := c.radius_nonneg
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (norm_vertical_of_nonneg hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.norm_le_radius p.2, norm_vertical_of_nonneg hδ]

theorem insertion_pair_tensor_ne_zero (hc : ∃ ω, c.T ω ≠ 0) {u : Compatibility A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (pair2 s (selectionConfig c n δ h) u).T ≠ 0 := sym_tensor_ne_zero n 0 0 hc hu

private theorem pi_mul_radius_log_le_seven (hR : c.radius2 ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.radius_nonneg.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem insertion_value_le (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (selectionConfig c n δ h).auxiliary_structure_of_components F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((pair2 (δ + h) (Compatibility.basis2 A) c).eval3 F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((Compatibility.basis2 A).shift !₂[0, δ]).T ω ≠ 0 := exists_identity_tensor_ne_zero
  have hd : dist (!₂[0, δ + h] : EuclideanPlane) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← vertical_add, add_sub_cancel_left, norm_vertical_of_nonneg hh]
  have hShiftedDiagonalEq : diagonalPair (δ + h) (Compatibility.basis2 A) ((Compatibility.basis2 A).shift !₂[0, δ]) =
      (diagonalPair h (Compatibility.basis2 A) (Compatibility.basis2 A)).shift !₂[0, δ] := by
    refine relabel_congr (diagonalPair h (Compatibility.basis2 A) (Compatibility.basis2 A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : EuclideanPlane) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, vertical_add, add_comm h]
    · rfl
  have h₀ := pair_value_add_log_card F 0 (selectionConfig c n δ h) (Compatibility.basis2 A)
  have h₁ := sym_value_le_of_move_index F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := sym_top_value_le F n (δ + h) hc hu
  have hDiagonalTNeZero : (diagonalPair 0 (selectionConfig c n δ h) (Compatibility.basis2 A)).T ≠ 0 :=
      sym_tensor_ne_zero n 0 0 hc exists_identity_tensor_ne_zero
  rw [← shift_diagonal_pair_eq_sym, WeightedTensor.value_shift F _ hDiagonalTNeZero, hd] at h₁
  rw [hShiftedDiagonalEq, WeightedTensor.value_shift F _ (identity_diagonal_tensor_ne_zero h exists_identity_tensor_ne_zero),
      identity_diagonal_value F hh] at h₂
  rw [pair_value_add_log_card, Compatibility.auxiliary_structure_of_components]
  linarith

open Classical in
theorem stacked_pair_le_insertion_pair (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.radius2 ≤ R) :
    (matrixPair (δ + h) (fun _ : Unit => Compatibility.stack fun _ : Fin (n + 1) => Compatibility.basis2 A)
        (fun i : Fin (n + 1) => Compatibility.stack fun p => if p = i then Compatibility.basis2 A else c) fun _ _ => 1).eval3 F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (pair2 δ (selectionConfig c n δ h) (Compatibility.basis2 A)).eval3 F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := row_value_le_sym_value F n (δ + h) hc hR
  have h₂ := sym_value_le_of_move_index F n (δ + h) !₂[0, δ] hc exists_identity_tensor_ne_zero 0
  rw [dist_zero_right, norm_vertical_of_nonneg hδ] at h₂
  rw [pair_value_add_log_card, diagonal_pair_eq_sym]
  refine h₁.trans ?_
  linarith [pi_mul_radius_log_le_seven c n hR]

theorem insertion_scaled_pair_le (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.radius2 ≤ R) :
    (pair2 δ (selectionConfig c n δ h) (c.scale_transfer_props (h / (δ + h)))).eval3 F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((pair2 (δ + h) (Compatibility.basis2 A) c).eval3 F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((pair2 (δ + h) (Compatibility.basis2 A) c).eval3 F + (δ + h) * Real.log (Fintype.card A)) +
        ((pair2 (δ + h) (Compatibility.basis2 A) (c.scale_transfer_props 0)).eval3 F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := sym_value_le_interpolation F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (sym_origin_value_le F n (δ + h) hc hR).trans (add_le_add_right (pi_mul_radius_log_le_seven c n hR) _)
  have hB := (sym_top_value_le F n (δ + h) (u := c.scale_transfer_props 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [pair_value_add_log_card, pair_value_add_log_card, pair_value_add_log_card, diagonal_pair_eq_sym]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end AuxiliaryTheory.PlanarValuation
