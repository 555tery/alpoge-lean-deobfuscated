/- Reading edition
Removes the logarithmic error from a midpoint bound for copied labels by passing to tensor
powers and using transitivity of the coordinatewise group action.
-/

module

public import P.Auxiliary.T.TensorLabelExtensionDefinitions
import P.Auxiliary.T.TransitiveActionCoveringBounds
import P.Auxiliary.L.LogarithmicErrorsAndTelescoping
import P.Auxiliary.T.TwistedDoubleCopyUpperBounds
import P.Auxiliary.R.RestrictedLabelCopyLowerBounds
import P.Auxiliary.C.ConvexityOfCopiedLabelValues

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorLabelExtension
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → EuclideanPlane} {a p b : EuclideanPlane}

theorem midpoint_val_bound_with_error (hG : HasLabelSymmetry G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ} (hR : Fintype.card I < 2 ^ R) :
    (F.g (extendLabels p y) - F.g (extendLabels a y)) * Real.log (Fintype.card I) -
        (F.g (extendLabels p y) * Real.log 2 + 2 * F.g (extendLabels p y) * Real.log R) ≤
      F.val (mkLabeled (copyLabel T u c) (extendLabels b y)) - F.val (mkLabeled (copyLabel T u c) (extendLabels p y)) := by
  obtain ⟨m, w, A, hm, hm', hA, hinj⟩ := exists_large_sets_injective_smul G I
  have hN : 0 < Fintype.card I := Fintype.card_pos
  have m0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have start := (val_twisted_copy_le_of_outer_label F.toTensorValuation w T u c y a p).trans (add_le_add_left
      (val_extend_twice_le_of_mem_segment T u c F ha) _)
  have stop := (val_twisted_copy_le_of_symmetry F.toTensorValuation w T u c y b p hG).trans
    (add_le_add_left ((val_extend_twice_swap_le T u c F.toTensorValuation y b p).trans (val_extend_twice_le_of_mem_segment T u c F hp)) _)
  have middle := le_val_twisted_copy_of_injective F.toTensorValuation w u c y p A hinj fun j =>
      copy_label_large_subset_bound F.toTensorValuation u c hG h0 (hA j) hR (extendLabels p y)
  have conv := (convexOn_val_extend_labels F (frobeniusRootMatrix w T u c) (extendLabels p y)).2 (Set.mem_univ a) (Set.mem_univ b)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at conv
  rw [Fintype.card_fin] at start stop middle
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have up : Real.log m ≤ Real.log (Fintype.card I) := Real.log_le_log m0' (by exact_mod_cast hm')
  have down : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul two_ne_zero m0'.ne']
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left up (F.g_nonneg2 (extendLabels a y))
  have h₂ := mul_le_mul_of_nonneg_left down (F.g_nonneg2 (extendLabels p y))
  simp only [extendLabelsTwice] at start stop middle
  linarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem isPretransitive_pi_action (k : ℕ) : MulAction.IsPretransitive (Fin k → G) (Fin k → I) := ⟨fun i z => by
  choose g hg using fun n => MulAction.exists_smul_eq G (i n) (z n)
  exact ⟨g, funext hg⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem HasLabelSymmetry.scale2 (hG : HasLabelSymmetry G T u c) (k : ℕ) : HasLabelSymmetry (Fin k →
    G) (scale2 k T) u fun (x : Fin k → X) n => c (x n) := by
  choose r hT hc using hG
  refine fun g => ⟨fun v x n => r (g n) v (x n), fun x => ?_, fun x => funext fun n => hc ..⟩
  exact prod_congr rfl fun n _ => hT (g n) fun v => x v n

omit [Nonempty I] in
theorem val_copy_label_tensor_pow (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → EuclideanPlane) (k : ℕ) :
    F.val (mkLabeled (copyLabel (scale2 k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (mkLabeled (copyLabel T u c) y') := by
  rw [← F.pow]
  refine F.congr (Equivalent.of_equiv3 (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) fun z => ?_) y'
  simp [copyLabel, AuxiliaryTheory.scale2, prod_ite_zero, funext_iff]

theorem exists_power_series_correction (hG : HasLabelSymmetry G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (extendLabels p y) - F.g (extendLabels a y)) * Real.log (Fintype.card I) ≤
      F.val (mkLabeled (copyLabel T u c) (extendLabels b y)) - F.val (mkLabeled (copyLabel T u c) (extendLabels p y)) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonpos]
  refine nonpos_of_mul_le_add_log (C := F.g (extendLabels p y) * Real.log 2 + 2 * F.g (extendLabels p y) * Real.log (Fintype.card I))
    (D := 2 * F.g (extendLabels p y)) fun k hk => ?_
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := isPretransitive_pi_action (G := G) (I := I) k
  have h := midpoint_val_bound_with_error F (hG.scale2 k) (tensorPow_ne_zero h0 k) ha hp mid hR
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [val_copy_label_tensor_pow, val_copy_label_tensor_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Real.log_mul hN.ne' hk'] at h
  linarith

end AuxiliaryTheory.PlanarValuation.TensorLabelExtension
