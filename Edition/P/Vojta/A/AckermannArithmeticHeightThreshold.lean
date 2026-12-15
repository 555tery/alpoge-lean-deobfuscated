/- Reading edition
Defines a growth threshold using the Ackermann function and combines arithmetic
prerequisites with an explicit growth comparison to establish the corresponding bounds.
-/

import P.Vojta.A.ArithmeticBoundsGrowthAssembly
import P.Vojta.A.AckermannBoundsForEffectiveGrowth

namespace ArithmeticCore.V.Main7
open ArithmeticCore.E ArithmeticCore.V.Vojta

def heightThreshold5 : ℕ → ℕ := jump2^[9] fun b => ack (4 * b + 21) (b + 5)

theorem height_bound_function_computable (h : GrowthAmplificationComputable) : Computable heightThreshold5 := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (jump2^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact all 9

theorem imported_variation_le_ack (b : ℕ) : diagonalIteratedJump (jump2^[4] (jump2^[4] (importedBaseBound importedConstantZero importedBlockSize))) b ≤ ack (4 * b + 21) (b + 5) := by
  rw [diagonalIteratedJump, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  refine ((iterate_amplify_le_ack_iterate imported_base_le_ack_four_iterate _ b).trans (iterate_ack_le_ack_succ _ 5 b)).trans (ack_le_ack ?_ ?_) <;> omega

theorem combined_bounds_at_height_threshold2 (k : CountingPrerequisites) (s : LocalEstimatePrerequisites) (t : GlobalReductionPrerequisites) (base : PrimeSelectionGrowthOfVanishing) (height_bounds_of_growth_lift : InputsOfFourfoldLift)
    (hBase47 : uniformIntegerVanishing importedConstantZero) (pass : numberFieldVanishingReduction importedBlockSize) : CombinedArithmeticBounds heightThreshold5 := by
  obtain ⟨h₀, hc⟩ := base importedConstantZero importedBlockSize hBase47 pass
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  have hA := imported_variation_le_ack
  have mono : Monotone fun b => ack (4 * b + 21) (b + 5) := fun _ _ h => ack_le_ack (by omega) (by omega)
  rw [heightThreshold5, nine]
  generalize importedBaseBound importedConstantZero importedBlockSize = G at h₀ hc hA
  have polynomial_input : HoldsAbove (jump2^[4] G) Inputs := fun _ h => height_bounds_of_growth_lift _ _ ⟨h₀, h⟩ hc
  have loc := local_of_inputs_four_jumps k s (h₀.jump_iterate_step_bounded 4) (holds_above_iterate_one polynomial_input)
  have h₈ := (h₀.jump_iterate_step_bounded 4).jump_iterate_step_bounded 4
  obtain ⟨hC, hle, -⟩ := t.diagonalIteratedJump s.mono _ h₈
  have good : Good fun b => ack (4 * b + 21) (b + 5) := ⟨mono, fun b => (hC.2 b).trans (hA b)⟩
  have free := row_transform_of_local k s t h₈ loc _ hA
  replace loc : HoldsAbove (fun b => ack (4 * b + 21) (b + 5)) Local2 :=
    fun _ h => loc _ fun b => ((hle b).trans (hA b)).trans (h b)
  exact cases_of_input_bound k t ((good.jump_iterate_step_bounded _).jump_iterate_step_bounded _) (holds_above_iterated_jump (good.jump_iterate_step_bounded _) (holds_above_iterated_jump good loc _) _)
    (exceptional_of_local_and_cutoff k s t (good.jump_iterate_step_bounded _) (holds_above_iterated_jump good loc _) (cutoff_of_local_and_row_transform k s t good loc free))

end ArithmeticCore.V.Main7
