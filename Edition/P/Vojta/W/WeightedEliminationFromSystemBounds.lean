/- Reading edition
Combines uniform coordinate bounds obtained from compatible lead choices with normalized
system height estimates to establish the weighted elimination bound.
-/

module

public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.U.UniformBoundsByFiniteSystemReindexing

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open HeightFunctions ArithmeticCore.V.CenteredGaussianCombinations

private theorem growth_le_lift4 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have auxiliaryBlockCompatibility : id ≤ G := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2)).le.trans (hG.1.2 c) |>.trans' (by simp)
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hG.2 b

theorem elimination_of_system_height : EliminationOfSystemHeight := by
  intro eval_pairing_cancels G G' hG hN n σ ν B _ _ _ _ _ _ β ρ hcard hUpper F _ _ x v h0 hDetAux4 hDual htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hUpper i).1 }
  have hS : S.UniformCoordinateBounds (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    eval_pairing_cancels S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hG.1.2 n))
      (fun _ => by positivity) fun lead hlead => hN S lead n hlead hcard hUpper
  exact hS.mono (C' := fun d => (G' (n + d) : ℝ)) (growth_le_lift4 hG n)
    (fun d => by exact_mod_cast growth_le_lift4 hG (n + d)) F x v ⟨h0, hDetAux4, hDual, htan⟩

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
