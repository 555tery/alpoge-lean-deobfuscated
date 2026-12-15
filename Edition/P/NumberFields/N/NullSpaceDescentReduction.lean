/- Reading edition
Proves monotonicity of null space levels in the index and reduces Witt null space descent
to transfer reduction and homogenized vanishing descent by induction on levels.
-/

import P.NumberFields.W.WittHomogenizationTransferStatements

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist ackermannBound2 hSecondCoord levelWeight3 extendedWeight HeightNormalization scaledSubstitution levelExponent)

namespace WittNullSpaceDescentReduction

theorem null_mono_stage {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end WittNullSpaceDescentReduction

theorem lifted_estimate_of_local_global : WittNullSpaceDescentReduction := by
  intro localBounds hGlobal ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' hZBound hVanish
  have key : ∀ j ≤ s, ∀ F ∈ wittNullSpace p n k ρ u g τ γ j,
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (fun l => m ^ ackermannBound2 n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, hBoundJ⟩ := localBounds ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact hGlobal ι s n k hn τ p (levelExponent n k γ j) b hle m z' hZBound
        (hVanish _ (WittNullSpaceDescentReduction.null_mono_stage p _ n (hSecondCoord k) _ _ _ _ (by omega : j + 1 ≤ s) hBoundJ))
  exact key s le_rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous
