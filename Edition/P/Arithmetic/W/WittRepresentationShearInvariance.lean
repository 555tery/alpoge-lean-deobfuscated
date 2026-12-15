/- Reading edition
Proves that simultaneous shears preserve Witt representations when top rows are separated
and each nonzero coefficient satisfies the required weight comparisons.
-/

import P.Arithmetic.F.FiniteShearInsertionIdentities

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem witt_representation_shear_iff (hRepInput : WittRepresentationTransvection) {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : FrobeniusData d n) {σ : Type} [Fintype σ]
    [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ) (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e p m : ℝ) (hs : SeparatedByPoints top bot)
    (hZeroOrLe : ∀ β, c β = 0 ∨ ∀ l, level2 (fun j => a (top β, j)) l ≤ level2 (fun j => a (bot β, j)) l) :
    IsWittRepresentation S (map_mem2 (coordinateShear2 top bot c) Z) a y e p m ↔ IsWittRepresentation S Z a y e p m := by
  classical
  have key : ∀ s : Finset B,
      IsWittRepresentation S (map_mem2 (coordinateShear2 top bot fun β => if β ∈ s then c β else 0) Z) a y e p m ↔ IsWittRepresentation S Z a y e p m := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [map_shear_eq_self_of_coeff_zero top bot _ Z fun β => by simp]
    · intro b s hb ih
      rw [map_shear_insert_eq_row_comb top bot hs c Z hb, ← ih]
      rcases hZeroOrLe b with h0 | hl
      · rw [h0, transvection_one_zero2]
      · have h := hRepInput S (map_mem2 (coordinateShear2 top bot fun β => if β ∈ s then c β else 0) Z) a y e p m (top b) (bot b) 1 (c b) 0
          (hs.2 b b) one_ne_zero (by simp) hl
        exact ⟨fun h' => by simpa using h.2 h', fun h' => by simpa using h.1 h'⟩
  simpa [coeff_restrict_univ] using key Finset.univ

theorem shear_invariance_of_input : shearInvarianceReduction := by
  intro hHyp A d n K σ _ _ B _ top bot c Z a y e i m hs hZeroOrLe
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRepInput, -⟩ := hHyp.rep
  exact and_congr_right' (witt_representation_shear_iff hRepInput K.S top bot c Z a y e _ _ hs hZeroOrLe)

end ArithmeticCore.E.InfiniteDepthScaling
