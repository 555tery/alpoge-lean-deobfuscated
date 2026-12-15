/- Reading edition
Defines a one step lift relation between growth functions with a distance estimate, proves
each growth function admits such a lift, and assembles these into an infinite sequence of
lifts.
-/

module

public import P.PrimeCoordinates.G.GrowthLiftFromThreePointInterpolation
public import P.PrimeCoordinates.G.GrowthCompatibleWindowLifts

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l : ℝ}

def IsLiftStep (D : WeightedSupportSystem W) (η l : ℝ) {j : ℕ} (G : LevelFunction W j) (G' q : LevelFunction W (j + 1)) : Prop :=
  ∃ O : GrowthActionCompatibility D η l G, O.Lift 1 (windowIndicator η l) G' ∧ O.Lift (upperThreshold η l)
      (energy η l) q ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, Uniform2 L →
    dist (meet2 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem exists_liftStep (h : Orthogonal2 p η l) {j : ℕ} {G : LevelFunction W j} (hG : Good D η l j G) :
    ∃ G' q, Good D η l (j + 1) G' ∧ IsLiftStep D η l G G' q := by
  obtain ⟨O⟩ := nonempty_growth_action_compatibility h hG
  have hf : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • prependDigit G E := by
    have := (O.lift_successor_one h hG).smul h hG l.toNNReal
    convert this using 1
    · simp
    · funext μ; simp
  obtain ⟨q, hq, -⟩ := O.exists_energy_lift_of_indicator_lift h hG MeasurableSet.univ (Set.subset_univ _) hf
  obtain ⟨G', hG', hρ⟩ := O.exists_window_lift_approx h hG hq
  exact ⟨G', q, hG'.curve_point_gives_solution h hG, O, hG', hq, hρ⟩

structure OrderedLevels (D : WeightedSupportSystem W) (η l : ℝ) where
  G : ∀ j, LevelFunction W j
  q : ∀ j, LevelFunction W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, Good D η l j (G j)
  step : ∀ j, IsLiftStep D η l (G j) (G (j + 1)) (q j)

theorem exists_lp_isometry_of_opposite_pairs (h : Orthogonal2 p η l) : Nonempty (OrderedLevels D η l) := by
  choose hxPolar q hg hs using fun (j : ℕ) (G : {G : LevelFunction W j // Good D η l j G}) => exists_liftStep h G.2
  let S : ∀ j, {G : LevelFunction W j // Good D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, zero_is_growth_function h⟩ (fun j G => ⟨hxPolar j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩

end AuxiliaryTheory.PrimeCoordinates
