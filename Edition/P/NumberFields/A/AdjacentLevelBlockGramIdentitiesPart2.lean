/- Reading edition
Expands adjacent level and prime power weights into coordinate vectors to compute their
Gram pairings and the quadratic expression equal to 2κ.
-/

import P.NumberFields.T.TwoRowInterpolationBoundAssemblyPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace AdjacentLevelGramIdentities

variable {n : ℕ}

def blockMinGramPairing (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * blockMinGram Bool n κ x y * b y

def coordinateWeight7 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem blockGramForm_add_left (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    blockMinGramPairing κ (a + a') b = blockMinGramPairing κ a b + blockMinGramPairing κ a' b := by
  simp only [blockMinGramPairing, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem blockGramForm_add_right (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    blockMinGramPairing κ a (b + b') = blockMinGramPairing κ a b + blockMinGramPairing κ a b' := by
  simp only [blockMinGramPairing, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem blockGramForm_coordinate_weights (κ : ℝ) (q r : Bool × Fin n) :
    blockMinGramPairing κ (coordinateWeight7 q) (coordinateWeight7 r) = blockMinGram Bool n κ q r := by
  simp only [blockMinGramPairing, coordinateWeight7, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem adjacentLevelWeights_zero (h : 0 < n) : adjacentLevelWeights (⟨0, h⟩ : Fin n) = coordinateWeight7 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [adjacentLevelWeights, coordinateWeight7, Fin.ext_iff]

theorem adjacentLevelWeights_succ {k : ℕ} (h : k + 1 < n) :
    adjacentLevelWeights (⟨k + 1, h⟩ : Fin n) = coordinateWeight7 (false, ⟨k + 1, h⟩) + coordinateWeight7 (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [adjacentLevelWeights, coordinateWeight7, Fin.ext_iff]

theorem primePowerWeight_zero (h : 0 < n) :
    adjacentLevelWeights2 (⟨0, h⟩ : Fin n) = coordinateWeight7 (false, ⟨0, h⟩) + coordinateWeight7 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [adjacentLevelWeights2, coordinateWeight7, Fin.ext_iff]

theorem primePowerWeight_succ {k : ℕ} (h : k + 1 < n) :
    adjacentLevelWeights2 (⟨k + 1, h⟩ : Fin n) = (coordinateWeight7 (false, ⟨k + 1, h⟩) + coordinateWeight7 (true, ⟨k + 1, h⟩)) +
      (coordinateWeight7 (false, ⟨k, by omega⟩) + coordinateWeight7 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [adjacentLevelWeights2, coordinateWeight7, Fin.ext_iff]

end AdjacentLevelGramIdentities

open AdjacentLevelGramIdentities in
theorem adjacent_level_gram_identities : AdjacentLevelGramIdentities := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j hZ hw
  have key : ∀ a b, pairing2 (ξ Z w a) (ξ Z w b) = blockMinGramPairing κ a b := fun a b => hξ.gram Z w a b hZ hw
  rw [← inner_self, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [adjacentLevelWeights_zero hj, primePowerWeight_zero hj]
    simp only [blockGramForm_add_left, blockGramForm_add_right, blockGramForm_coordinate_weights]
    simp [blockMinGram]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [adjacentLevelWeights_succ hj, primePowerWeight_succ hj]
    simp only [blockGramForm_add_left, blockGramForm_add_right, blockGramForm_coordinate_weights]
    simp [blockMinGram]
    exact ⟨by ring, by ring, by ring⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
