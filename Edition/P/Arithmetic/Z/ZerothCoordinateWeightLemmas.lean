/- Reading edition
Identifies the zeroth Witt coordinate variable, computes exact weights of its powers, and
shows products with high powers of a translated element lie in translated weight-above
submodules.
-/

import P.Arithmetic.W.WeightFiltrationProductBounds
import P.Arithmetic.W.WittCoordinateCopyAndFrobeniusWeights

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open CoverStage

namespace IndexSet
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def zeroCoordIndex10 (l : L) (h : 0 < dep l) : CoordIndex dep := ⟨(l, 0), h⟩

theorem witt_variables_coeff_zero12 (l : L) (h : 0 < dep l) : (wittVariables p dep K l).coeff 0 = X (zeroCoordIndex10 l h) := by
  simp only [wittVariables, WittVector.coeff_mk]
  exact dif_pos h

theorem zero_coord_pow_pow_mem_exact_weight {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (zeroCoordIndex10 l h) ^ p ^ m) ^ j : CoordPolynomial K dep) ∈ exactWeight p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := K) (ω := ω) (zeroCoordIndex10 l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * coordWeight p (zeroCoordIndex10 l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact weightedHomog_pow_mem (e ▸ h1) j

theorem mul_pow_mem_translatedWeightAbove [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : CoordinateFamily p L K}
    {Q : CoordPolynomial K dep}
    (h : translateWitt dep K y Q ∈ weightAtLeast p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : CoordPolynomial K dep) : R * Q ^ a * R' ∈ translatedWeightAbove dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine mul_mem_vanishing_space hω ?_ _
  rw [translatedWeightAbove, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SevenSlotEmbedding.mem_weightAbove_of_atLeast (pow_mem_weight_ge h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

end IndexSet
open IndexSet

end ArithmeticCore.ConstantTuple2
