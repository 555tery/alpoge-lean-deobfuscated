/- Reading edition
Establishes dimension gain inequalities for submodules and applies dual annihilator
identities to obtain normalized bounds for lattice expressions in Witt constraints.
-/

import P.NumberFields.N.NormalizedDimensionAndLocalityAxiomsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

namespace NormalizedGainProperties

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_sup_add_finrank_inf2 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrank_mono_real {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem dimension_gain_nonneg (A B : Submodule K W) : 0 ≤ dimensionGain A B := by
  have := finrank_mono_real (le_sup_right : B ≤ A ⊔ B)
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; linarith

theorem dimension_gain_le_finrank (A B : Submodule K W) : dimensionGain A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; linarith

omit [FiniteDimensional K W] in
theorem dimension_gain_eq_zero_of_le {A B : Submodule K W} (h : A ≤ B) : dimensionGain A B = 0 := by
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; rw [sup_eq_right.2 h, sub_self]

theorem dimension_gain_triangle (A B C : Submodule K W) : dimensionGain A C ≤ dimensionGain A B + dimensionGain B C := by
  have h1 := finrank_sup_add_finrank_inf2 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrank_mono_real (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrank_mono_real (le_inf le_sup_right le_sup_left)
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; linarith

theorem dimension_gain_inf_le_add (A B C : Submodule K W) : dimensionGain A (B ⊓ C) ≤ dimensionGain A B + dimensionGain A C := by
  have h1 := finrank_sup_add_finrank_inf2 (A ⊔ B) (A ⊔ C)
  have h2 := finrank_sup_add_finrank_inf2 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrank_mono_real (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrank_mono_real (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; linarith

theorem dimension_gain_sup_le_add (A A' C : Submodule K W) : dimensionGain (A ⊔ A') C ≤ dimensionGain A C + dimensionGain A' C := by
  have h1 := finrank_sup_add_finrank_inf2 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrank_mono_real (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrank_mono_real (le_inf le_sup_right le_sup_right)
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; linarith

theorem dimension_gain_dualAnnihilator (A A' : Submodule K W) :
    dimensionGain A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have hFinrankInter : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have hFinrankA : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem div_le_div_add_div2 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one_of_le_nonneg {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem eval_annihilator_eq_dualAnnihilator {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ResidueClosureWittVectors p) (x : LatticeExpression (Constraint ι V)) :
    x.eval (constraintAnnihilator p dep N y) = (expressionSubspace p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (constraintAnnihilator p dep N y) ⊔ x'.eval (constraintAnnihilator p dep N y) =
      (expressionSubspace p dep N y x ⊓ expressionSubspace p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (constraintAnnihilator p dep N y) ⊓ x'.eval (constraintAnnihilator p dep N y) =
      (expressionSubspace p dep N y x ⊔ expressionSubspace p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end NormalizedGainProperties

open NormalizedGainProperties in
theorem normalized_gain_properties_hold : NormalizedGainProperties := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N) := Nat.cast_nonneg _
  have he : ∀ w : LatticeExpression (Constraint ι V), w.eval (constraintAnnihilator p dep N y) = (expressionSubspace p dep N y w).dualAnnihilator :=
    eval_annihilator_eq_dualAnnihilator p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold normalizedDimensionGain normalizedDimDrop; rw [he, he, dimension_gain_dualAnnihilator]
  · exact div_nonneg (dimension_gain_nonneg _ _) hd
  · exact div_le_one_of_le_nonneg (dimension_gain_le_finrank _ _) hd
  · intro h
    unfold normalizedDimensionGain
    rw [he, he, dimension_gain_eq_zero_of_le (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold normalizedDimensionGain; exact div_le_div_add_div2 (dimension_gain_triangle _ _ _) hd
  · unfold normalizedDimensionGain
    exact div_le_div_add_div2 (by
      show dimensionGain _ (x'.eval (constraintAnnihilator p dep N y) ⊓ x''.eval (constraintAnnihilator p dep N y)) ≤ _
      exact dimension_gain_inf_le_add _ _ _) hd
  · unfold normalizedDimensionGain
    exact div_le_div_add_div2 (by
      show dimensionGain (x.eval (constraintAnnihilator p dep N y) ⊔ x'.eval (constraintAnnihilator p dep N y)) _ ≤ _
      exact dimension_gain_sup_le_add _ _ _) hd

end ArithmeticCore.NumberFields.PrimeSelectionBound
