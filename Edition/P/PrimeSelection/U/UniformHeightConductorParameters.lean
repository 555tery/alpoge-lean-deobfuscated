/- Reading edition
Defines degree, coding and growth parameters and combines certificate and prime selection
bounds to obtain a height–conductor bound at tolerance 1/(t+1).
-/

import P.PrimeSelection.T.TowerBoundAssembly
import P.ExplicitBounds.N.NullChainInduction
import P.ExplicitBounds.T.TorusConjugateNormBounds
import P.ExplicitBounds.E.ExplicitTowerParameterBounds
import P.ExplicitBounds.A.ArithmeticCodingReduction

namespace ArithmeticCore.PrimeBounds
open AuxiliaryPolynomials

def fieldIndexBudget (d t : ℕ) : ℕ := (17 + 3 * HeightElimination.exponentR d t ^ 2) * d
def certificateCodeSize (d t : ℕ) : ℕ := ArithBounds.IntegralCoordinateTransfer.transferBound
    (encodedLevelBound 4 certificateDepth certificateDegreeAtLevel d t)
def primeSelectionBudget (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  B (fieldIndexBudget d t) (d + 1) (certificateDepth (HeightElimination.certificateScaleIndex 4 d t) + 1) (certificateCodeSize d t)
def heightConductorParameter (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  HeightElimination.heightThreshold2 ArithBounds.NumberFieldReduction2.heightThreshold3 d t (primeSelectionBudget B d t)
      ((primeSelectionBudget B d t + 1) * certificateCodeSize d t)

def HeightConductorCoefficientBound : Prop := ∀ d t : ℕ, heightConductorParameter (enlargeGrowth explicitGrowth) d t ≤
    StatementData.expTower 2 (2500 * 2 ^ d * (t + 2))

theorem height_conductor_of_uniform_bound (hc : CertificateFamily 4 certificateDepth certificateDegreeAtLevel) {B : ℕ →
    ℕ → ℕ → ℕ → ℕ} (hB : AbcCriteria.UniformBound PrimeSelectionBound B)
    (d t : ℕ) : StatementData.FieldInequalityAt d (1 / (t + 1)) (heightConductorParameter B d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact bound_of_zero _ _
  refine HeightElimination.exists_pow_eval_lower_bound ArithBounds.NumberFieldReduction2.heightThreshold3
      ArithBounds.NumberFieldReduction2.tower_param_bounds ArithBounds.AlgebraicStep.algebraic_step_of_aux_and_split
      4 _ _ d t _ _ hd (hc (HeightElimination.certificateScaleIndex 4 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := encode_lower_bounds2 4 (HeightElimination.certificateScaleIndex 4 d t)
      (certificateDepth (HeightElimination.certificateScaleIndex 4 d t)) (certificateDegreeAtLevel
      (HeightElimination.certificateScaleIndex 4 d t)) hd (two_le_deg_param d t)
  have hcard : Fintype.card (HeightElimination.AuxVar2 (HeightElimination.exponentR d t)) =
      17 + 3 * HeightElimination.exponentR d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ fieldIndexBudget d t := fun c hc =>
    Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))
  have one : 1 ≤ fieldIndexBudget d t := le_trans (by omega) (hmul 1 (by norm_num))
  unfold primeSelectionBudget certificateCodeSize encodedLevelBound
  generalize HeightElimination.requiredDegree d (HeightElimination.exponentR d t) 4
      (HeightElimination.certificateScaleIndex 4 d t) (certificateDepth (HeightElimination.certificateScaleIndex 4 d t))
      (certificateDegreeAtLevel (HeightElimination.certificateScaleIndex 4 d t)) = k at h1 h2 h3 h4 ⊢
  have hs := ArithBounds.IntegralCoordinateTransfer.code_size_satisfies_reduction.1 k
  have hkLeBound : k ≤ ArithBounds.IntegralCoordinateTransfer.transferBound k := le_trans (by nlinarith) hs
  have hle : fieldIndexBudget d t ≤ ArithBounds.IntegralCoordinateTransfer.transferBound k := by
    unfold fieldIndexBudget
    rw [← hcard]
    calc Fintype.card (HeightElimination.AuxVar2 (HeightElimination.exponentR d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ ArithBounds.IntegralCoordinateTransfer.transferBound k := hs
  exact ArithBounds.IntegralCoordinateTransfer.code_size_satisfies_reduction.2 d _ _ _ _ k _ _ h1
      (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (fieldIndexBudget d t) (ArithBounds.IntegralCoordinateTransfer.transferBound k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact one) one hle (Nat.succ_pos _) (h4.trans hkLeBound) (h3.trans hkLeBound))

end ArithmeticCore.PrimeBounds
