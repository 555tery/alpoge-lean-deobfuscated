/- Reading edition
Defines degree, certificate and prime selection budgets and combines a certificate
hypothesis with uniform prime selection to obtain a height-conductor inequality.
-/

import P.PrimeSelection.P.PrimeSelectionGrowthReductionsPart2
import P.Arithmetic.H.HeightEliminationNullMembership
import P.Arithmetic.E.ExplicitHeightEliminationFactorization
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly

namespace ArithmeticCore.PrimeBounds
open HeightElimination AuxiliaryPolynomials

def stageDegree (d t : ℕ) : ℕ := (17 + 3 * exponentR d t ^ 2) * d
def stageImportedSize (d t : ℕ) : ℕ := importedBlockSize (encodedLevelBound 4 certificateDepth certificateDegreeAtLevel d t)
def stageBoundValue (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  B (stageDegree d t) (d + 1) (certificateDepth (certificateScaleIndex 4 d t) + 1) (stageImportedSize d t)
def stageHeightThreshold (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  auxiliaryBound4 F.auxParamThreshold d t (stageBoundValue B d t) ((stageBoundValue B d t + 1) * stageImportedSize d t)

def HeightConductorCoefficientBound : Prop := ∀ d t : ℕ, stageHeightThreshold (enlargeGrowth explicitGrowth) d t ≤ StatementData.expTower 2 (2500 * 2 ^ d * (t + 2))

theorem height_conductor_of_uniform_bound (hc : CertificateFamily 4 certificateDepth certificateDegreeAtLevel) {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : AbcCriteria.IsUniformBound PrimeSelectionBound B)
    (d t : ℕ) : StatementData.FieldInequalityAt d (1 / (t + 1)) (stageHeightThreshold B d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact bound_of_zero _ _
  refine exists_pow_eval_lower_bound F.auxParamThreshold F.factorization_statement2 A.null_membership_statement 4 _ _ d t _ _ hd (hc (certificateScaleIndex 4 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := encode_lower_bounds2 4 (certificateScaleIndex 4 d t) (certificateDepth (certificateScaleIndex 4 d t)) (certificateDegreeAtLevel (certificateScaleIndex 4 d t)) hd (two_le_deg_param d t)
  have hcard : Fintype.card (AuxVar2 (exponentR d t)) = 17 + 3 * exponentR d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ stageDegree d t := fun c hc =>
    Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))
  have one : 1 ≤ stageDegree d t := le_trans (by omega) (hmul 1 (by norm_num))
  unfold stageBoundValue stageImportedSize encodedLevelBound
  generalize requiredDegree d (exponentR d t) 4 (certificateScaleIndex 4 d t) (certificateDepth (certificateScaleIndex 4 d t)) (certificateDegreeAtLevel (certificateScaleIndex 4 d t)) = k at h1 h2 h3 h4 ⊢
  have hs := number_field_vanishing_reduction.1 k
  have hkLeBlockSize : k ≤ importedBlockSize k := le_trans (by nlinarith) hs
  have hle : stageDegree d t ≤ importedBlockSize k := by
    unfold stageDegree
    rw [← hcard]
    calc Fintype.card (AuxVar2 (exponentR d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ importedBlockSize k := hs
  exact number_field_vanishing_reduction.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (stageDegree d t) (importedBlockSize k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact one) one hle (Nat.succ_pos _) (h4.trans hkLeBlockSize) (h3.trans hkLeBlockSize))

end ArithmeticCore.PrimeBounds
