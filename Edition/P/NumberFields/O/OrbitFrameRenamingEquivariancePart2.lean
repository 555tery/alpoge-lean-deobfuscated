/- Reading edition
Shows that tagged frame rows are primitive and uses orbit line compatibility to prove
equivariance of Witt frame combinations under finite renamings.
-/

import P.NumberFields.O.OrbitFrameTransformationLawsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
    AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

namespace FrameCombinationRenaming

variable {p : ℕ} [Fact p.Prime]

theorem rename_mul {Γ : Type} (a b : finiteRenamingGroup) (Z : SampleDomain → Γ) : rename2 (a * b) Z = rename2 a (rename2 b Z) :=
  rfl

theorem liftedGeneratorAction_one {m : ℕ} (v : WittCoordinates3 p) : liftedGeneratorAction (1 : LinearGroup p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : ResidueClosureWittVectors p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold liftedGeneratorAction
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [liftLevelVector, basisVector, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem taggedRow_zero {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) : taggedWittRow r 0 = 0 := by
  simp [taggedWittRow, Finsupp.finsetSum_apply, positiveIndex]

theorem taggedRow_tagNode {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) (k : A) :
    taggedWittRow r (positiveIndex A k) = r k := by
  simp only [taggedWittRow, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((positiveIndex A).injective.ne hb)) (by simp), ite_eq_left rfl]

theorem exists_tagNode_of_taggedRow_ne_zero {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) (l :
    ℕ) (h : taggedWittRow r l ≠ 0) :
    ∃ k, positiveIndex A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [taggedWittRow, Finsupp.finsetSum_apply, hl]

theorem taggedRow_primitive_of_isFrame {A σ : Type} [Fintype A] {w : Matrix σ A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) (α : σ) :
    (taggedWittRow (w α)).IsPrimitive3 := by
  have hConstCoeffNeZero : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hConstCoeffNeZero (funext h)
  exact ⟨positiveIndex A l, by rw [taggedRow_tagNode]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end FrameCombinationRenaming

open FrameCombinationRenaming in
theorem frame_combination_rename : FrameCombinationRenaming := by
  intro hC hM p _ _ W _ D S U lam m hU hUI hUAux R A σ _ _ _ Z w a g hGAux hw
  have hZ' : Uniform2 (fun ω α => rename2 g (fun ω α => Z α ω) ω α) := hGAux.rename2 g
  have line : ∀ α (j : Fin (m + 1)), (g * chooseBasisRenaming m Z) • mapFilt R.hφ (R.Λ.line (taggedWittRow (w α)) ((j : ℕ) + 1)) =
      chooseBasisRenaming m (fun α => rename2 g (Z α)) • mapFilt R.hφ (R.Λ.line (taggedWittRow (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI hUAux R (chooseBasisRenaming m fun α => rename2 g (Z α)) (g *
        chooseBasisRenaming m Z) 1 (taggedWittRow (w α))
      ((j : ℕ) + 1) (taggedRow_zero _) (taggedRow_primitive_of_isFrame hw α) (by omega) rfl (actOn_one _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := exists_tagNode_of_taggedRow_ne_zero _ l hl
        rw [rename_mul, hC p m Z hGAux k]
        exact (hC p m (fun α => rename2 g (Z α)) hZ' k).symm)
    rwa [liftedGeneratorAction_one] at key
  unfold orbitFrameCombination
  rw [smul_smul, PrimeCoordinates.smul_finset_box_sum, PrimeCoordinates.smul_finset_box_sum]
  congr 1
  funext α
  rw [PrimeCoordinates.smul_finset_box_sum, PrimeCoordinates.smul_finset_box_sum]
  congr 1
  funext j
  rw [smul_comm (g * chooseBasisRenaming m Z), smul_comm (chooseBasisRenaming m _), line α j]

end ArithmeticCore.NumberFields.AuxiliaryEstimates
