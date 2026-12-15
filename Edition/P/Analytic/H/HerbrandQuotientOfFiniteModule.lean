/- Reading edition
Uses kernel–range counting to prove that the even and odd Tate cohomology groups of a
finite module with σⁿ = 1 have equal size, so the Herbrand quotient equals one.
-/

import Mathlib
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.C.CyclicCohomologyNormSumIdentities

namespace Deduction2

namespace RayNormReciprocity

namespace CyclicCohomology

variable {A : Type*} [AddCommGroup A]

private theorem card_quotient_mul_card_eq {B : Type*} [AddCommGroup B] [Finite B] (K R : AddSubgroup B)
    (h : R ≤ K) : Nat.card (K ⧸ R.addSubgroupOf K) * Nat.card R = Nat.card K := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (R.addSubgroupOf K)]
  rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]

private theorem card_ker_mul_card_range {B : Type*} [AddCommGroup B] [Finite B] (f : AddMonoid.End B) :
    Nat.card f.ker * Nat.card f.range = Nat.card B := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

theorem card_even_eq_card_odd_tate [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    Nat.card (FixedPointsModNorm σ n) = Nat.card (oddTateCohomology σ n) := by
  have h1 := card_quotient_mul_card_eq (1 - σ).ker (normSumEnd σ n).range (range_normSumEnd_le_ker_one_sub σ n hσ)
  have h2 := card_quotient_mul_card_eq (normSumEnd σ n).ker (1 - σ).range (range_one_sub_le_ker_normSumEnd σ n hσ)
  have h3 := card_ker_mul_card_range (1 - σ)
  have h4 := card_ker_mul_card_range (normSumEnd σ n)
  have p1 : 0 < Nat.card (1 - σ).range := Nat.card_pos
  have p2 : 0 < Nat.card (normSumEnd σ n).range := Nat.card_pos
  change Nat.card ((1 - σ).ker ⧸ (normSumEnd σ n).range.addSubgroupOf (1 - σ).ker) =
    Nat.card ((normSumEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (normSumEnd σ n).ker)
  have key : Nat.card ((1 - σ).ker ⧸ (normSumEnd σ n).range.addSubgroupOf (1 - σ).ker) *
      (Nat.card (normSumEnd σ n).range * Nat.card (1 - σ).range) =
      Nat.card ((normSumEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (normSumEnd σ n).ker) *
      (Nat.card (normSumEnd σ n).range * Nat.card (1 - σ).range) := by
    calc _ = Nat.card A := by rw [← mul_assoc, h1, h3]
      _ = _ := by rw [← h4, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p2 p1) key

theorem herbrandQuotient_finite_eq_one [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    hasFiniteTateCohomology σ n ∧ herbrandQuotient σ n = 1 := by
  have hQuotientFinite : Finite (FixedPointsModNorm σ n) :=
    inferInstanceAs (Finite ((1 - σ).ker ⧸ (normSumEnd σ n).range.addSubgroupOf (1 - σ).ker))
  have f1 : Finite (oddTateCohomology σ n) :=
    inferInstanceAs (Finite ((normSumEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (normSumEnd σ n).ker))
  refine ⟨⟨hQuotientFinite, f1⟩, ?_⟩
  have p : 0 < Nat.card (FixedPointsModNorm σ n) :=
    haveI : Nonempty (FixedPointsModNorm σ n) := ⟨0⟩
    Nat.card_pos
  unfold herbrandQuotient
  rw [← card_even_eq_card_odd_tate σ n hσ]
  have : (Nat.card (FixedPointsModNorm σ n) : ℚ) ≠ 0 := by exact_mod_cast p.ne'
  exact div_self this

end CyclicCohomology

end RayNormReciprocity

end Deduction2
