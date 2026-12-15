/- Reading edition
Shows that distinct integers bounded in absolute value by H remain distinct modulo primes
exceeding 2H and establishes existence of reduced support data.
-/

import P.NumberFields.G.GenericFiberReductionEstimatesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LargePrimeReductionAndInjectivity

theorem not_dvd_sub_of_abs_le {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H) (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem injective_zmod_cast_of_two_mul_lt {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine not_dvd_sub_of_abs_le (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end LargePrimeReductionAndInjectivity

open LargePrimeReductionAndInjectivity in
theorem reduction_exists_and_cast_injective : LargePrimeReductionAndInjectivity := by
  intro A k R H N z C π hP
  have hPairwise : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    not_dvd_sub_of_abs_le (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => intMatrixCast _ (C.E.mappedLift v), fun v => ?_, fun v w hvw e => hPairwise hvw ?_,
    fun v => A.restrictValue π (C.E.z v), C.E.R, fun v => A.bounded_by_reduce π (C.E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩,
    injective_zmod_cast_of_two_mul_lt C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (algClosureZMod π.1) (π.1 : ℕ)]
    simp only [intMatrixCast, Matrix.map_apply, C.mappedLift, ClassWordReduction.branchSpace] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
