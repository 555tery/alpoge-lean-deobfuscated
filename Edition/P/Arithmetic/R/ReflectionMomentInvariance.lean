/- Reading edition
Shows that negating the frequency set leaves the eighth moment of the cubic exponential
sum unchanged, using that Haar measure on the torus is a negation-invariant probability
measure.
-/

module

public import P.Arithmetic.E.EighthMomentForCubicWeylSums
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting
open UnitAddTorus MeasureTheory

namespace ReflectionMomentInvariance

theorem mFourier_neg_eq_neg_arg {d : Type*} [Fintype d] (m : d → ℤ) (t : UnitAddTorus d) :
    mFourier (-m) t = mFourier m (-t) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, neg_smul, smul_neg]

theorem torus_volume_isProbability {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
  ⟨by simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ]⟩

theorem torus_volume_neg_eq {d : Type*} [Fintype d] :
    (volume : Measure (UnitAddTorus d)).neg = volume :=
  have := torus_volume_isProbability (d := d)
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)).neg :=
    ⟨by rw [Measure.neg_apply, Set.neg_univ, measure_univ]⟩
  have : (volume : Measure (UnitAddTorus d)).neg.IsAddHaarMeasure :=
    (AddEquiv.neg (UnitAddTorus d)).isAddHaarMeasure_map volume continuous_neg continuous_neg
  Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem cubic_sum_image_neg (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) :
    cubicWeylSum (I.image fun n => -n) a t = cubicWeylSum I (fun n => a (-n)) (-t) := by
  unfold cubicWeylSum
  rw [Finset.sum_image fun x _ y _ h => neg_injective h]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hWitness : (![-n, (-n) ^ 3] : Fin 2 → ℤ) = -![n, n ^ 3] := by
    ext i
    fin_cases i <;> simp [Odd.neg_pow (by decide : Odd 3)]
  rw [hWitness, mFourier_neg_eq_neg_arg]

end ReflectionMomentInvariance

open ReflectionMomentInvariance in
theorem reflection_moment_invariance_holds : ReflectionMomentInvariance := by
  intro I a
  have : (volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant := ⟨torus_volume_neg_eq⟩
  simp_rw [cubic_sum_image_neg]
  exact integral_neg_eq_self (fun t => ‖cubicWeylSum I (fun n => a (-n)) t‖ ^ 8) volume

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
