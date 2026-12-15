/- Reading edition
Shows the local height vanishes at the bottom and, under zero volume, at the top.
Expresses the local value of a bounded filtration as a negative finite sum of adjusted
degrees.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart2

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory MetricCone ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalValueDegreeSum

theorem localHeight_bot (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) : A.B.localHeight q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 q).lift_bot, Closed2.heightAt_bot n.pt.2]

theorem localHeight_top_of_volume_zero (A : LocalExpansionData) (q : Nat.Primes) {n : A.X q} (hn : (A.bracket2 q).volume3 n = 0) :
    A.B.localHeight q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.heightAt_origin_pow (ι := Unit) n.pt.2
  rw [Closed2.pow_unit] at top
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 q).lift_top2, top]
  exact mul_eq_zero_of_right _ hn

theorem adjusted_degree_bot (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) : degreeWithLocalHeight A q n (⊥ :
    A.M.Sub Unit) = 0 := by
  rw [degreeWithLocalHeight, localHeight_bot A q n, mul_zero, add_zero]
  exact A.deg_bot

theorem adjusted_degree_top_of_volume_zero (A : LocalExpansionData) (q : Nat.Primes) {n : A.X q} (hn : (A.bracket2 q).volume3 n = 0) :
    degreeWithLocalHeight A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [degreeWithLocalHeight, localHeight_top_of_volume_zero A q hn, mul_zero, add_zero]
  exact A.deg_top

theorem local_value_eq_neg_integral_degree (A : LocalExpansionData) (q : Nat.Primes) {n : A.X q} {y : A.M.F}
    (hn : (A.bracket2 q).volume3 n = 0)
    (hy : A.isFiniteBasic y) : A.localFiltrationValue q n y = -∫ a, degreeWithLocalHeight A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.localHeight q (y.step a) n :=
    (Filtration2.integrable_step_of_finite_range hy.1 (fun S => A.B.localHeight q S n) (localHeight_bot A q n)
        (localHeight_top_of_volume_zero A q hn)).const_mul _
  have hBEqIntegral : (A.bracket2 q).b y n = ∫ a, A.B.localHeight q (y.step a) n := by
    simp only [(A.bracket2 q).busemann_eq_integral y hy.1 n hn, ArithmeticModel2.localHeight, A.B.embeddingEq]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.integrable_deg_step hy
  simp only [LocalExpansionData.localFiltrationValue, LocalExpansionData.D, degreeWithLocalHeight, hBEqIntegral]
  rw [integral_add hd hb, integral_const_mul]
  simp only [LocalExpansionData.indexWeight]
  ring

theorem sum_Ioc_eq_sum_range_reverse (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end LocalValueDegreeSum

open LocalValueDegreeSum in
theorem local_value_eq_neg_sum_degree : LocalValueDegreeSum := by
  intro A q n y R hn hy hR
  rw [local_value_eq_neg_integral_degree A q hn hy,
    hR.integral_eq_sum (degreeWithLocalHeight A q n) (adjusted_degree_bot A q n) (adjusted_degree_top_of_volume_zero A q hn),
    sum_Ioc_eq_sum_range_reverse R fun a => degreeWithLocalHeight A q n (y.step a)]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
