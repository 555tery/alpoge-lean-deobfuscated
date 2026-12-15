/- Reading edition
Relates chart weights to Witt multi-index weights and bounds the normalized series above a
row weight threshold by an exponentially decreasing multiple of the total series.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirements
public import Q.AdditionalResults.P.ParameterChoiceForMassInequality

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open scoped ENNReal

theorem weight_equivFunOnFinite (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (chartVariableWeight p) (Finsupp.equivFunOnFinite.symm a) = p * WittAuxiliary.WittMultiIndex.wt (WittAuxiliary.linearSlotWeight p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • chartVariableWeight p v) (fun _ => zero_smul ℕ _), WittAuxiliary.WittMultiIndex.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, chartVariableWeight, WittAuxiliary.linearSlotWeight, pow_succ]
  ring

theorem weight_single_index (p : ℕ) {s m : ℕ} (i : Fin s) (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (rowPrimePowerWeight p i) (Finsupp.equivFunOnFinite.symm a) = p * WittAuxiliary.WittMultiIndex.wt (WittAuxiliary.copyWeight p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • rowPrimePowerWeight p i v) (fun _ => zero_smul ℕ _), WittAuxiliary.WittMultiIndex.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, rowPrimePowerWeight, WittAuxiliary.copyWeight]
  split_ifs <;> ring

theorem sum_weight_powers (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    chartWeightSeries p (m := m + 1) x A =
      WittAuxiliary.mass2 (n := s) (m := m) (x ^ p) (WittAuxiliary.linearSlotWeight p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold chartWeightSeries WittAuxiliary.mass2
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, weight_equivFunOnFinite, pow_mul]
  · simp only [h, ↓reduceIte]

theorem dyadic_power_estimate (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * chartWeightSeries p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (rowPrimePowerWeight p i) b) ≤
      2 * 2 ^ h * chartWeightSeries p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [sum_weight_powers, sum_weight_powers, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * WittAuxiliary.mass2 ((z ^ p) ^ 2) (WittAuxiliary.linearSlotWeight p)
        (fun a => K < Finsupp.weight (rowPrimePowerWeight p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * WittAuxiliary.mass2 ((z ^ p) ^ 2) (WittAuxiliary.linearSlotWeight p) (fun a => 2 * u * p ^ m < a.wt (WittAuxiliary.copyWeight p i)) := by
        gcongr
        refine WittAuxiliary.Count2.mass_mono _ _ fun a ha => ?_
        rw [weight_single_index] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := WittAuxiliary.two_pow_mul_mass_bound hp hz' hh i

theorem row_upper_tail_bound (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * chartWeightSeries p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (rowPrimePowerWeight p i) b) ≤
      4 * chartWeightSeries p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with hDef9
  have hz2 : z ^ 2 = x := by
    rw [hDef9, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := dyadic_power_estimate p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := chartWeightSeries p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (rowPrimePowerWeight p i) b)
  set Z := chartWeightSeries p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hTwoPowNeZero : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right hTwoPowNeZero hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end ArithmeticCore.UniformSelection.AuxVar

theorem ArithmeticCore.UniformSelection.AuxVar.chart_weight_upper_tail_bound : ∀ (p : ℕ) [Fact p.Prime], ArithmeticCore.UniformSelection.AuxVar.ChartWeightUpperTailBound p := by
  intro p _ s l x _ _ _ hx i y
  refine ArithmeticCore.UniformSelection.AuxVar.row_upper_tail_bound p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
