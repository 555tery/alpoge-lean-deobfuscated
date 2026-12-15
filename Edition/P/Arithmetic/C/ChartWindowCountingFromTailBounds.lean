/- Reading edition
Combines row weight tail estimates with geometric sums over integer tuples to control
counts outside chart weight windows and derive the window counting result.
-/

module
public import P.Arithmetic.D.DyadicChartCountingEstimates

@[expose] public section

noncomputable section
open scoped ENNReal

namespace ArithmeticCore.UniformSelection.AuxVar.ChartWeightCounting

variable (p : ℕ) [Fact p.Prime]

open Classical in
def indicatorWeightTerm {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (chartVariableWeight p) b else 0

theorem chartWeightSeries_eq_tsum {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    chartWeightSeries p x A = ∑' b, indicatorWeightTerm p x A b := rfl

theorem chart_weight_ne_zero {s m : ℕ} (v : Fin s × Fin m) : chartVariableWeight p v ≠ 0 := by
  simp [chartVariableWeight, (Fact.out : p.Prime).ne_zero]

theorem finite_weight_le_of_pos {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ => Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (chart_weight_ne_zero p v) b).trans hb

theorem cumulative_count_series_eq {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * count2 {b | Finsupp.weight (chartVariableWeight p) b ≤ w ∧ A b} = chartWeightSeries p x A * (1 - x)⁻¹ := by
  simp only [count2, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, chartWeightSeries_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [indicatorWeightTerm, if_pos hA, ← tsum_geometric_tail2]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (chartVariableWeight p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [indicatorWeightTerm, Set.indicator_apply, hA]

theorem lt_or_lt_of_not_abs_sub_le {d l t m : ℕ} (h : ¬ |(d : ℤ) - l * p ^ m| ≤ t * p ^ m) :
    (l + t) * p ^ m < d ∨ d + t * p ^ m < l * p ^ m := by
  rw [abs_le, not_and_or, not_le, not_le] at h
  have e : ((l : ℤ) + t) * (p : ℤ) ^ m = l * p ^ m + t * p ^ m := add_mul _ _ _
  rcases h with h | h
  · right
    have h' : (d : ℤ) + t * p ^ m < l * p ^ m := by linarith
    exact_mod_cast h'
  · left
    have h' : ((l : ℤ) + t) * p ^ m < d := by linarith
    exact_mod_cast h'

theorem outside_window_series_le_row_tails {s l : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1) (hPowHalf : x ^ p ^ 2 ^ l = 2⁻¹) (t : ℕ) :
    ∑' w, x ^ w * count2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w ∧ ¬ InChartWeightWindow p l t w b} ≤
      (∑ i, (chartWeightSeries p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => (l + t) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i) b) +
          chartWeightSeries p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            Finsupp.weight (rowPrimePowerWeight p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l)) +
        2⁻¹ ^ t * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True)) * (1 - x)⁻¹ := by
  calc _ = ∑' b, ∑' w, x ^ w *
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w ∧ ¬ InChartWeightWindow p l t w b}.indicator 1 b := by
        simp only [count2, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ,
          (∑ i, (indicatorWeightTerm p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i) b) b +
            indicatorWeightTerm p x (fun b => Finsupp.weight (rowPrimePowerWeight p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b) +
          2⁻¹ ^ t * indicatorWeightTerm p x (fun _ => True) b) * (1 - x)⁻¹ := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        by_cases hWeightClose2 : ∀ i, |(Finsupp.weight (rowPrimePowerWeight p i) b : ℤ) - l * p ^ 2 ^ l| ≤ t * p ^ 2 ^ l
        · calc ∑' w, x ^ w * _ ≤
                ∑' w, (if Finsupp.weight (chartVariableWeight p) b + t * p ^ 2 ^ l + 1 ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (chartVariableWeight p) b ≤ w ∧ ¬ InChartWeightWindow p l t w b
                · have h3 : Finsupp.weight (chartVariableWeight p) b + t * p ^ 2 ^ l + 1 ≤ w := by
                    by_contra h3
                    exact hw.2 (by unfold InChartWeightWindow; exact ⟨hWeightClose2, hw.1, by omega⟩)
                  simp [Set.indicator_apply, hw, h3]
                · simp [Set.indicator_apply, hw]
            _ = x ^ (Finsupp.weight (chartVariableWeight p) b + t * p ^ 2 ^ l + 1) * (1 - x)⁻¹ := tsum_geometric_tail2 _ _
            _ ≤ _ := by
                gcongr
                calc x ^ (Finsupp.weight (chartVariableWeight p) b + t * p ^ 2 ^ l + 1)
                      ≤ x ^ (Finsupp.weight (chartVariableWeight p) b + t * p ^ 2 ^ l) := pow_antitone_of_le_one hx1 (Nat.le_succ _)
                  _ = 2⁻¹ ^ t * x ^ Finsupp.weight (chartVariableWeight p) b := by rw [pow_add, pow_mul', hPowHalf, mul_comm]
                  _ ≤ _ := by rw [indicatorWeightTerm, if_pos trivial]; exact le_add_self
        · push_neg at hWeightClose2
          obtain ⟨i, hi⟩ := hWeightClose2
          have hud := lt_or_lt_of_not_abs_sub_le p (not_le.2 hi)
          calc ∑' w, x ^ w * _ ≤ ∑' w, (if Finsupp.weight (chartVariableWeight p) b ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (chartVariableWeight p) b ≤ w ∧ ¬ InChartWeightWindow p l t w b
                · simp [Set.indicator_apply, hw, hw.1]
                · simp [Set.indicator_apply, hw]
            _ = x ^ Finsupp.weight (chartVariableWeight p) b * (1 - x)⁻¹ := tsum_geometric_tail2 _ _
            _ ≤ _ := by
                gcongr
                refine le_trans ?_ le_self_add
                refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
                  indicatorWeightTerm p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i) b) b +
                    indicatorWeightTerm p x (fun b => Finsupp.weight (rowPrimePowerWeight p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b)
                  (fun _ _ => zero_le) (Finset.mem_univ i))
                rcases hud with h | h <;> simp [indicatorWeightTerm, h]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
          ENNReal.tsum_mul_left]
        simp only [ENNReal.tsum_add, chartWeightSeries_eq_tsum]

theorem outside_window_series_le_of_tails {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1)
    (hPowHalf : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * chartWeightSeries p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i) b) ≤
        4 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * chartWeightSeries p (m := 2 ^ l) x (fun b => Finsupp.weight (rowPrimePowerWeight p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True)) (t : ℕ) :
    ∑' w, x ^ w * count2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w ∧ ¬ InChartWeightWindow p l t w b} ≤
      ((7 * s : ℕ) : ℝ≥0∞) * (chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) := by
  set Z := chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True)
  refine (outside_window_series_le_row_tails p hx1 hPowHalf t).trans ?_
  rw [show ((7 * s : ℕ) : ℝ≥0∞) * (Z * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) =
    ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) * (1 - x)⁻¹ by ring]
  refine mul_le_mul_right_ennreal ?_ _
  have hq : (2⁻¹ : ℝ≥0∞) ^ t ≤ 2⁻¹ ^ (t / 2) := pow_antitone_of_le_one (by norm_num) (Nat.div_le_self t 2)
  calc _ ≤ ∑ _i : Fin s, (4 * Z * 2⁻¹ ^ (t / 2) + 2 * Z * 2⁻¹ ^ (t / 2)) + Z * 2⁻¹ ^ (t / 2) :=
        add_le_add (Finset.sum_le_sum fun i _ => add_le_add (le_mul_inv_two_pow (htail i t).1)
          ((le_mul_inv_two_pow (htail i t).2).trans (mul_le_mul_left_ennreal hq _)))
          (by rw [mul_comm]; exact mul_le_mul_left_ennreal hq Z)
    _ = ((6 * s + 1 : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        gcongr
        omega

theorem outside_window_mass_bound {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (hPowHalf : x ^ p ^ 2 ^ l = 2⁻¹)
    (hZNeTop2 : chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * chartWeightSeries p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i) b) ≤
        4 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * chartWeightSeries p (m := 2 ^ l) x (fun b => Finsupp.weight (rowPrimePowerWeight p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True)) {c' : ℕ} (hSLe15 : 14 * s ≤ 2 ^ (2 * c')) :
    2⁻¹ * (chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) ≤
      ∑' w, x ^ w * count2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | InChartWeightWindow p l (4 * c') w b} := by
  set Z' := chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  set S := ∑' w, x ^ w * count2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | InChartWeightWindow p l (4 * c') w b}
  have h1 : Z' ≤ S + ∑' w, x ^ w *
      count2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w ∧ ¬ InChartWeightWindow p l (4 * c') w b} := by
    have hZ' : Z' = ∑' w, x ^ w *
        count2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w ∧ True} :=
      (cumulative_count_series_eq p x (fun _ => True)).symm
    rw [hZ', ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [← mul_add]
    refine mul_le_mul_left_ennreal ?_ _
    simp only [count2]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    by_cases hS : InChartWeightWindow p l (4 * c') w b <;> by_cases hW : Finsupp.weight (chartVariableWeight p) b ≤ w <;> simp [hS, hW]
  have h2 : ∑' w, x ^ w *
      count2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w ∧ ¬ InChartWeightWindow p l (4 * c') w b} ≤ 2⁻¹ * Z' := by
    refine (outside_window_series_le_of_tails p hs hx1 hPowHalf htail (4 * c')).trans ?_
    have h3 : ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 :=
      dyadic_le_of_cross_mul_le (by rw [show 4 * c' / 2 = 2 * c' by omega]; omega)
    simp only [Nat.cast_one, one_mul, pow_one] at h3
    calc ((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ (4 * c' / 2) = ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) * Z' := by
          ring
      _ ≤ 2⁻¹ * Z' := mul_le_mul_right_ennreal h3 _
  have h4 : 2⁻¹ * Z' + 2⁻¹ * Z' ≤ S + 2⁻¹ * Z' := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact h1.trans (add_le_add le_rfl h2)
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) hZNeTop2) h4

theorem polynomial_geometric_tail_le2 {s : ℕ} (hs : 0 < s) (c' : ℕ) :
    ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) ≤
      ((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
  calc _ ≤ ∑' y, ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (if c' ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        split_ifs with h1 h2
        · refine dyadic_le_of_cross_mul_le ?_
          have h3 := pow_le_mul_pow_two_pow_div (a := 4) (by norm_num) hs y
          calc y ^ s * 2 ^ (y / 4) ≤ (4 * s) ^ s * 2 ^ (y / 4) * 2 ^ (y / 4) := Nat.mul_le_mul_right _ h3
            _ = (4 * s) ^ s * 2 ^ (y / 4 + y / 4) := by rw [pow_add]; ring
            _ ≤ (4 * s) ^ s * 2 ^ ((y - 1) / 2 + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
            _ = 2 * (4 * s) ^ s * 2 ^ ((y - 1) / 2) := by rw [pow_succ]; ring
        · exact absurd (by omega) h2
        · simp
        · simp
    _ = ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (8 * 2⁻¹ ^ c') := by
        rw [ENNReal.tsum_mul_left, tsum_half_pow_div_four_tail]
    _ = _ := by push_cast; ring

theorem tsum_half_pow_le (s c' : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ (2 * c') := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ (2 * c') * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine pow_antitone_of_le_one (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ (2 * c') * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum_pi_prod_eq_pow2 (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ (2 * c') * 8 ^ s := by gcongr; exact tsum_half_pow_nat_abs_div_two_le
    _ = _ := mul_comm _ _

theorem weighted_window_tail_sum_le {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (hPowHalf : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * chartWeightSeries p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i) b) ≤
        4 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * chartWeightSeries p (m := 2 ^ l) x (fun b => Finsupp.weight (rowPrimePowerWeight p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | InChartWeightWindow p l y w b ∧ ¬ InChartWeightWindow p l (y - 1) w b}.ncard *
          (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ((112 * s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  set Z' := chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  let D : ℕ → ℕ → Set (Fin s × Fin (2 ^ l) →₀ ℕ) := fun t w =>
    {b | Finsupp.weight (chartVariableWeight p) b ≤ w ∧ ¬ InChartWeightWindow p l t w b}
  let α : ℕ → ℝ≥0∞ := fun y => ((if 4 * c' < y then (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s else 0 : ℕ) : ℝ≥0∞)
  have hw : ∀ w, ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | InChartWeightWindow p l y w b ∧ ¬ InChartWeightWindow p l (y - 1) w b}.ncard *
        (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤ ∑' y, α y * count2 (D (y - 1) w) := by
    intro w
    refine (coe_finsum_le_tsum _).trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [finsum_eq_if]
    simp only [α]
    split_ifs with hy
    · rw [Nat.cast_mul, mul_comm]
      refine mul_le_mul_left_ennreal ((ncard_le_count _).trans (count_mono3 fun b hb => ?_)) _
      simp only [Set.mem_setOf_eq, D, InChartWeightWindow] at hb ⊢
      exact ⟨hb.1.2.1, hb.2⟩
    · simp
  calc _ ≤ ∑' w, x ^ w * ∑' y, α y * count2 (D (y - 1) w) :=
        ENNReal.tsum_le_tsum fun w => mul_le_mul_left_ennreal (hw w) _
    _ = ∑' y, α y * ∑' w, x ^ w * count2 (D (y - 1) w) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun y => tsum_congr fun w => ?_
        ring
    _ ≤ ∑' y, α y * (((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ ((y - 1) / 2)) :=
        ENNReal.tsum_le_tsum fun y =>
          mul_le_mul_left_ennreal (outside_window_series_le_of_tails p hs hx1 hPowHalf htail (y - 1)) _
    _ = (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        simp only [α]
        split_ifs
        · push_cast
          simp only [mul_pow]
          ring
        · simp
    _ ≤ (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          (((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') := mul_le_mul_left_ennreal (polynomial_geometric_tail_le2 hs c') _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

theorem shifted_row_count_series_le {s l : ℕ} (x : ℝ≥0∞) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w ∧
          (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i₀) b}.ncard *
          (52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (chartWeightSeries p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i₀) b) * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
            count2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w ∧
              (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mul_le_mul_left_ennreal ?_ _
        refine (coe_finsum_le_tsum _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        refine Finset.sum_le_sum fun i₀ _ => ?_
        rw [Nat.cast_mul, mul_comm]
        exact mul_le_mul_left_ennreal (ncard_le_count _) _
    _ = _ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [← cumulative_count_series_eq, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        ring

theorem shifted_row_series_le_of_tails {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * chartWeightSeries p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i) b) ≤
        4 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * chartWeightSeries p (m := 2 ^ l) x (fun b => Finsupp.weight (rowPrimePowerWeight p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (chartWeightSeries p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i₀) b) * (1 - x)⁻¹) ≤
      ((4 * s * 8 ^ s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), chartWeightSeries p (m := 2 ^ l) x
      (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i₀) b) ≤
        4 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := le_mul_inv_two_pow (htail i₀ (4 * c' + ∑ i, (e i).natAbs)).1
    rwa [← add_assoc] at h
  have hc : ((4 * c') ^ s : ℕ) * (2⁻¹ : ℝ≥0∞) ^ (2 * c') ≤ ((4 * s) ^ s : ℕ) * 2⁻¹ ^ c' := by
    refine dyadic_le_of_cross_mul_le ?_
    have h := pow_le_mul_pow_two_pow_div (a := 1) (by norm_num) hs c'
    simp only [one_mul, Nat.div_one] at h
    calc (4 * c') ^ s * 2 ^ c' = 4 ^ s * c' ^ s * 2 ^ c' := by rw [mul_pow]
      _ ≤ 4 ^ s * (s ^ s * 2 ^ c') * 2 ^ c' := by gcongr
      _ = (4 * s) ^ s * 2 ^ (2 * c') := by rw [mul_pow, two_mul, pow_add]; ring
  generalize chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) = Z at hq ⊢
  push_cast at hc
  calc _ ≤ ∑' e : Fin s → ℤ, ∑ coordIndex6 : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
          (4 * Z * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹) :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mul_le_mul_left_ennreal (mul_le_mul_right_ennreal (hq e i₀) _) _
    _ = (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          (8 ^ s * 2⁻¹ ^ (2 * c')) := mul_le_mul_left_ennreal (tsum_half_pow_le s c') _
    _ = (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (c' : ℝ≥0∞)) ^ s * 2⁻¹ ^ (2 * c')) := by
        push_cast
        simp only [mul_pow]
        ring
    _ ≤ (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (s : ℝ≥0∞)) ^ s * 2⁻¹ ^ c') := mul_le_mul_left_ennreal hc _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

end ArithmeticCore.UniformSelection.AuxVar.ChartWeightCounting

open ArithmeticCore.UniformSelection.AuxVar.ChartWeightCounting in
theorem ArithmeticCore.UniformSelection.AuxVar.window_counting_of_tail_bounds : ∀ (p : ℕ) [Fact p.Prime], ArithmeticCore.UniformSelection.AuxVar.WindowCountingOfTailBounds p := by
  intro p _ hM s g n₀ l c' hs hg hn₀ hl hc'
  intro m c
  obtain ⟨x, _, hx1, hPowHalf, hxUpper, hxLower, htail⟩ := hM s l hl
  obtain ⟨hK, hSLe15⟩ := parameter_estimates hs hg hn₀ hc'
  have hMulInvNeZero : chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero hxUpper (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have hMulInvNeTop : chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top hxLower (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  have hp0 : ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  refine exists_lt_of_weighted_sum_bounds (x := x)
    (Q := ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹))
    (a := ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') (b := 2⁻¹)
    _ _ (mul_ne_zero hp0 hMulInvNeZero) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hMulInvNeTop)
    ?_ ?_ ?_
  · refine (weighted_convolution_le (weighted_window_tail_sum_le p hs hx1.le hPowHalf htail g c') ((shifted_row_count_series_le p x g c').trans (shifted_row_series_le_of_tails p hs htail g c'))).trans
      (le_of_eq ?_)
    generalize chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (tsum_finite_le _ (fun w => (finite_weight_le_of_pos p w).subset fun b hb => by
      simp only [Set.mem_setOf_eq, InChartWeightWindow] at hb ⊢
      exact hb.2.1) _ _ (outside_window_mass_bound p hs hx1.le hPowHalf hMulInvNeTop htail hSLe15))
    generalize chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤
        ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := cross_mul_le_of_dyadic_le h1
    omega
