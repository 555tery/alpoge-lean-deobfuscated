/- Reading edition
Combines small residue representatives with an independence estimate to construct a
nonsingular matrix of bounded entries and absorb its quartic constant into the next growth
function.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.I.IndependentSmallCongruentVectors

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore NumberField Module
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)
private theorem exists_small_residue_representative (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      logHouse y ≤ ArithmeticCore.integerLogHeight m + (2 * (d : ℝ) * (IntegralCoordinateTransfer.coordinateHeightFactor d :
          ℝ) + d) * onePlusLogAbsDiscriminant
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := PeriodBounds.QuotientAndDeterminantSizeBounds.exists_integral_coordinate_data2 F d hd
  have hD : 1 ≤ onePlusLogAbsDiscriminant F := PeriodBounds.QuotientAndDeterminantSizeBounds.one_le_log_discr_bound
  have hK : logHouse θ ≤ (IntegralCoordinateTransfer.coordinateHeightFactor d : ℝ) * onePlusLogAbsDiscriminant F := hT.hLogHouseLe3
  have hΔ : ArithmeticCore.integerLogHeight Δ ≤ (IntegralCoordinateTransfer.coordinateHeightFactor d :
      ℝ) * onePlusLogAbsDiscriminant F := hT.deltaHeight
  have hMulNe : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.mul_eq_sum_proj_mul x, e2, hy]
    ring
  have hDeltaNe : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := NumberFieldReduction2.logHouse_le_of_mul y _ hDeltaNe
  rw [hd, NumberFieldReduction2.logHouse_intCast] at h1
  have hTermBound : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logHouse ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ ArithmeticCore.integerLogHeight Δ +
          ArithmeticCore.integerLogHeight m + d * logHouse θ := by
    intro a _
    have r1 := PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_int_smul_le (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : ArithmeticCore.integerLogHeight (co x a % (Δ * m)) ≤ ArithmeticCore.integerLogHeight (Δ * m) := by
      apply PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_mono_of_abs_le
      have hn := Int.emod_nonneg (co x a) hMulNe
      have hl := Int.emod_lt (co x a) hMulNe
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have hHeightMul := PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_mul_le3 Δ m
    have hHeightPow := NumberFieldReduction2.logHouse_pow_le θ a
    have hAMulLe : (a : ℝ) * logHouse θ ≤ d * logHouse θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_nonneg4 θ)
    linarith
  have hB : 0 ≤ ArithmeticCore.integerLogHeight Δ + ArithmeticCore.integerLogHeight m + d * logHouse θ := by
    have := PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nonneg Δ; have :=
        PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nonneg m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_nonneg4 θ)
    linarith
  have h2 := PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_sum_le_add_card Finset.univ _ hB hTermBound
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hDeltaLe : ((d : ℝ) - 1) * ArithmeticCore.integerLogHeight Δ ≤ d * ArithmeticCore.integerLogHeight
      Δ := by nlinarith [PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nonneg Δ]
  have hDeltaBound : (d : ℝ) * ArithmeticCore.integerLogHeight Δ ≤ d * ((IntegralCoordinateTransfer.coordinateHeightFactor d :
      ℝ) * onePlusLogAbsDiscriminant F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hThetaBound : (d : ℝ) * logHouse θ ≤ d * ((IntegralCoordinateTransfer.coordinateHeightFactor d :
      ℝ) * onePlusLogAbsDiscriminant F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hDLeDMul : (d : ℝ) ≤ d * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem coordinate_error_le_quartic (d k : ℕ) :
    ((d : ℝ) + 1) * (IntegralCoordinateTransfer.coordinateHeightFactor d : ℝ) + 2 * d + (k * d : ℕ) + 2 + d *
        (IntegralCoordinateTransfer.coordinateHeightFactor d : ℝ) + 3 * (k * d : ℕ) +
      2 * d + max (2 * (d : ℝ) * (IntegralCoordinateTransfer.coordinateHeightFactor d : ℝ) + d) 0 + 3 ≤ 81 *
          (((d + k : ℕ) : ℝ) + 1) ^ 4 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_left (by positivity)]
  simp only [IntegralCoordinateTransfer.coordinateHeightFactor]
  push_cast
  have h1 : ((d : ℝ) + 1) ^ 4 + 4 * ((d : ℝ) + 1) ^ 3 * k ≤ ((d : ℝ) + k + 1) ^ 4 := by
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, mul_nonneg hd hk,
      mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 2) (pow_nonneg hk 2),
      mul_nonneg hd (pow_nonneg hk 2), mul_nonneg hd (pow_nonneg hk 3)]
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, mul_nonneg hd hk,
    mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 3) hk]

private theorem small_basis_of_independence (indep : ShortFullRankVectors) (d : ℕ)
    (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ, C ≤ 81 * (((d + card μ : ℕ) : ℝ) + 1) ^ 4 ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
    0 ≤ L → (∀ i, logHouse (y i) ≤ Y) → L + Y + C * onePlusLogAbsDiscriminant F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧
        ∀ b i, logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * onePlusLogAbsDiscriminant F ∧
          logHouse (t b) ≤ 2 * Real.log w ∧ logHouse (v b i) ≤ 2 * Real.log w := by
  classical
  set heightCoeff : ℝ := 2 * (d : ℝ) * (IntegralCoordinateTransfer.coordinateHeightFactor d : ℝ) + d with hRawConstantDef
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (IntegralCoordinateTransfer.coordinateHeightFactor d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with hOneLe2
  set nonnegCoeff : ℝ := max heightCoeff 0 with hC2Def
  refine ⟨C1 + d * K + 3 * M + 2 * d + nonnegCoeff + 3, ?_, ?_⟩
  · have hMk : M = card μ * d := by rw [hM, Fintype.card_prod, Fintype.card_fin]
    rw [hOneLe2, hMk]
    exact coordinate_error_le_quartic d (card            μ)
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + nonnegCoeff + 3 with hC
  set D : ℝ := onePlusLogAbsDiscriminant F with hDDef
  have hD : 1 ≤ D := PeriodBounds.QuotientAndDeterminantSizeBounds.one_le_log_discr_bound
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hDCastNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCoeffNonneg : 0 ≤ nonnegCoeff := le_max_right _ _
  have hLeNonnegCoeff : heightCoeff ≤ nonnegCoeff := le_max_left _ _
  have hSumLeCOneMulD : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [hOneLe2]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D - 1 by linarith)]
  have hCOneMulDNonneg : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D by linarith)
    linarith
  have hCMulDExpand : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + nonnegCoeff * D + 3 * D := by
    rw [hC]; ring
  have hMLeMulD : (M : ℝ) ≤ M * D := le_mul_of_one_le_right hMNonneg hD
  have hDLeDMul : (d : ℝ) ≤ d * D := le_mul_of_one_le_right hDCastNonneg hD
  have hDKDNonneg : 0 ≤ d * K * D := mul_nonneg (mul_nonneg hDCastNonneg hK0) (by linarith)
  have hCoeffMulDLe : heightCoeff * D ≤ nonnegCoeff * D := mul_le_mul_of_nonneg_right hLeNonnegCoeff (by linarith)
  have hCoeffMulDNonneg : 0 ≤ nonnegCoeff * D := mul_nonneg hCoeffNonneg (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hYNonneg : 0 ≤ Y := (PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_nonneg4 (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have hOneLeWReal : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hExpLogW : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLogHouseW : logHouse (w : 𝓞 F) = Real.log w := by
    have := NumberFieldReduction2.logHouse_intCast (F := F) (w : ℤ)
    rwa [Int.cast_natCast, PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nat_cast_of_one_le hw1] at this
  have hLogWNonneg : 0 ≤ Real.log w := Real.log_nonneg hOneLeWReal
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with hBDef
  rcases Nat.eq_zero_or_pos B with hB0 | hBPos
  ·
    have hLLtCOneMulD : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag :
          (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases hEq22 : b = i
        · simp [hEq22]
        · simp [hEq22]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases hEq22 : b = i
        · rw [ite_eq_left hEq22, zero_mul, zero_add, mul_one, hLogHouseW]
          linarith
        · rw [ite_eq_right hEq22, zero_mul, zero_add, mul_zero, PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_zero]
          linarith
      · rw [PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_zero]
        linarith
      · by_cases hEq22 : b = i
        · rw [ite_eq_left hEq22, NumberFieldReduction2.logHouse_one]
          linarith
        · rw [ite_eq_right hEq22, PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_zero]
          linarith
  have hB1 : 1 ≤ B := hBPos
  have hOneLeBReal : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBLeExp : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have hExpLtBAddOne : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have hLogBUpper : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr hBLeExp
  obtain ⟨θ, f, Δ, co, hT⟩ := PeriodBounds.QuotientAndDeterminantSizeBounds.exists_integral_coordinate_data2 F d hd
  have hθ : logHouse θ ≤ K * D := hT.hLogHouseLe3
  have hThetaHeightNonneg := PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_nonneg4 θ
  have hind := NumberFieldBounds.linearIndependent_powers_rat_of_int d θ hT.linearIndependent
  have hLogBSizeBound : Real.log B + (d + 1) * IntegralCoordinateTransfer.coordinateHeightFactor d * onePlusLogAbsDiscriminant F + 2 * d ≤
      L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize :
      (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
          IntegralCoordinateTransfer.coordinateHeightFactor d * onePlusLogAbsDiscriminant F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 hBLeExp (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
        IntegralCoordinateTransfer.coordinateHeightFactor d * onePlusLogAbsDiscriminant F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := hExpLogW
  have hRelationAux := PeriodBounds.QuotientAndDeterminantSizeBounds.congruence_comap_of_no_small_relation hT
      y w B hB1 hY hsize hLogBSizeBound hrel
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (PeriodBounds.QuotientAndDeterminantSizeBounds.congruenceSubgroup2 y w).comap
          (PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap (d := d)
          θ) := by
    intro m
    rw [AddSubgroup.mem_comap, PeriodBounds.QuotientAndDeterminantSizeBounds.mem_congruenceSubgroup_iff]
    refine ⟨0, PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap_apply,
        PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap_apply,
        Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, hVMem, hDetAux, hVAlgOfSize⟩ :=
    indep (μ × Fin d) ((PeriodBounds.QuotientAndDeterminantSizeBounds.congruenceSubgroup2 y w).comap
        (PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap (d := d)
        θ)) w B
    (by omega) (by omega) hU hRelationAux
  rw [← hM] at hVAlgOfSize
  obtain ⟨e, he⟩ := PeriodBounds.QuotientAndDeterminantSizeBounds.exists_nonzero_minor_of_power_basis_rows hind hd v hDetAux
  have hExistsCoeffs : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F,
      ∀ i, t * y i + (w : 𝓞 F) * u i = PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap θ (v (e k)) i := by
    intro k
    have := hVMem (e k)
    rwa [AddSubgroup.mem_comap, PeriodBounds.QuotientAndDeterminantSizeBounds.mem_congruenceSubgroup_iff] at this
  choose P U hP using hExistsCoeffs
  have hres : ∀ k : μ, ∃ t : 𝓞 F,
      ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ logHouse t ≤ ArithmeticCore.integerLogHeight (w : ℤ) + heightCoeff * D :=
    fun k => exists_small_residue_representative d F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T hTSpec3 hHeightLe22 using hres
  choose Q hQ using hTSpec3
  have hentry : ∀ k i,
      T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have hVAbsBound : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (hVAlgOfSize (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have hTwoMAddOneLeExp : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by
        linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have hExpLeTwoB : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have hExpMulULe := mul_le_mul_of_nonneg_right hExpLeTwoB hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have hMLeScaledM : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right hMNonneg h5
      have hExpMulBNonneg : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right hTwoMAddOneLeExp hExpMulBNonneg
      have hScaledSumExpand : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have hExpMulAssoc : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [hExpMulAssoc]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [hExpLogW]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have hCoordLogHouseBound : ∀ k i, logHouse (PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap θ
      (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) *
      D := by
    intro k i
    have hExponentNonneg : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := PeriodBounds.QuotientAndDeterminantSizeBounds.logHouse_powerCoordinateMap_le θ (v
        (e k)) i hExponentNonneg (fun a => hVAbsBound k (i, a))
    have h2 : (d : ℝ) * logHouse θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ hDCastNonneg
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have hMatrixEq : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [hMatrixEq]
    exact he
  · intro k i
    have hLogHouseT : logHouse (T k) ≤ Real.log w + heightCoeff * D := by
      have := hHeightLe22 k
      rwa [PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nat_cast_of_one_le hw1] at this
    have hLogHouseTY : logHouse (T k * y i) ≤ Real.log w + heightCoeff * D + Y := by
      linarith [NumberFieldReduction2.logHouse_mul_le (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := hCoordLogHouseBound k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_le_log_house_nat_cast_mul hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap θ
          (v (e k)) i + -(T k *
          y i) := by
        rw [← hentry]
        ring
      have h1 := NumberFieldReduction2.logHouse_add_le (PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap θ
          (v (e k)) i) (-(T k * y i))
      rw [NumberFieldReduction2.logHouse_neg] at h1
      have h2 := hCoordLogHouseBound k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (logHouse (PeriodBounds.QuotientAndDeterminantSizeBounds.powerCoordinateMap θ (v (e k)) i)) (logHouse (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + heightCoeff * D + Y) := max_le_max h2 hLogHouseTY
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + heightCoeff * D + Y) + 1 ≤
          2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + heightCoeff * D + Y) with
          ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

private theorem self_le_iterate_of_self_le2 {G : ℕ → ℕ} (hG : ∀ x, x ≤ G x) (j x : ℕ) : x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hG _)

private theorem quartic_le_next_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hScaledFourthLeG : ∀ b, (b + 2) ^ 4 * 2 ^ 96 ≤ G b := by
    intro b
    have h1 : (b + 2) ^ 100 ≤ baseGrowth a b := by
      unfold baseGrowth
      calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            (by simpa using Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
    have h2 : (b + 2) ^ 4 * 2 ^ 96 ≤ (b + 2) ^ 100 := by
      rw [show 100 = 4 + 96 from rfl, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact h2.trans (h1.trans (h.1.2 b))
  have hLeG : ∀ x, x ≤ G x := by
    intro x
    have h1 : x ≤ (x + 2) ^ 4 * 2 ^ 96 :=
      (Nat.le_add_right x 2).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _
        (by positivity)))
    exact h1.trans (hScaledFourthLeG x)
  have h3 : G n ≤ G^[9] n := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_add_apply]
    exact self_le_iterate_of_self_le2 hLeG 8 _
  have h4 : 81 * (n + 1) ^ 4 ≤ (n + 2) ^ 4 * 2 ^ 96 := by
    have : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
    calc 81 * (n + 1) ^ 4 ≤ 2 ^ 96 * (n + 2) ^ 4 := Nat.mul_le_mul (by norm_num) this
      _ = (n + 2) ^ 4 * 2 ^ 96 := by ring
  exact h4.trans ((hScaledFourthLeG n).trans (h3.trans (h.2 n)))

theorem ForwardStepInputs.small_determinant_basis_after_step : holdsAfterForwardStep EffectiveChain.smallDeterminantBasis := by
  intro a G G' h d μ _ _
  obtain ⟨C, hC, hP⟩ :=
    small_basis_of_independence (shortFullRankVectors_of_approximation latticeApproximation_holds) d μ
  exact ⟨C, hC.trans (by exact_mod_cast quartic_le_next_growth h _), hP⟩

end ArithBounds.ProjectiveEstimates.OrderedLevels
