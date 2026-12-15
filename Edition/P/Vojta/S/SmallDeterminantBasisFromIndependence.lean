/- Reading edition
Uses bounded coefficient independence to construct a matrix with nonzero determinant and
controlled logarithmic houses, absorbing a quartic error into the next growth function.
-/

import P.Vojta.W.WittIdentityAndHeightTransferHypotheses
import P.Vojta.C.CongruenceLatticeArithmeticReduction
import P.Vojta.L.LogHouseAndIdealElementBounds
import P.Arithmetic.L.LatticeIndependenceFromDualEstimate
import P.Arithmetic.L.LatticeApproximationByCharacterSums

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open NumberField Module ArithmeticCore.V.QuotientClosure ArithmeticCore.V.QuotientClosure.FiniteSIntegralMatrixCosets ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)
private theorem exists_congruent_log_house_le (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      logHouse y ≤ integerLogHeight m + (2 * (d : ℝ) * (importedPrimitiveElementConstant d : ℝ) + d) * onePlusLogAbsDiscriminant F := by
  have additionLawsExistIff := period_height_bounds
  obtain ⟨θ, f, Δ, co, hT⟩ := exists_integral_generator_data F d hd
  have hD : 1 ≤ onePlusLogAbsDiscriminant F := one_le_lD2 additionLawsExistIff
  have hK : logHouse θ ≤ (importedPrimitiveElementConstant d : ℝ) * onePlusLogAbsDiscriminant F := hT.hθ
  have hΔ : integerLogHeight Δ ≤ (importedPrimitiveElementConstant d : ℝ) * onePlusLogAbsDiscriminant F := hT.discHeight3
  have hmAux4 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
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
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have hDiscNeZero : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := logHouse_le_mul_add_of_ne_zero additionLawsExistIff y hDiscNeZero
  rw [hd, logHouse_intCast additionLawsExistIff] at h1
  have hPointwise : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logHouse ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ integerLogHeight Δ + integerLogHeight m + d * logHouse θ := by
    intro a _
    have r1 := log_house_zsmul_le additionLawsExistIff (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : integerLogHeight (co x a % (Δ * m)) ≤ integerLogHeight (Δ * m) := by
      apply integer_log_height_mono
      have hn := Int.emod_nonneg (co x a) hmAux4
      have hl := Int.emod_lt (co x a) hmAux4
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have hImageEq2 := logHeight_mul_le2 Δ m
    have evalFour := log_house_pow_le5 additionLawsExistIff θ a
    have hRAux2 : (a : ℝ) * logHouse θ ≤ d * logHouse θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (logHouse_nonneg2 additionLawsExistIff θ)
    linarith
  have hB : 0 ≤ integerLogHeight Δ + integerLogHeight m + d * logHouse θ := by
    have := integerLogHeight_nonneg Δ; have := integerLogHeight_nonneg m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (logHouse_nonneg2 additionLawsExistIff θ)
    linarith
  have h2 := log_house_sum_le_add_card additionLawsExistIff Finset.univ _ hB hPointwise
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hBasicBound : ((d : ℝ) - 1) * integerLogHeight Δ ≤ d * integerLogHeight Δ := by nlinarith [integerLogHeight_nonneg Δ]
  have hdAux2 : (d : ℝ) * integerLogHeight Δ ≤ d * ((importedPrimitiveElementConstant d : ℝ) * onePlusLogAbsDiscriminant F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hFinrank3 : (d : ℝ) * logHouse θ ≤ d * ((importedPrimitiveElementConstant d : ℝ) * onePlusLogAbsDiscriminant F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hDLeDMul : (d : ℝ) ≤ d * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem short_relation_factor_le_quartic (d k : ℕ) :
    ((d : ℝ) + 1) * (importedPrimitiveElementConstant d : ℝ) + 2 * d + (k * d : ℕ) + 2 + d * (importedPrimitiveElementConstant d : ℝ) + 3 * (k * d : ℕ) +
      2 * d + max (2 * (d : ℝ) * (importedPrimitiveElementConstant d : ℝ) + d) 0 + 3 ≤ 81 * (((d + k : ℕ) : ℝ) + 1) ^ 4 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_left (by positivity)]
  simp only [importedPrimitiveElementConstant]
  push_cast
  have h1 : ((d : ℝ) + 1) ^ 4 + 4 * ((d : ℝ) + 1) ^ 3 * k ≤ ((d : ℝ) + k + 1) ^ 4 := by
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, mul_nonneg hd hk,
      mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 2) (pow_nonneg hk 2),
      mul_nonneg hd (pow_nonneg hk 2), mul_nonneg hd (pow_nonneg hk 3)]
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, mul_nonneg hd hk,
    mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 3) hk]

private theorem exists_short_relations_of_lattice_independence (indep : UniformSelection.Core.latticeIndependence) (d : ℕ)
    (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ, C ≤ 81 * (((d + card μ : ℕ) : ℝ) + 1) ^ 4 ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
    0 ≤ L → (∀ i, logHouse (y i) ≤ Y) → L + Y + C * onePlusLogAbsDiscriminant F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧
        ∀ b i, logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * onePlusLogAbsDiscriminant F ∧
          logHouse (t b) ≤ 2 * Real.log w ∧ logHouse (v b i) ≤ 2 * Real.log w := by
  classical
  have additionLawsExistIff := period_height_bounds
  set CoordStepRel : ℝ := 2 * (d : ℝ) * (importedPrimitiveElementConstant d : ℝ) + d with hRawConstantDef
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (importedPrimitiveElementConstant d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with hOneLe2
  set nonnegCoeff : ℝ := max CoordStepRel 0 with hC2Def
  refine ⟨C1 + d * K + 3 * M + 2 * d + nonnegCoeff + 3, ?_, ?_⟩
  · have hMk : M = card μ * d := by rw [hM, Fintype.card_prod, Fintype.card_fin]
    rw [hOneLe2, hMk]
    exact short_relation_factor_le_quartic d (card            μ)
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + nonnegCoeff + 3 with hC
  set D : ℝ := onePlusLogAbsDiscriminant F with hDDef
  have hD : 1 ≤ D := one_le_lD2 additionLawsExistIff
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hDCastNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCoeffNonneg : 0 ≤ nonnegCoeff := le_max_right _ _
  have hLeNonnegCoeff : CoordStepRel ≤ nonnegCoeff := le_max_left _ _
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
  have hCoeffMulDLe : CoordStepRel * D ≤ nonnegCoeff * D := mul_le_mul_of_nonneg_right hLeNonnegCoeff (by linarith)
  have hCoeffMulDNonneg : 0 ≤ nonnegCoeff * D := mul_nonneg hCoeffNonneg (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hYNonneg : 0 ≤ Y := (logHouse_nonneg2 additionLawsExistIff (y i0)).trans (hY i0)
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
    have := logHouse_intCast additionLawsExistIff (F := F) (w : ℤ)
    rwa [Int.cast_natCast, integer_log_height_nat_cast_of_pos2 hw1] at this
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
        · rw [ite_eq_right hEq22, zero_mul, zero_add, mul_zero, log_house_zero additionLawsExistIff]
          linarith
      · rw [log_house_zero additionLawsExistIff]
        linarith
      · by_cases hEq22 : b = i
        · rw [ite_eq_left hEq22, log_house_one5 additionLawsExistIff]
          linarith
        · rw [ite_eq_right hEq22, log_house_zero additionLawsExistIff]
          linarith
  have hB1 : 1 ≤ B := hBPos
  have hOneLeBReal : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBLeExp : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have hExpLtBAddOne : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have hLogBUpper : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr hBLeExp
  obtain ⟨θ, f, Δ, co, hT⟩ := exists_integral_generator_data F d hd
  have hθ : logHouse θ ≤ K * D := hT.hθ
  have hTheta := logHouse_nonneg2 additionLawsExistIff θ
  have hind := BezoutDenominator.powers_independent_rat_of_int d θ hT.indep
  have hUpper : Real.log B + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize :
      (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 hBLeExp (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := hExpLogW
  have hRelationBound := comap_congruence_lattice_is_box_dense additionLawsExistIff hT y w B hB1 hY hsize hUpper hrel
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (congruenceLattice y w).comap (powerBasisSum (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, mem_congruence_lattice_iff]
    refine ⟨0, powerBasisSum θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, power_basis_sum_apply, power_basis_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, hvMem, hDetAux4, hvAlgOfSize⟩ :=
    indep (μ × Fin d) ((congruenceLattice y w).comap (powerBasisSum (d := d) θ)) w B
    (by omega) (by omega) hU hRelationBound
  rw [← hM] at hvAlgOfSize
  obtain ⟨e, he⟩ := exists_nonzero_det_power_basis_sum hind hd v hDetAux4
  have hExistsCoeffs : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F,
      ∀ i, t * y i + (w : 𝓞 F) * u i = powerBasisSum θ (v (e k)) i := by
    intro k
    have := hvMem (e k)
    rwa [AddSubgroup.mem_comap, mem_congruence_lattice_iff] at this
  choose P U hP using hExistsCoeffs
  have hres : ∀ k : μ, ∃ t : 𝓞 F,
      ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ logHouse t ≤ integerLogHeight (w : ℤ) + CoordStepRel * D :=
    fun k => exists_congruent_log_house_le d F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T hTSpec3 hTProp5 using hres
  choose Q hQ using hTSpec3
  have hentry : ∀ k i,
      T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = powerBasisSum θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have hVAbsBound : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (hvAlgOfSize (e k) p).trans ?_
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
  have hCoordLogBound : ∀ k i, logHouse (powerBasisSum θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have hExponentNonneg : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := log_house_power_basis_sum_le additionLawsExistIff θ (v (e k)) i hExponentNonneg (fun a => hVAbsBound k (i, a))
    have h2 : (d : ℝ) * logHouse θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ hDCastNonneg
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have hMatrixEq : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => powerBasisSum θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [hMatrixEq]
    exact he
  · intro k i
    have hLogHouseT : logHouse (T k) ≤ Real.log w + CoordStepRel * D := by
      have := hTProp5 k
      rwa [integer_log_height_nat_cast_of_pos2 hw1] at this
    have hLogHouseTY : logHouse (T k * y i) ≤ Real.log w + CoordStepRel * D + Y := by
      linarith [log_house_mul_le7 additionLawsExistIff (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := hCoordLogBound k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := logHouse_le_mul2 additionLawsExistIff hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = powerBasisSum θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := log_house_add_le3 additionLawsExistIff (powerBasisSum θ (v (e k)) i) (-(T k * y i))
      rw [log_house_neg3 additionLawsExistIff] at h1
      have h2 := hCoordLogBound k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (logHouse (powerBasisSum θ (v (e k)) i)) (logHouse (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + CoordStepRel * D + Y) := max_le_max h2 hLogHouseTY
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + CoordStepRel * D + Y) + 1 ≤
          2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + CoordStepRel * D + Y) with
          ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

private theorem le_iterate_of_le_self_map2 {G : ℕ → ℕ} (hG : ∀ x, x ≤ G x) (j x : ℕ) : x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hG _)

private theorem scaled_quartic_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (n : ℕ) :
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
    exact le_iterate_of_le_self_map2 hLeG 8 _
  have h4 : 81 * (n + 1) ^ 4 ≤ (n + 2) ^ 4 * 2 ^ 96 := by
    have : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
    calc 81 * (n + 1) ^ 4 ≤ 2 ^ 96 * (n + 2) ^ 4 := Nat.mul_le_mul (by norm_num) this
      _ = (n + 2) ^ 4 * 2 ^ 96 := by ring
  exact h4.trans ((hScaledFourthLeG n).trans (h3.trans (h.2 n)))

theorem ArithmeticBoundInputs.short_relation_bound_after_forward_step : holdsAfterForwardStep smallIndependentRowsBound := by
  intro a G G' h d μ _ _
  obtain ⟨C, hC, hP⟩ :=
    exists_short_relations_of_lattice_independence (UniformSelection.Assembly4.box_lattice_existence UniformSelection.Assembly4.lattice_point_exists) d μ
  exact ⟨C, hC.trans (by exact_mod_cast scaled_quartic_le_forward_growth h _), hP⟩

end ArithmeticCore.V.FourPointHypotheses
