/- Reading edition
Finds algebraic integers congruent to a given one modulo a nonzero integer with log house
bounded by a quartic in the degree times discriminant size, then derives the unit
adjustment bound after a forward step.
-/

import P.Vojta.W.WittIdentityAndHeightTransferHypotheses
import P.Vojta.E.ExplicitUnitAdjustment
import P.Vojta.C.CongruenceLatticeArithmeticReduction
import P.Vojta.L.LogHouseAndIdealElementBounds
import P.Vojta.A.ArithmeticConsequencesOfHouseBounds

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open NumberField Module ArithmeticCore.V.QuotientClosure ArithmeticCore.V.QuotientClosure.FiniteSIntegralMatrixCosets
    ArithmeticCore.V.Vojta.TransferCertificate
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
  have hdLe : (d : ℝ) ≤ d * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem primitive_element_factor_le_quartic (d : ℕ) :
    2 * (d : ℝ) * (importedPrimitiveElementConstant d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 := by
  simp only [importedPrimitiveElementConstant]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem exists_congruent_log_house_le_quartic (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ logHouse y ≤ integerLogHeight m + 81 * ((d : ℝ) + 1) ^ 4 * onePlusLogAbsDiscriminant F := by
  obtain ⟨y, hy, hle⟩ := exists_congruent_log_house_le d F hd x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ onePlusLogAbsDiscriminant F := zero_le_one.trans (one_le_lD2 period_height_bounds)
  gcongr
  exact primitive_element_factor_le_quartic d

private theorem unit_adjustment_factor_le_pow (g : ℕ) : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ (g + 2) ^ 62 := by
  have h1 : 1000 * 81 ^ 5 ≤ 2 ^ 42 := by norm_num
  have h2 : 2 ^ 42 ≤ (g + 2) ^ 42 := Nat.pow_le_pow_left (by omega) 42
  have h3 : (g + 1) ^ 20 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_left (by omega) 20
  calc 1000 * (81 * (g + 1) ^ 4) ^ 5 = (1000 * 81 ^ 5) * (g + 1) ^ 20 := by ring
    _ ≤ (g + 2) ^ 42 * (g + 2) ^ 20 := Nat.mul_le_mul (h1.trans h2) h3
    _ = (g + 2) ^ 62 := by ring

private theorem pow_sixty_two_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) :
    (b + 2) ^ 62 ≤ G' b := by
  obtain ⟨⟨-, hSecond⟩, hRest⟩ := h
  have hIdLe : id ≤ G := fun x =>
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G x := hSecond x
  have h62Le : 62 ≤ (a + 10) ^ 2 :=
    (by norm_num : 62 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc (b + 2) ^ 62 ≤ (a + b + 2) ^ 62 := Nat.pow_le_pow_left (by omega) 62
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h62Le
    _ ≤ G b := hSecond b
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hIdLe 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := hRest b

theorem ArithmeticBoundInputs.unit_adjustment_bound_after_forward_step : holdsAfterForwardStep AuxiliaryLinearCombinationNormBound := by
  intro a G G' hGProp ζ φ _ _ d A g C hg hLast
  have hN : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ G' g :=
    (unit_adjustment_factor_le_pow g).trans (pow_sixty_two_le_forward_growth hGProp g)
  refine ⟨1000 * (81 * (g + 1) ^ 4) ^ 5, hN, ?_⟩
  have hgNonneg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hgLe : (g : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := by
    nlinarith [pow_nonneg hgNonneg 2, pow_nonneg hgNonneg 3, pow_nonneg hgNonneg 4]
  have hle : ∀ x : ℕ, x ≤ g → (x : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := fun x hx =>
    (Nat.cast_le.mpr hx).trans hgLe
  refine exists_bounded_norm_linear_combination period_height_bounds (hIndependent2 period_height_bounds
      exists_ideal_element_place_upper_bound)
    (small_height_existence_of_house_bounds period_height_bounds) d A _ C (81 * ((d : ℝ) + 1) ^ 4) (81 * ((g : ℝ) + 1) ^ 4)
    (exists_congruent_log_house_le_quartic d) ?_ (hle d (by omega)) (hle _ (by omega)) (hle _ (by omega))
    (hle A (by omega)) (hLast.trans hgLe) ?_ ?_
  · have : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · have hdLeG : (d : ℝ) ≤ g := by exact_mod_cast (by omega : d ≤ g)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · push_cast
    exact le_refl _

end ArithmeticCore.V.FourPointHypotheses
