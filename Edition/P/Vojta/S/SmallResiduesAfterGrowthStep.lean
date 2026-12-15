/- Reading edition
Constructs representatives modulo nonzero integers with controlled logarithmic house and
absorbs the discriminant coefficient into the next growth function.
-/

import P.Vojta.W.WittIdentityAndHeightTransferHypotheses
import P.Vojta.N.NumberFieldLogHouseEstimates
import P.Vojta.L.LogHouseAndIdealElementBounds

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open NumberField Module ArithmeticCore.V.QuotientClosure ArithmeticCore.V.QuotientClosure.FiniteSIntegralMatrixCosets
    ArithmeticCore.V.Vojta.TransferCertificate
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

private theorem le_growth7 {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))

private theorem le_iterate_growth2 {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_growth7 hG _)

private theorem scaled_quartic_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact le_iterate_growth2 hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))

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

theorem ArithmeticBoundInputs.reduced_representative_after_forward_step : holdsAfterForwardStep ReducedRepresentativeLogHouseBound := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := exists_congruent_log_house_le _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ onePlusLogAbsDiscriminant F := zero_le_one.trans (one_le_lD2 period_height_bounds)
  have h1 := primitive_element_factor_le_quartic (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast scaled_quartic_le_forward_growth h (finrank ℚ F)
  gcongr
  exact h1.trans h2

end ArithmeticCore.V.FourPointHypotheses
