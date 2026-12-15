/- Reading edition
Establishes growth comparisons and reciprocal bounds for scaled minima, then combines them
with denominator and level estimates to derive the stated arithmetic bounds.
-/

import P.Arithmetic.P.ProjectiveHeightEstimateReductions
import P.NumberFields.Q.QuotientHeightStepProof
import P.Arithmetic.D.DegreeOnePeriodHeightReduction

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open Fintype (card)

private theorem add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem cube_add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem scaled_growth_add_one_le_next {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := add_two_le_growth hS.1 y
  have hIdLe : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (add_two_le_growth hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (cube_add_two_le_growth hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le hIdLe 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem growth_le_next {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') (y : ℕ) : G y ≤ G' y := by
  have h := scaled_growth_add_one_le_next hS y
  nlinarith

private theorem quadratic_base_le_power {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hCubeBound : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have hCubeExpand : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [hCubeExpand]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have hFactorRearrange : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [hFactorRearrange, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem scaled_power_add_one_le_next_power {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (quadratic_base_le_power hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (scaled_growth_add_one_le_next hS y)))

private theorem log_norm_zero (F : Type) [Field F] [NumberField F] : logNorm2 (0 : 𝓞 F) = 0 := by
  simp [logNorm2, ArithmeticCore.integerLogHeight]

theorem growth_step_norm_estimate : UniformAuxiliaryVanishingReduction := by
  intro hGrowthAux a G G' hS hGAux ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with hyDef
  set b := y + k with hbDef2
  set c := 4 * k with hC11
  have hc : 0 < c := by omega
  have hKLeB2 : k ≤ b := by omega
  have hKLeCB : k ≤ c * b := hKLeB2.trans (Nat.le_mul_of_pos_left b hc)
  have hYLeCB : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := scaled_power_add_one_le_next_power hS hk
  set Q : ℕ := (c * b + 2) ^ G y with hQDef3
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M hSmallBound hz hr hg hM hJBound2
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, hLogDegreeSpec⟩ := hGrowthAux F
  have hOneLeLogDeg : 1 ≤ logDegreeDiscScale (G y) F := (hLogDegreeSpec (G y)).1
  have hmono : logDegreeDiscScale (G y) F ≤ logDegreeDiscScale (G' y) F := (hLogDegreeSpec (G y)).2.2 _ (growth_le_next hS y)
  have hScaledLeJ := scale _ hSmallBound
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have hJNonneg : 0 < J := by linarith
  have hOneLeK2 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [hC11]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hJLeCJ : J ≤ c * J := by nlinarith
  have hKLeB : (k : ℝ) ≤ b := by exact_mod_cast hKLeB2
  have hCastMul : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have hPowMulLeCJ : ((c * b + 2 : ℕ) : ℝ) ^ G y * logDegreeDiscScale (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [hQDef3]; push_cast; ring
    rw [e]
    nlinarith
  have hC := hGAux F ι κ n s y (c * b) (c * J) le_rfl hYLeCB hn (by exact_mod_cast hPowMulLeCJ)
  obtain ⟨p, hp, σ, hpM, hkp, hFinalBound⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans hKLeCB, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ logHouse ((r i).coeff a) := ArithmeticCore.HeightElimination.logHouse_nonneg2 _
      have h2 : (Q : ℝ) * logHouse ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans hJLeCJ)
    (fun j hj => by
      obtain ⟨hg1, hgNonneg, hγ⟩ := hg j hj
      refine ⟨hg1.trans hKLeCB, fun h0 => ?_, div_nonneg hgNonneg hcpos.le, ?_⟩
      · rw [h0, log_norm_zero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (logNorm2 (z (u j)) / (c * J)) =
            (g j * (logNorm2 (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [hCastMul]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hKLeB hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hCastMul]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) hJLeCJ hJNonneg.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hpM, lt_of_le_of_lt hKLeCB hkp, fun P hP =>
    hFinalBound P (ArithmeticCore.UniformSelection.Core.null_mono_of_rescale p _ n hKLeCB hcpos _ _ γ _ s hP)⟩

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
  ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize IsLiftData WeightedCopyFamily hasSmallHomogeneousRelation)
open ArithmeticCore.V.Vojta (Bounded2)
open Fintype (card)

namespace DenominatorProductBound

theorem fourth_pow_add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
        (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem four_mul_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := fourth_pow_add_two_le_growth hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem nested_product_le_fourth_pow {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤
    (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end DenominatorProductBound

open DenominatorProductBound ArithmeticCore.V.Vojta.TransferCertificate.LiftingBoundStep in
theorem denominator_product_bound : DenominatorProductBound := by
  intro hL a G G' hStep17 hForward bound slope_one_ingredients γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg
      hden hnum hr
  classical
  have hG := hStep17.1
  have hmono := hG.1
  have hDenDeg : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have hNumDeg : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, htSpec⟩ := hForward n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', hEAddBound, hk'⟩ := htSpec k κ A
  set gShift : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ gShift := by omega
  obtain ⟨ρ, hρ, hRhoSpec⟩ := slope_one_ingredients γ α β σ den num e u n (max k k') A A κ E gShift Q r hσ hn hsize
    (polynomial_bound_mono hden (by omega)) (fun l => polynomial_bound_mono (hnum l) (by omega)) hr
  have h1 := four_mul_le_growth hG g
  have h2 := four_mul_le_growth hG (G g)
  have h3 := four_mul_le_growth hG (G (G g))
  have h4 := four_mul_le_growth hG (G (G (G g)))
  have h5 := four_mul_le_growth hG (G (G (G (G g))))
  have hGrowthFive := four_mul_le_growth hG (G (G (G (G (G g)))))
  have h7 := four_mul_le_growth hG (G (G (G (G (G (G g))))))
  have hMulLe33 := four_mul_le_growth hG (G (G (G (G (G (G (G g)))))))
  have hGrowthEight := four_mul_le_growth hG (G (G (G (G (G (G (G (G g))))))))
  have htLe : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hALe : A ≤ G (G (G g)) := (nested_product_le_fourth_pow (by omega) htLe).trans (fourth_pow_add_two_le_growth hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have hEKLe : E + k' ≤ G (G (G (G (G g)))) := hEAddBound.trans (hmono hsum)
  have hExpLe : gShift ≤ G (G (G (G (G (G g))))) := by omega
  have hGExpLe : G gShift ≤ G' g := by
    refine (hmono hExpLe).trans (le_trans ?_ (hStep17.2 g))
    have hNineIterEq : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hNineIterEq]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G gShift := by positivity
  have hRhoPos : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hGExpLe) hRhoPos.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm hScale
  have hIndexJ : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.transferCost)) hRhoPos.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (HeightElimination.logHouse_nonneg2 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hRhoSpec F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (NumberFields.Constants2.ExplicitInequalities2.quotientHeightStep.integral_presentation_mono hL hP (le_max_left _ _) hGExpLe hIndexJ.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp hpM hSSecond
    exact hasWeightedAuxiliarySubspace_mono2 (hk' p (PrimeCoordinates.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hDenDeg _ _)
          (fun l => hNumDeg l _ _) hSSecond hτ
      (hScale p s (lt_of_le_of_lt (le_max_left _ _) hp) hpM)) (le_max_right _ _)

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open StatementData (ht)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize WeightedCopyFamily hasSmallHomogeneousRelation GridBoundary ExceptionalFamily QuotientRepresentation)
open ArithmeticCore.V.Vojta (Bounded2 QuotientHeightBound)
open ArithmeticCore.V.Vojta.TransferCertificate.QuotientHeightStep (univariateHeightBound polynomial_bound_mono periodRepresentationBound_mono3 ht_eval_quotient_le)
open Fintype (card)

private theorem quadratic_add_two_le_fourth_pow {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem quadratic_le_eight_mul_square (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem nat_cast_le_real_power {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem one_le_power_mul_scaled_min {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (hRhoLeLam : 1 ≤ P ^ E * ρ') (hOneLeGDelta : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have hOneLePow : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have hPowMulLe : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (nat_cast_le_real_power hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hRhoPos15 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hPowNonneg : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ hPowNonneg, mul_min_of_nonneg _ _ hPowNonneg, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right hPowMulLe hRhoPos15.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left hRhoLeLam (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right hPowMulLe hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right hOneLePow (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left hOneLeGDelta hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem assemble_scaled_level_bound : assembleDegreeOneHeightReduction := by
  intro levels conclusion scale denominator a G G' hS hDecomp merge hCombine input hPresent quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn hNormLe13 hK5 hForms hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hDeltaPos : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := quadratic_add_two_le_fourth_pow (s := g + a) (by omega)
  obtain ⟨den, cof, num, hDenProp, hCofProp, hNumProp, hpres⟩ :=
    hCombine γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (periodRepresentationBound_mono3 hcover (by omega))
  obtain ⟨supportSize, hSupportEq⟩ : ∃ supportSize : ℕ, supportSize = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = univariateHeightBound G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, hNProp, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G supportSize + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨depthCeiling, hDepthEq⟩ : ∃ depthCeiling : ℕ, depthCeiling = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have hLevels := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ hNProp)
  rw [← hSupportEq, ← hk', ← hDepthEq] at hLevels
  have hCardMul : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have hMulLe33 := quadratic_le_eight_mul_square (g + a)
  obtain ⟨ρ', hRhoProp, hDecompProp⟩ := hDecomp (Option γ) (GridBoundary (σ ⊕ ν) φ) (ExceptionalFamily ζ φ) (Option σ)
    den num GridBoundary.coordIndex4 (.inr (.inr 0)) n k' e depthCeiling Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (polynomial_bound_mono hDenProp (by omega)) (fun l => polynomial_bound_mono (hNumProp l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have hOneLeRho : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact one_le_power_mul_scaled_min (by linarith [Nat.cast_nonneg (α := ℝ) Q]) hRhoProp hδ hLevels
  have hRhoPos15 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G depthCeiling * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hCardPos : (0 : ℝ) < card γ + 3 := by positivity
  have hNPos : (0 : ℝ) < 4 * N + 1 := by positivity
  have hRhoPos : 0 < ρ := by rw [hρ]; positivity
  have hRhoLeOne : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have hCardRhoLe : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ hCardPos).mp h1
    linarith
  have hNRhoLe : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ hNPos).mp h1
    linarith
  have hCardCLe : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have hTwoLeKDelta : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 hDeltaPos.le]
  refine ⟨ρ, hOneLeRho, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G supportSize) (G depthCeiling) (G' g) N den
    cof num δ C H r ρ ρ' hpres hForms ?_ hN hDecompProp ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) hCardCLe (by omega) hTwoLeKDelta hRhoPos hRhoLeOne hCardRhoLe hNRhoLe⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e supportSize den cof num hn hW hpres (by omega)
      (periodRepresentationBound_mono3 hcover (by omega)) (polynomial_bound_mono hDenProp (by omega))
      (polynomial_bound_mono hCofProp (by omega)) (fun l => polynomial_bound_mono (hNumProp l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ hIndexJ hc ht' hCover
    have hcov := periodRepresentationBound_mono3 hcover (show g ≤ g + a by omega)
    have hJNonneg : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left hJNonneg (by linarith)
    have hCJLe : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this hJNonneg
    rw [hH]
    exact ⟨fun f i => ht_eval_quotient_le quot (hcov.2.2.1 f i) hcov.1 hcard hIndexJ c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hCJLe) (hCover.trans hCJLe),
      fun f => ht_eval_quotient_le quot (hcov.2.2.2 f) hcov.1 hcard hIndexJ c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hCJLe) (hCover.trans hCJLe)⟩

end ArithmeticCore.UniformExplicitBoundsForm

end
