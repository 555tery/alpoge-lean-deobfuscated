/- Reading edition
Combines explicit parameter bounds, auxiliary polynomial existence and elimination to
obtain the levelwise conclusion, using the constant polynomial one for levels below three.
-/

import P.AuxiliaryPolynomials.W.WittPolynomialCertificateChainPart2

open MvPolynomial
noncomputable section
namespace ArithmeticCore.AuxiliaryPolynomials
open AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem vanishingConditions_mono {P : CoordPolynomial K (constantDepth 2 (m + 1))} {v : Fin 3} {e : ℕ} {g g' : ℝ}
    (hP : P ∈ vanishingConditions p K m v e g) (hg : g' ≤ g) : P ∈ vanishingConditions p K m v e g' := by
  refine mem_vanishingConditions_iff.2 fun I => ?_
  have h1 := mem_vanishingConditions_iff.1 hP I
  rw [supportLowerBound, mem_restrictSupport_iff] at h1 ⊢
  intro a ha
  have h2 := h1 ha
  simp only [Set.mem_ofPred_eq] at h2 ⊢
  linarith

private theorem mem_vanishing_of_nonpos (P : CoordPolynomial K (constantDepth 2 (m + 1))) {v : Fin 3} {e : ℕ} {g : ℝ} (hg : g ≤ 0) :
    P ∈ vanishingConditions p K m v e g := by
  refine mem_vanishingConditions_iff.2 fun I => ?_
  rw [supportLowerBound, mem_restrictSupport_iff]
  intro a _
  have h0 : 0 ≤ ((e : ℝ) + m + 1) * indexWeight p 1 I :=
    mul_nonneg (by positivity) (indexWeight_nonneg (fun _ => zero_le_one) I)
  have h1 : 0 ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m := by positivity
  simp only [Set.mem_ofPred_eq]
  linarith

private theorem one_mem_weight_at_most_of_nonneg {ω : Fin 2 → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 :
    CoordPolynomial K (constantDepth 2 (m + 1))) ∈ weightAtMost p _ K ω γ := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simpa [indexWeight] using hγ

private theorem bounded_conclusion_of_level_lt_three {l : ℕ} (hl : l < 3) (k : ℕ) :
    HeightElimination.LocalCertificate 4 l k (certificateDegreeAtLevel l) := by
  intro p _ K _ _ _ r _ _
  refine ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, Nat.zero_le _, ?_⟩
  rw [map_one]
  refine Submodule.subset_span ⟨1, mem_auxiliary_space_iff.2 ⟨fun i => one_mem_weight_at_most_of_nonneg (by positivity), fun v e he _ =>
    mem_vanishing_of_nonpos _ ?_⟩, 1, one_mem_weight_at_most_of_nonneg (by simp), (mul_one 1).symm⟩
  have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hl
  have hOneLeE4 : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hOneLeE4) (sub_nonneg.2 hl')]

theorem eliminationToCertificates : certificateReduction := by
  intro hBase aux elim l
  by_cases hl : l < 3
  · exact bounded_conclusion_of_level_lt_three hl _
  obtain ⟨h, rfl⟩ : ∃ h, l = h + 3 := ⟨l - 3, by omega⟩
  have hcd : certificateDepth (h + 3) = 2 ^ h := by simp [certificateDepth]
  intro p _ K _ _ _ r hr hκ
  unfold certificateDegreeAtLevel at hκ
  rw [hcd] at hκ ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (2 ^ h + 1) ^ 2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hFiveLeT : 5 ≤ t := by rw [ht]; nlinarith
  have hApply := hBase h t hFiveLeT
  have hT : (0 : ℝ) < 4 * t / Real.log 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  obtain ⟨P, hP0, hPN, hPdeg, hMatEq⟩ := aux p K (2 ^ h) _ _ _ _ hT hm1 (by omega) hApply
  have hN : 8 * t * (h + 3) + 17 * t = ambientDegree (h + 3) := by
    rw [ambientDegree, hcd, ht]; ring
  rw [hN] at hPN
  obtain ⟨f, δ, hfNeZero2, hf, hδ, hI⟩ := elim p K 2 (2 ^ h) (ambientDegree (h + 3)) P _
    (Nat.succ_le_of_lt (by unfold ambientDegree; positivity)) hκ hP0 hPN le_rfl
  refine ⟨f, δ, hfNeZero2, hf, hδ, Submodule.span_mono ?_ (mem_span_derivative_products hPN (homogeneous_lift_exactWeight
      (fun _ => Nat.succ_pos _) hf) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, mem_auxiliary_space_iff.2 ⟨fun j => ?_, fun v e he hIndexCondition => ?_⟩, A, hA, rfl⟩
  · have h1 := deriv_mem_weightedDegLe I (hPdeg j)
    have h0 : 0 ≤ indexWeight p (indicatorWeight2 {j}) I :=
        indexWeight_nonneg (fun l => by unfold indicatorWeight2; split_ifs <;> norm_num) I
    refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h1 a ha).trans ?_
    have hsub : ((8 * t * (h + 3) + 17 * t : ℕ) : ℝ) - ((4 * t * (h + 3) : ℕ) : ℝ) - (t : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * (((h + 3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) := by
      subst ht; push_cast; ring
    linarith
  · have hp : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (hIndexCondition.trans_lt hr)
    refine vanishingConditions_mono (derivative_vanishingConditions (hMatEq v e hp) I) ?_
    have hD : ((4 * t * (h + 3) : ℕ) : ℝ) = ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * ((h + 3 : ℕ) : ℝ) := by
      subst ht; push_cast; ring
    have hTNegEight : ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) = 8 * (((2 ^ h : ℕ) : ℝ) + 1) ^ 2 := by push_cast; ring
    have hx : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hm1
    have hIndexWeightNonneg : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
    have hd : indexWeight p 1 I ≤ 4 * ((2 ^ h : ℕ) : ℝ) + 3 := by
      have h2 := hIc
      push_cast at h2 ⊢
      linarith
    have hOneLeE4 : (1 : ℝ) ≤ e := by exact_mod_cast he
    rw [hD, hTNegEight]
    set x : ℝ := ((2 ^ h : ℕ) : ℝ)
    have hMulWeightLe : ((e : ℝ) + x + 1) * indexWeight p 1 I ≤ ((e : ℝ) * (x + 2)) * (4 * (x + 1)) :=
      mul_le_mul (by nlinarith) (by linarith) hIndexWeightNonneg (by positivity)
    have hProductNonneg : 0 ≤ (e : ℝ) * ((x + 1) * (7 * x + 6)) := by positivity
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
    linarith

end ArithmeticCore.AuxiliaryPolynomials
