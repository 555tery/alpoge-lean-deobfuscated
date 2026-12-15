/- Reading edition
Constructs explicit depth-two factor system parameters from the auxiliary degree scale
whenever the exponent satisfies √(2d) ≤ κ and the margin condition holds.
-/

module
public import P.Roth.D.DepthTwoFactorAuxiliaryComponents

@[expose] public section

namespace ArithmeticCore.Roth2

theorem depth_two_parameter_choice : DepthTwoParameterChoice := by
  intro d t hd κ hκ _
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = 2 * auxiliaryDegreeParameter d t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = d + ν + 2 := ⟨_, rfl⟩
  have hNuVal : (ν : ℝ) = 2 * (3 * (d : ℝ) + 4) * ((t : ℝ) + 1) := by
    rw [hν]; simp only [auxiliaryDegreeParameter]; push_cast; ring
  have h13 : 13 ≤ (3 * d + 4) * (t + 1) := by nlinarith [Nat.zero_le (d * t)]
  have hNuGe : 26 ≤ ν := by rw [hν]; simp only [auxiliaryDegreeParameter]; omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_nonneg _
  have hSqrtLe4 : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt (2 * (d : ℝ)) ≤ 2 * d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1⌉₊ := ⟨_, rfl⟩
  have hEBound : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 ≤ E := by rw [hE]; exact Nat.le_ceil _
  have hTwoLeE : (E : ℝ) < Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 + 1 :=
    by rw [hE]; exact Nat.ceil_lt_add_one (by positivity)
  have hEThree : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) ≤ 2 * d * ((ν : ℝ) + 1 / 2) :=
    mul_le_mul_of_nonneg_right hs2 (by positivity)
  have hEBound3 : E ≤ 2 * d * (ν + 1) + 2 := by
    have : (E : ℝ) ≤ ((2 * d * (ν + 1) + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hAuxBound3 : 3 ≤ A := by omega
  have hAConditions : d + 2 ≤ A := by omega
  have hEA : 2 * d * (ν + 1) + 2 ≤ 2 * A ^ 2 := by rw [hA]; nlinarith
  have hVal23Eq2 : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hA3Le : 3 * A ^ 3 ≤ A ^ 4 := by rw [pow_succ A 3, mul_comm 3]; exact Nat.mul_le_mul_left _ hAuxBound3
  have hA4Le : A ^ 4 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hA5Le : A ^ 5 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hKAux4 : A ^ 3 + E ≤ A ^ 8 := by omega
  have hk : truncatedAuxDegreeBound 2 d t = (factorGroupingRadius 2 d t ^ 2 + 1) * (rothIndexBound 2 d t +
      A ^ 8 + 1) + 2 * factorGroupingRadius 2 d t ^ 2 + 7 := by
    subst hA; subst hν; rfl
  have hPowEight : A ^ 8 + 1 ≤ truncatedAuxDegreeBound 2 d t := by
    have : rothIndexBound 2 d t + A ^ 8 + 1 ≤ (factorGroupingRadius 2 d t ^ 2 + 1) * (rothIndexBound 2 d t + A ^ 8 + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hStepAux : (factorGroupingRadius 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ truncatedAuxDegreeBound 2 d t := by
    have : (factorGroupingRadius 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ (factorGroupingRadius 2 d t ^ 2 + 1) *
        (rothIndexBound 2 d t + A ^ 8 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hParamLe3 : 2 * factorGroupingRadius 2 d t ^ 2 + 7 ≤ truncatedAuxDegreeBound 2 d t := by omega
  have hEightLt : 8 * d * (d + 1) ≤ A ^ 3 := by
    have h1 : 8 * d * (d + 1) ≤ A * A * A :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rw [pow_succ, pow_two]; exact h1
  have hCardLog : 4 * (d + 2) ≤ A ^ 3 := by
    have : 4 * (d + 2) ≤ A * A := Nat.mul_le_mul (by omega) hAConditions
    rw [← pow_two] at this; omega
  have hDegreeAux6 : d * (ν - 1) ≤ A ^ 3 := by
    have : d * (ν - 1) ≤ A * A := Nat.mul_le_mul (by omega) (by omega)
    rw [← pow_two] at this; omega
  have hr : factorGroupingRadius 2 d t = 2 * 2 * (d + 1) * (t + 1) := rfl
  have hR5 : 2 ≤ factorGroupingRadius 2 d t := by rw [hr]; nlinarith [Nat.zero_le (d * t)]
  have hkReal : (0 : ℝ) < (truncatedAuxDegreeBound 2 d t : ℝ) := by exact_mod_cast (show 0 < truncatedAuxDegreeBound 2 d t by omega)
  have hPowSplit : 4 * ((d : ℝ) + 2) / (truncatedAuxDegreeBound 2 d t : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 4 * (d + 2) ≤ truncatedAuxDegreeBound 2 d t by omega)) hkReal.le
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hDLe11 : 6 * (d : ℝ) + 6 ≤ 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) := by
    have e1 : 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) = 2 * (3 * (d : ℝ) + 4) - 2 / ((t : ℝ) + 1) := by
      rw [hNuVal]; field_simp <;> ring
    have e2 : 2 / ((t : ℝ) + 1) ≤ 2 := div_le_self (by norm_num) (by have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith)
    rw [e1]; linarith
  have hNuSq : (0 : ℝ) ≤ (ν : ℝ) - 2 := by
    have : (26 : ℝ) ≤ ν := by exact_mod_cast hNuGe
    linarith
  have hκν : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) - 2) ≤ κ * ((ν : ℝ) - 2) :=
    mul_le_mul_of_nonneg_right hκ hNuSq
  have hGapLe : (E : ℝ) + 3 + 4 * ((d : ℝ) + 2) / (truncatedAuxDegreeBound 2 d t : ℝ) ≤
      (κ + 1 / ((t : ℝ) + 1)) * ((ν : ℝ) - 2) := by
    linarith
  have hComparison35 : 2 * (2 : ℝ) * ((d : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) * (factorGroupingRadius 2 d t : ℝ) := by
    have key : ∀ X : ℝ, X ≤ 1 / ((t : ℝ) + 1) * (X * ((t : ℝ) + 1)) := fun X => by
      rw [mul_comm X, ← mul_assoc, one_div_mul_cancel hT.ne', one_mul]
    have h4 := key (4 * ((d : ℝ) + 1))
    rw [hr]; push_cast; linarith
  refine ⟨1, E, ν, ?_, by omega, ?_, le_trans hEightLt (by omega), hEBound⟩
  swap
  · rw [← hA]; omega
  rw [← hA]
  unfold factorParameterConditions
  refine ⟨le_rfl, by omega, by omega, by norm_num, by omega, by omega, by omega, by omega, hParamLe3, hStepAux,
    le_trans hDegreeAux6 (by omega),
    hR5, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast hComparison35
  · have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
    linarith
  · exact_mod_cast hGapLe

end ArithmeticCore.Roth2
