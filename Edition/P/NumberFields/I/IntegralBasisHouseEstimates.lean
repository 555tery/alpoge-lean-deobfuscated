/- Reading edition
Proves nonnegativity of a log root discriminant constant and elementary bounds on
logarithmic house and binary ceiling powers. Uses them to derive a consequence for reduced
integral bases of number fields.
-/

import P.NumberFields.P.ProofStepStatementRegistry

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open NumberField Module ArithmeticCore.HeightElimination

variable {F : Type} [Field F] [NumberField F]

private theorem log_root_discriminant_nonneg3 : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem log_degree_sq_le_error_constant : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ degreeErrorConstant F := by
  have := log_root_discriminant_nonneg3 (F := F)
  unfold degreeErrorConstant
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem degree_error_constant_nonneg : 0 ≤ degreeErrorConstant F :=
  le_trans (by positivity) (log_degree_sq_le_error_constant (F := F))

private theorem two_pow_clog_succ_le_four_mul (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem exists_option_embedding_of_le_pow {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem log_house_one9 : logHouse (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [logHouse, h]

private theorem log_house_zero3 : logHouse (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [logHouse, h]

private theorem house_le_exp_log_house (x : 𝓞 F) : house (x : F) ≤ Real.exp (logHouse x) := by
  rw [logHouse, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem log_house_basis_le_error_constant {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : IntegralBasisBounds F ω)
    (j : Fin (finrank ℚ F)) : logHouse (ω j) ≤ degreeErrorConstant F := by
  have hS : 1 ≤ integralBasisConstant F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp log_root_discriminant_nonneg3
  calc logHouse (ω j) ≤ Real.log (integralBasisConstant F * Real.exp (logRootDiscriminant F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.house_le_of_places j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, integralBasisConstant, Real.log_exp]
    _ ≤ degreeErrorConstant F := by
        unfold degreeErrorConstant
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem integral_basis_consequence : integralBasisConsequenceStep := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have hFinrankPos : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := exists_option_embedding_of_le_pow (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), two_pow_clog_succ_le_four_mul _ hFinrankPos, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact log_house_one9.trans_le degree_error_constant_nonneg
      | some j => exact log_house_basis_le_error_constant hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, log_house_zero3]
      exact degree_error_constant_nonneg
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (degreeErrorConstant F + logHouse x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : integralBasisConstant F ≤ Real.exp (degreeErrorConstant F) :=
            Real.exp_le_exp.2 log_degree_sq_le_error_constant
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ integralBasisConstant F * house (x : F) := hω.repr_le_house x j
            _ ≤ Real.exp (degreeErrorConstant F) * Real.exp (logHouse x) :=
              mul_le_mul hS (house_le_exp_log_house x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (degreeErrorConstant F + logHouse x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
