/- Reading edition
Uses injective variable renaming and disjoint monomial supports to bound the logarithmic
houses of all relation coefficients by twice the input bound.
-/

module
public import P.Arithmetic.S.SquarefreeFormHeightAssemblyInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField ArithmeticCore.HeightElimination

namespace RelationCoeffLogHouseBound
variable {F : Type} [Field F] [NumberField F]

theorem logHouse_nonneg2 (x : 𝓞 F) : 0 ≤ logHouse x := Real.log_nonneg (le_max_left _ _)

theorem log_house_mul_le9 (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold logHouse
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem log_house_neg4 (x : 𝓞 F) : logHouse (-x) = logHouse x := by
  unfold logHouse house
  push_cast
  rw [map_neg, norm_neg]

theorem log_house_int_cast3 (n : ℤ) : logHouse (n : 𝓞 F) = integerLogHeight n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold logHouse integerLogHeight
  rw [h, house_intCast, Int.cast_abs]

theorem log_house_one8 : logHouse (1 : 𝓞 F) = 0 := by
  have h := log_house_int_cast3 (F := F) 1
  push_cast at h
  rw [h]
  simp [integerLogHeight]

theorem log_house_zero : logHouse (0 : 𝓞 F) = 0 := by
  have h := log_house_int_cast3 (F := F) 0
  push_cast at h
  rw [h]
  simp [integerLogHeight]

theorem log_house_pow_le7 (x : 𝓞 F) (n : ℕ) : logHouse (x ^ n) ≤ n * logHouse x := by
  induction n with
  | zero => simp [log_house_one8]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [log_house_mul_le9 (x ^ n) x]

theorem integer_log_height_nonneg5 (n : ℤ) : 0 ≤ integerLogHeight n := Real.log_nonneg (le_max_left _ _)

section CoordDual
variable {R : Type} [CommRing R] {r : ℕ}

abbrev binaryVars (r : ℕ) : Fin 2 → Constraint r := ![Constraint.denominatorVar, Constraint.numeratorVar]

theorem binaryVars_injective : Function.Injective (binaryVars r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem homogeneous_eval_eq_rename (G : MvPolynomial (Fin 2) R) : constraintForm R r G = rename (binaryVars r) G := by
  unfold constraintForm
  rw [rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem eval_coeff_zero_or_eq_coeff (G : MvPolynomial (Fin 2) R) (c : Constraint r →₀ ℕ) :
    (constraintForm R r G).coeff c = 0 ∨ ∃ u, (constraintForm R r G).coeff c = G.coeff u := by
  rw [homogeneous_eval_eq_rename]
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (binaryVars r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ binaryVars_injective G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem eval_coeff_zero_of_outside_range (G : MvPolynomial (Fin 2) R) (c : Constraint r →₀ ℕ) (x : Constraint r)
    (hx : x ∉ Set.range (binaryVars r)) (hc : c x ≠ 0) : (constraintForm R r G).coeff c = 0 := by
  rw [homogeneous_eval_eq_rename]
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem core_not_mem_eval_range : (Constraint.normalize_with_positions : Constraint r) ∉ Set.range (binaryVars r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem residual_not_mem_eval_range : (Constraint.combined_hypotheses : Constraint r) ∉ Set.range (binaryVars r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem prod_X_pow_eq_monomial5 {ι : Type} (s : Finset ι) (f : ι → Constraint r) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial (Constraint r) R) = monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end CoordDual

theorem homogeneous_eval_coeff_log_house_le {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, logHouse (G.coeff c) ≤ o) (c : Constraint r →₀ ℕ) : logHouse ((constraintForm (𝓞 F) r G).coeff c) ≤ o := by
  rcases eval_coeff_zero_or_eq_coeff G c with h | ⟨u, h⟩
  · rw [h, log_house_zero]
    exact ho
  · rw [h]
    exact hG u

theorem logHouse_coeff_C_mul_sub_monomial_le {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, logHouse (G.coeff c) ≤ o) (α : 𝓞 F) (m : Constraint r →₀ ℕ) (x : Constraint r)
    (hx : x ∉ Set.range (binaryVars r)) (hm : m x ≠ 0) (c : Constraint r →₀ ℕ) :
    logHouse ((C α * constraintForm (𝓞 F) r G - monomial m 1).coeff c) ≤ logHouse α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [eval_coeff_zero_of_outside_range G m x hx hm, mul_zero, zero_sub, log_house_neg4, log_house_one8]
    linarith [logHouse_nonneg2 α]
  · rw [sub_zero]
    linarith [log_house_mul_le9 α ((constraintForm (𝓞 F) r G).coeff c), homogeneous_eval_coeff_log_house_le G ho hG c]

end RelationCoeffLogHouseBound

open RelationCoeffLogHouseBound in
theorem relation_coeff_log_house_bound : RelationCoeffLogHouseBound := by
  intro F _ _ r K' G s₀ n₀ M o hr ho hG hs hn hM i c
  have hs1 : integerLogHeight s₀ ≤ o := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith [integer_log_height_nonneg5 s₀]
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [constraintPolynomial, Matrix.cons_val_zero]
    rw [← C_pow, X_pow_eq_monomial, ← pow_one (X Constraint.normalize_with_positions), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (logHouse_coeff_C_mul_sub_monomial_le G ho hG _ _ Constraint.normalize_with_positions core_not_mem_eval_range ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · have := log_house_pow_le7 (s₀ : 𝓞 F) r
      rw [log_house_int_cast3] at this
      linarith
  · simp only [constraintPolynomial, Matrix.cons_val_one]
    rw [weightedFactorProduct, prod_X_pow_eq_monomial5, ← pow_one (X Constraint.combined_hypotheses), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (logHouse_coeff_C_mul_sub_monomial_le G ho hG _ _ Constraint.combined_hypotheses residual_not_mem_eval_range ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [log_house_int_cast3]
      linarith
  · simp only [constraintPolynomial, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← pow_one (X Constraint.zeta), ← pow_one (X Constraint.beta), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h2
    · subst h1
      have := congrArg (fun m : Constraint r →₀ ℕ => m Constraint.zeta) h2
      simp at this
    · rw [sub_zero, log_house_one8]
      linarith
    · rw [zero_sub, log_house_neg4, log_house_int_cast3]
      linarith
    · rw [sub_zero, log_house_zero]
      linarith
  · simp only [constraintPolynomial, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [auxMonomialProduct, prod_X_pow_eq_monomial5, ← pow_one (X Constraint.lead), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, log_house_neg4, log_house_one8, log_house_zero] <;> linarith
  · simp only [constraintPolynomial, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    have hCoeffAdd (p q : MvPolynomial (Constraint r) (𝓞 F)) : (p + q).coeff c = p.coeff c + q.coeff c := by simp
    rw [← pow_one (X Constraint.bezoutFirst), ← pow_one (X Constraint.denominatorVar), ← pow_one (X Constraint.bezoutSecond),
      ← pow_one (X Constraint.numeratorVar), X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, coeff_sub, hCoeffAdd, coeff_monomial, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · have := congrArg (fun m : Constraint r →₀ ℕ => m Constraint.bezoutFirst) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : Constraint r →₀ ℕ => m Constraint.bezoutFirst) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : Constraint r →₀ ℕ => m Constraint.bezoutFirst) (h1.trans h4.symm)
      simp at this
    · rw [add_zero, sub_zero, log_house_one8]
      linarith
    · have := congrArg (fun m : Constraint r →₀ ℕ => m Constraint.bezoutSecond) (h5.trans h6.symm)
      simp at this
    · rw [zero_add, sub_zero, log_house_one8]
      linarith
    · rw [add_zero, zero_sub, log_house_neg4, log_house_int_cast3]
      linarith
    · rw [add_zero, sub_zero, log_house_zero]
      linarith

end ArithmeticCore.Gadget
