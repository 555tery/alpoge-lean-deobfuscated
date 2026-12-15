/- Reading edition
Bounds the total degrees and coefficient logarithmic houses of the five graph equations
using injective variable renaming and explicit monomial expansions.
-/

import P.NumberFields.W.WittGraphRadicalBoundParameters
import P.Arithmetic.S.StageEstimatesAndWittFormSplitting

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open AuxiliaryTheory MvPolynomial NumberField ArithmeticCore.HeightElimination
open ArithmeticCore.SquarefreeHomogeneousForm.RelationCoeffLogHouseBound (log_house_mul_le9 log_house_neg4 log_house_one8 log_house_zero log_house_pow_le7)
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

namespace GraphWittFamilyBounds

section Degree
variable {R : Type} [CommRing R]

abbrev binaryVariableEmbedding (r : ℕ) : Fin 2 → witnessIndex r := ![.inl 0, .inl 1]

theorem prod_inr_X_pow_is_homogeneous (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (witnessIndex r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem totalDegree_X_mul_X_le_two2 {σ : Type} (x y : σ) :
    (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

theorem graph_witt_total_degree_le {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (auxiliaryPolynomialSystem r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (binaryVariableEmbedding r) G).totalDegree ≤ q :=
      (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := SquarefreeHomogeneousForm.DependenceBound.sum_log_groups_mul_ex_le hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have hSuccLeFourthPowSucc : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [auxiliaryPolynomialSystem, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (binaryVariableEmbedding r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (witnessIndex r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [auxiliaryPolynomialSystem, Matrix.cons_val_one]
    have hC : (C n₀ * rename (binaryVariableEmbedding r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) :
        MvPolynomial (witnessIndex r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((prod_inr_X_pow_is_homogeneous r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [auxiliaryPolynomialSystem, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (totalDegree_X_mul_X_le_two2 _ _).trans (by omega)
    · exact (totalDegree_X_mul_X_le_two2 _ _).trans (by omega)
  · simp only [auxiliaryPolynomialSystem, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (witnessIndex r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) :
        MvPolynomial (witnessIndex r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (prod_inr_X_pow_is_homogeneous r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [auxiliaryPolynomialSystem, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (totalDegree_X_mul_X_le_two2 _ _).trans (by omega)
    · exact (totalDegree_X_mul_X_le_two2 _ _).trans (by omega)

end Degree

section RingSection
variable {R : Type} [CommRing R] {r : ℕ}

theorem binary_variable_embedding_injective : Function.Injective (binaryVariableEmbedding r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem coeff_rename_eq_zero_or_coeff (G : MvPolynomial (Fin 2) R) (c : witnessIndex r →₀ ℕ) :
    (rename (binaryVariableEmbedding r) G).coeff c = 0 ∨ ∃ u, (rename (binaryVariableEmbedding r) G).coeff c =
        G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (binaryVariableEmbedding r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ binary_variable_embedding_injective G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem coeff_rename_eq_zero_of_outside (G : MvPolynomial (Fin 2) R) (c : witnessIndex r →₀ ℕ)
    (x : witnessIndex r)
    (hx : x ∉ Set.range (binaryVariableEmbedding r)) (hc : c x ≠ 0) :
        (rename (binaryVariableEmbedding r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem inl_not_mem_binary_range {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : witnessIndex r) ∉ Set.range (binaryVariableEmbedding r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all

theorem X_eq_single_monomial {σ : Type} (x : σ) : (X x : MvPolynomial σ R) =
    monomial (Finsupp.single x 1) 1 := rfl

theorem prod_X_pow_eq_monomial4 {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) =
        monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end RingSection

section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem log_house_scaled_rename_sub_monomial (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, logHouse (G.coeff c) ≤ o) (α : 𝓞 F) (m : witnessIndex r →₀ ℕ) (x : witnessIndex r)
    (hx : x ∉ Set.range (binaryVariableEmbedding r)) (hm : m x ≠ 0) (c : witnessIndex r →₀ ℕ) :
    logHouse ((C α * rename (binaryVariableEmbedding r) G - monomial m 1).coeff c) ≤ logHouse α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [coeff_rename_eq_zero_of_outside G m x hx hm, mul_zero, zero_sub, log_house_neg4, log_house_one8]
    linarith [logHouse_nonneg2 α]
  · rw [sub_zero]
    refine (log_house_mul_le9 _ _).trans (add_le_add le_rfl ?_)
    rcases coeff_rename_eq_zero_or_coeff G c with h | ⟨u, h⟩
    · rw [h, log_house_zero]
      exact ho
    · rw [h]
      exact hG u

theorem log_house_monomial_sub_monomial (m₁ m₂ c : witnessIndex r →₀ ℕ) :
    logHouse ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (witnessIndex r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [log_house_one8, log_house_zero, log_house_neg4]

theorem log_house_two_monomials_sub_const {m₁ m₂ : witnessIndex r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : witnessIndex r →₀ ℕ) :
    logHouse ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (witnessIndex r) (𝓞 F)).coeff c) ≤
             logHouse k := by
  have hk := logHouse_nonneg2 k
  have hAdd2 (p p' : MvPolynomial (witnessIndex r) (𝓞 F)) : (p + p').coeff c =
      p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, hAdd2, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [log_house_one8, log_house_zero, log_house_neg4]

theorem log_house_two_products_sub_const {x y z w : witnessIndex r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F)
    (c : witnessIndex r →₀ ℕ) :
    logHouse ((X x * X y + X z * X w - C k : MvPolynomial (witnessIndex r) (𝓞 F)).coeff c) ≤ logHouse k := by
  simp only [X_eq_single_monomial, monomial_mul_monomial, one_mul]
  refine log_house_two_monomials_sub_const (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this

end Coeff

end GraphWittFamilyBounds

open GraphWittFamilyBounds in
theorem graph_witt_family_bounds : GraphWittFamilyBounds := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨graph_witt_total_degree_le hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : logHouse s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [logHouse_nonneg2 s₀]
  have hsr : logHouse (s₀ ^ r) ≤ o := (log_house_pow_le7 s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [auxiliaryPolynomialSystem, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : witnessIndex r)), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    refine (log_house_scaled_rename_sub_monomial G ho hG' _ _ (Sum.inl 3)
        (inl_not_mem_binary_range (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [auxiliaryPolynomialSystem, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [prod_X_pow_eq_monomial4, ← pow_one (X (Sum.inl 6 : witnessIndex r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (log_house_scaled_rename_sub_monomial G ho hG' _ _ (Sum.inl 6)
        (inl_not_mem_binary_range (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [auxiliaryPolynomialSystem, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (log_house_two_products_sub_const (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [auxiliaryPolynomialSystem, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [prod_X_pow_eq_monomial4, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        X_eq_single_monomial]
    exact (log_house_monomial_sub_monomial _ _ c).trans (by linarith)
  · simp only [auxiliaryPolynomialSystem, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (log_house_two_products_sub_const (by simp) (by simp) M c).trans ?_
    linarith

end ArithmeticCore.NumberFields.CoordDual
