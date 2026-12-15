/- Reading edition
Combines uniform integer vanishing, parameter existence, and binary growth reductions to
obtain explicit and computable bounds for coprime forms and rational approximation.
-/

import P.Roth.R.RothParameterStatements
import P.ExplicitBounds.C.ComputabilityOfRothParameters
import P.Arithmetic.U.UniformArithmeticVanishingBounds
import P.Roth.W.WeightedRothReductions

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues

theorem binary_degree_bound_lower_bounds (n d t : ℕ) : n ≤ polynomialRothIndexBound n d t ∧
    3 ≤ polynomialRothIndexBound n d t ∧ 4 * (d + 2) ≤ polynomialRothIndexBound n d
    t := by
  unfold polynomialRothIndexBound polynomialHTwoBound
  generalize polynomialCertificateDegreeBound (2 * (n - 1)) (rothBaseParameter n d t) = a
  generalize rothDegreeCorrection n d t = b
  generalize rothBaseParameter n d t = c
  omega

theorem binary_growth_shift_kappa {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (h : CoprimeFormValueLogBound d (κ + β) 0 C F) :
    CoprimeFormValueLogBound d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem binary_growth_mono_beta {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C)
    (hβ : β' ≤ β)
    (h : CoprimeFormValueLogBound d κ β' C F) : CoprimeFormValueLogBound d κ β C F := by
  intro x y hxy hm hH
  have hL := WeightedRothBounds.log_binaryPolyCoeffL1Norm_nonneg F
  have h0 : 0 ≤ Real.log (binaryPointSupNorm x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem binary_growth_of_prime_selection {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PrimeSelectionBound (Fin 3) Unit (Fin 2) n 2 (polynomialRothIndexBound n d t)
          (J₀ n (polynomialRothIndexBound n d t)) (Q n (polynomialRothIndexBound n d t)))
    (hP : RothParametersExistWith polynomialRothIndexBound adm) (hL : SelectionImpliesRestrictedRangeBound) (hS :
        RestrictedRangeImpliesFullBound) :
    CoprimeFormValueLogBoundFamily adm fun n d t => fullRangeConstant
        (logHeightThresholdConstant (J₀ n (polynomialRothIndexBound n d t)) (Q n (polynomialRothIndexBound n d t))
            (polynomialRothIndexBound n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact binary_growth_shift_kappa (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem binary_prime_selection_of_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (n d t : ℕ) (hn : 2 ≤ n) :
    PrimeSelectionBound (Fin 3) Unit (Fin 2) n 2 (polynomialRothIndexBound n d t) (B (polynomialRothIndexBound n d t))
        (B (polynomialRothIndexBound n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (polynomialRothIndexBound n d t)
    (by rw [Fintype.card_fin]; exact (binary_degree_bound_lower_bounds n d t).2.1)
    (by rw [Fintype.card_unit]; have := (binary_degree_bound_lower_bounds n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (binary_degree_bound_lower_bounds n d t).2.1; omega)
    (by omega) (binary_degree_bound_lower_bounds n d t).1 (by have := (binary_degree_bound_lower_bounds n d t).2.1; omega)

theorem coprime_form_bound_of_bound_with {C : ℕ → ℕ → ℕ → ℕ} (h : CoprimeFormValueBoundWithConstant C) :
    EffectiveCoprimeFormValueBound := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ hKappaBound F hF =>
    binary_growth_mono_beta (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem roth_bound_of_bound_seq {C : ℕ → ℕ → ℕ} (h : RothTypeApproximationWithConstant C) : EffectiveRothTypeApproximation := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
      (h d t hd f hf hirr α hα x y hy hY)

theorem coprime_form_bound_of_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hP :
    RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissible) (hL
    : SelectionImpliesRestrictedRangeBound)
    (hS : RestrictedRangeImpliesFullBound) :
    CoprimeFormValueBoundWithConstant (polynomialRothConstantFromSelection B) :=
  binary_growth_of_prime_selection (J₀ := fun _ k => B k) (Q := fun _ k => B k)
      (fun n d t hn _ => binary_prime_selection_of_vanishing hB n d t hn)
    hP hL hS

theorem roth_bound_seq_of_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hAuxiliaryEstimate :
    RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissibleChernoff)
    (hL : SelectionImpliesRestrictedRangeBound)
    (hS : RestrictedRangeImpliesFullBound) (hR : ChernoffImpliesRothApproximation) :
        RothTypeApproximationWithConstant (rothConstantFromChernoff (polynomialRothConstantFromSelection B)) :=
  hR _ (binary_growth_of_prime_selection (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => binary_prime_selection_of_vanishing hB n d t hn) hAuxiliaryEstimate hL hS)

theorem computable_roth_bound_of_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (modelInst : Computable B)
    (hc : computableFinalBoundsStatement)
    (hAuxiliaryEstimate : RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissibleChernoff) (hL :
        SelectionImpliesRestrictedRangeBound) (hS : RestrictedRangeImpliesFullBound)
        (hR : ChernoffImpliesRothApproximation) : ComputableRothTypeApproximation :=
  ⟨_, (hc B modelInst).2, roth_bound_seq_of_vanishing hB hAuxiliaryEstimate hL hS hR⟩

theorem computable_form_bound_of_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (modelInst : Computable B)
    (hc : computableFinalBoundsStatement) (hP : RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissible)
    (hL : SelectionImpliesRestrictedRangeBound) (hS : RestrictedRangeImpliesFullBound) : ComputableCoprimeFormValueBound :=
  ⟨_, (hc B modelInst).1, coprime_form_bound_of_vanishing hB hP hL hS⟩

end ArithBounds.RothTheorem2
