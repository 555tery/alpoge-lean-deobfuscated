import EffectiveRoth.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FinCases

/-!
# Choosing a nonvanishing shear direction for binary forms

Reading edition of Project 11 (`P.M38082`, lines 9–83), Alpöge–Anonymous–Claude.
Dehomogenizes a nonzero homogeneous binary integer form `F(x, y)` of degree `d` to `F(t, 1)`,
shows it is nonzero of degree at most `d`, and deduces an integer `1 ≤ j ≤ d + 1`
with `F(-j, 1) ≠ 0`.
-/

noncomputable section

namespace EffectiveRothReading
open MvPolynomial

-- Project 11 · P.M38082 · lines 9–10
def dehomogenize (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

-- Project 11 · P.M38082 · lines 12–17
theorem dehomogenize_eval (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (dehomogenize F).eval t = evalForm F t 1 := by
  unfold dehomogenize evalForm
  rw [MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

-- Project 11 · P.M38082 · lines 19–23
theorem homogeneous_support_sum {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

-- Project 11 · P.M38082 · lines 25–30
theorem dehomogenize_natDegree_le {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (dehomogenize F).natDegree ≤ d := by
  unfold dehomogenize
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := homogeneous_support_sum hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

-- Project 11 · P.M38082 · lines 32–51
theorem dehomogenize_coeff {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (dehomogenize F).coeff (m 0) = F.coeff m := by
  unfold dehomogenize
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hne
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply hne
      have h1 := homogeneous_support_sum hF hm
      have h2 := homogeneous_support_sum hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h

-- Project 11 · P.M38082 · lines 53–60
theorem dehomogenize_ne_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : dehomogenize F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := dehomogenize_coeff hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm

-- Project 11 · P.M11173 · lines 10–15
theorem ne_zero_of_isSquarefreeForm {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsSquarefreeForm d F) : F ≠ 0 := by
  rintro rfl
  have h := hF.2
  rw [map_zero] at h
  exact not_squarefree_zero h

-- Project 11 · P.M38082 · lines 62–81
theorem exists_shear_nonvanishing {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : IsSquarefreeForm d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ evalForm F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := ne_zero_of_isSquarefreeForm hF
  by_contra hvanish
  push Not at hvanish
  apply dehomogenize_ne_zero hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (dehomogenize F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [dehomogenize_eval]
    have := hvanish ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (dehomogenize_natDegree_le hF.1)

end EffectiveRothReading
