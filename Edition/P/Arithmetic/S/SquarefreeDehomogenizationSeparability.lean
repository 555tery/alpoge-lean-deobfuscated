/- Reading edition
Uses homogenization with swapped variables to prove that a squarefree binary form nonzero
at (0, 1) retains its degree and becomes separable in characteristic zero.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial

private lemma eval_swapped_eq_dehomogenize {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = dehomogenizeAtFirstOne G := by
  rw [dehomogenizeAtFirstOne, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma rename_swap_swap {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have hSwapInvol : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [hSwapInvol, rename_id_apply]

private lemma homogenize_dehomogenize_eq_swap {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (dehomogenizeAtFirstOne G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (eval_swapped_eq_dehomogenize G)

private lemma eval_homogenize_one_zero {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ hPair hPowNeZero
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem dehomogenize_degree_and_separable : DehomogenizedDegreeAndSeparability := by
  intro K _ _ q G hG hsq hSquare
  have hH := homogenize_dehomogenize_eq_swap hG
  have hc : (dehomogenizeAtFirstOne G).coeff q ≠ 0 := by
    rw [← eval_homogenize_one_zero, hH]
    rw [evalBinaryForm, ← rename_swap_swap G, eval_rename] at hSquare
    convert hSquare using 3
    funext i
    fin_cases i <;> simp
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    simp [evalBinaryForm] at hSquare
  have hle : (dehomogenizeAtFirstOne G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree hGNeZero).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [dehomogenizeAtFirstOne] using h
  have hDegEq : (dehomogenizeAtFirstOne G).natDegree = q := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨hDegEq, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have hNeZero : dehomogenizeAtFirstOne G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← hDegEq, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0, Polynomial.natDegree_mul hp0 hp0]
  have hGEq : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      rename_swap_swap]
  have hunit := (hsq _ ⟨_, hGEq⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [rename_swap_swap] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map (aeval ![Polynomial.X, (1 : Polynomial K)])

end ArithmeticCore.Gadget
