/- Reading edition
Expresses a power of the mixed coordinate times the copy variable as a combination of the
substituted form and two relations with homogeneous cofactors of controlled degree.
-/

import P.ExplicitBounds.A.AlgebraicStepDefinitions
import P.CoordinateModels.B.BinaryHomogeneousIdealMembership

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (X_pow_mul_mem_ideal_sup)

section Shift

variable {K : Type} [Field K]

private def shearForm (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - X 0] h

private lemma shearForm_ne_zero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) :
    shearForm h ≠ 0 := by
  have hAevalComp : (aeval ![X 0, X 0 + X 1]).comp (aeval ![X 0, X 1 - X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) :=
    algHom_ext fun j => by fin_cases j <;> simp
  intro e
  apply h0
  rw [← AlgHom.id_apply (R := K) h, ← hAevalComp, AlgHom.comp_apply]
  exact (congrArg _ e).trans (map_zero _)

private lemma shearForm_isHomogeneous {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) : (shearForm h).IsHomogeneous δ := by
  have hx (j : Fin 2) : (![X 0, X 1 - X 0] j : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [shearForm] using hh.aeval _ hx

end Shift

variable {K : Type} [Field K] {d r : ℕ}

private lemma rename_shearForm_eq (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename ![((ArithmeticCore.HeightElimination.AuxVar2.a : ArithmeticCore.HeightElimination.AuxVar2 r), i),
        (ArithmeticCore.HeightElimination.AuxVar2.c, i)] (shearForm h) =
        substFormCopy K d r h i := by
  have : (rename ![((ArithmeticCore.HeightElimination.AuxVar2.a : ArithmeticCore.HeightElimination.AuxVar2 r),
      i), (ArithmeticCore.HeightElimination.AuxVar2.c, i)]).comp (aeval
      ![X 0, X 1 - X 0]) =
      aeval (R := K) ![X (ArithmeticCore.HeightElimination.AuxVar2.a, i), X (ArithmeticCore.HeightElimination.AuxVar2.c,
          i) - X (ArithmeticCore.HeightElimination.AuxVar2.a,
          i)] :=
    algHom_ext fun j => by fin_cases j <;> simp
  exact DFunLike.congr_fun this h

private def mixedLinearForm (i : Fin d) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) K :=
  X (ArithmeticCore.HeightElimination.AuxVar2.t, i) * X (ArithmeticCore.HeightElimination.AuxVar2.a,
      i) + X (ArithmeticCore.HeightElimination.AuxVar2.s, i) * (X
      (ArithmeticCore.HeightElimination.AuxVar2.c, i) - X (ArithmeticCore.HeightElimination.AuxVar2.a, i))

private lemma mixedLinearForm_isHomogeneous (i : Fin d) :
    (mixedLinearForm (K := K) (r := r) i).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    ((isHomogeneous_X K _).mul ((isHomogeneous_X K _).sub (isHomogeneous_X K _)))

private lemma exists_homogeneous_decomposition (h : MvPolynomial (Fin 2) K) (δ G : ℕ)
    (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) K, Q₁.IsHomogeneous (2 * G) ∧
      Q₂.IsHomogeneous (G + δ) ∧
      X (ArithmeticCore.HeightElimination.AuxVar2.c, i) ^ δ * mixedLinearForm i ^ G =
        substFormCopy K d r h i * Q₁ + X (ArithmeticCore.HeightElimination.AuxVar2.c, i) ^ G * Q₂ := by
  have key (k : Fin (G + 1)) : ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧
      q₂.IsHomogeneous δ ∧
      X 1 ^ δ * (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k)) = shearForm h * q₁ + X 1 ^ G * q₂ := by
    have hF : (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
      convert (isHomogeneous_X_pow (0 : Fin 2) (k : ℕ)).mul
        (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k)) using 1
      have := k.is_lt
      omega
    simpa using X_pow_mul_mem_ideal_sup (shearForm_ne_zero h0) (shearForm_isHomogeneous hh) hF le_rfl
  choose q₁ q₂ h₁ h₂ e using key
  let f := ![((ArithmeticCore.HeightElimination.AuxVar2.a : ArithmeticCore.HeightElimination.AuxVar2 r), i),
      (ArithmeticCore.HeightElimination.AuxVar2.c, i)]
  let w (k : Fin (G + 1)) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) K :=
    X (ArithmeticCore.HeightElimination.AuxVar2.t, i) ^ (k : ℕ) * X (ArithmeticCore.HeightElimination.AuxVar2.s,
        i) ^ (G - k) * C (G.choose k : K)
  have hw (k : Fin (G + 1)) : (w k).IsHomogeneous G := by
    convert ((isHomogeneous_X_pow (R := K) (ArithmeticCore.HeightElimination.AuxVar2.t, i) (k : ℕ)).mul
      (isHomogeneous_X_pow (ArithmeticCore.HeightElimination.AuxVar2.s, i) (G - k))).mul (isHomogeneous_C _ (G.choose k :
          K)) using 1
    have := k.is_lt
    omega
  refine ⟨∑ k, w k * rename f (q₁ k), ∑ k, w k * rename f (q₂ k),
    IsHomogeneous.sum _ _ _ fun k _ => by
      simpa [two_mul] using (hw k).mul ((h₁ k).rename_isHomogeneous),
    IsHomogeneous.sum _ _ _ fun k _ => (hw k).mul ((h₂ k).rename_isHomogeneous), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mixedLinearForm, add_pow,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hRenameEq := congrArg (rename f) (e k)
  simp only [map_mul, map_add, map_pow, map_sub, rename_X, rename_shearForm_eq, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hRenameEq
  simp only [w, mul_pow, map_natCast]
  linear_combination
    X (ArithmeticCore.HeightElimination.AuxVar2.t, i) ^ (k : ℕ) * X (ArithmeticCore.HeightElimination.AuxVar2.s,
        i) ^ (G - k) * (G.choose k :
        MvPolynomial _ K) * hRenameEq

private lemma relationCopy_four_eq (i : Fin d) :
    relationCopy K d r 4 i = X (ArithmeticCore.HeightElimination.AuxVar2.c, i) - (X (ArithmeticCore.HeightElimination.AuxVar2.a, i) + X
        (ArithmeticCore.HeightElimination.AuxVar2.b, i)) := by
  simp [relationCopy, ArithmeticCore.HeightElimination.rel]

private lemma relationCopy_five_eq (i : Fin d) :
    relationCopy K d r 5 i =
      X (ArithmeticCore.HeightElimination.AuxVar2.m, i) - (X (ArithmeticCore.HeightElimination.AuxVar2.s,
          i) * X (ArithmeticCore.HeightElimination.AuxVar2.b, i) + X
          (ArithmeticCore.HeightElimination.AuxVar2.t, i) * X (ArithmeticCore.HeightElimination.AuxVar2.a, i)) := by
  simp [relationCopy, ArithmeticCore.HeightElimination.rel]

theorem exists_ideal_membership_decomposition (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧
      Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
      X (ArithmeticCore.HeightElimination.AuxVar2.c, i) ^ δ * X (ArithmeticCore.HeightElimination.AuxVar2.m, i) ^ G =
        substFormCopy K d r h i * Q₁ + X (ArithmeticCore.HeightElimination.AuxVar2.c, i) ^ G * Q₂ + relationCopy K d r 4 i * Q₃
            +
          relationCopy K d r 5 i * Q₄ := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := exists_homogeneous_decomposition (r := r) h δ G i h0 hh
  let D : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) K :=
    ∑ j ∈ Finset.range G, X (ArithmeticCore.HeightElimination.AuxVar2.c, i) ^ δ * (X (ArithmeticCore.HeightElimination.AuxVar2.m, i) ^ j *
        mixedLinearForm i ^ (G - 1 - j))
  have hD (j : ℕ) :
      (X (ArithmeticCore.HeightElimination.AuxVar2.c, i) ^ δ * (X (ArithmeticCore.HeightElimination.AuxVar2.m,
          i) ^ j * mixedLinearForm (K := K)
          (r := r) i ^ (G - 1 - j))
        ).IsHomogeneous (δ + (j + 2 * (G - 1 - j))) :=
    (isHomogeneous_X_pow _ _).mul ((isHomogeneous_X_pow _ _).mul
      ((mixedLinearForm_isHomogeneous i).pow _))
  have hDTotalDegreeLe : D.totalDegree ≤ 2 * G + δ := by
    refine totalDegree_finsetSum_le fun j hj => (hD j).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  refine ⟨Q₁, Q₂, -(X (ArithmeticCore.HeightElimination.AuxVar2.s, i) * D), D, hQ₁.totalDegree_le, hQ₂.totalDegree_le, ?_,
    hDTotalDegreeLe.trans (by omega), ?_⟩
  · rw [totalDegree_neg, Finset.mul_sum]
    refine totalDegree_finsetSum_le fun j hj => ?_
    refine ((isHomogeneous_X K _).mul (hD j)).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  · have hg := geom_sum₂_mul (X (ArithmeticCore.HeightElimination.AuxVar2.m,
      i) : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r × Fin d)
      K) (mixedLinearForm i) G
    rw [relationCopy_four_eq, relationCopy_five_eq]
    simp only [D, ← Finset.mul_sum]
    unfold mixedLinearForm at hsum hg ⊢
    linear_combination hsum - X (ArithmeticCore.HeightElimination.AuxVar2.c, i) ^ δ * hg

end ArithBounds.AlgebraicStep
