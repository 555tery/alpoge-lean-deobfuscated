/- Reading edition
Defines linear substitution in integer binary forms, shows evaluation compatibility and
preservation of squarefreeness for unimodular matrices, and bounds the coefficient ℓ¹ norm
of the substituted form by a power of row sums.
-/

import P.Roth.R.RothParameterStatements

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues MvPolynomial

def linearSubst2 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F



private def substImages (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]

private def substImagesRat (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (e : ℚ) * X 1]

private def adjugateImagesRat (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (e : ℚ) * X 0 - C (b : ℚ) * X 1),
    (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (a : ℚ) * X 1 - C (c : ℚ) * X 0)]

private theorem linearSubst_eq_aeval (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    linearSubst2 a b c e F = aeval (substImages a b c e) F := rfl

private theorem eval_aeval_eq (g : Fin 2 → ℤ) (h : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℤ) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem eval_linearSubst (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    evalBinaryPoly (linearSubst2 a b c e F) x y = evalBinaryPoly F (a * x + b * y) (c * x + e * y) := by
  unfold evalBinaryPoly
  have hWitness : (fun l => eval ![x, y] (substImages a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [substImages]
  rw [linearSubst_eq_aeval, eval_aeval_eq, hWitness]

private theorem squarefree_map_of_inverse {R G : Type*} [CommRing R] [FunLike G R R] [RingHomClass G
    R R]
    (f g : G) (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p) {P : R} (hP : Squarefree P) :
    Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1 : g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2

private theorem map_rat_linearSubst (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (linearSubst2 a b c e F) = aeval (substImagesRat a b c e) (map (Int.castRingHom ℚ)
        F) := by
  have hvw : ∀ i, map (Int.castRingHom ℚ) (substImages a b c e i) = substImagesRat a b c e i := by
    intro i
    fin_cases i <;> simp [substImages, substImagesRat]
  rw [linearSubst_eq_aeval]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]

theorem linearSubst_preserves_of_unimodular {d : ℕ} {a b c e : ℤ} {F : MvPolynomial (Fin 2) ℤ}
    (hDetUnit5 : a * e - b * c = 1 ∨ a * e - b * c = -1) (hF : SquarefreeHomogeneousForm d F) :
        SquarefreeHomogeneousForm d (linearSubst2 a
        b c e F) := by
  refine ⟨?_, ?_⟩
  · have hWitness : ∀ i, (substImages a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (substImages a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) hWitness
    rw [one_mul] at h
    rw [linearSubst_eq_aeval, aeval_def]
    exact h
  · have hz : (a * e - b * c) ^ 2 = 1 := by
      rcases hDetUnit5 with h | h <;> rw [h] <;> norm_num
    have hq : ((a : ℚ) * e - b * c) ^ 2 = 1 := by exact_mod_cast hz
    have hD : (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have e1 : ∀ p, aeval (substImagesRat a b c e) (aeval (adjugateImagesRat a b c e) p) = p := by
      have h : (aeval (substImagesRat a b c e)).comp (aeval (adjugateImagesRat a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (substImagesRat a b c e) (aeval (adjugateImagesRat a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [substImagesRat, adjugateImagesRat, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (substImagesRat a b c e) (aeval (adjugateImagesRat a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [substImagesRat, adjugateImagesRat, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    have e2 : ∀ p, aeval (adjugateImagesRat a b c e) (aeval (substImagesRat a b c e) p) = p := by
      have h : (aeval (adjugateImagesRat a b c e)).comp (aeval (substImagesRat a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (adjugateImagesRat a b c e) (aeval (substImagesRat a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [substImagesRat, adjugateImagesRat, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (adjugateImagesRat a b c e) (aeval (substImagesRat a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [substImagesRat, adjugateImagesRat, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    rw [map_rat_linearSubst]
    exact squarefree_map_of_inverse (aeval (substImagesRat a b c e)) (aeval (adjugateImagesRat a b c e))
      e1 e2 hF.2

private theorem coeffNorm_nonneg (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ binaryPolyCoeffL1Norm p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem coeffNorm_eq_sum_of_subset {p : MvPolynomial (Fin 2) ℤ} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) : binaryPolyCoeffL1Norm p = ∑ m ∈ S, |(p.coeff m : ℝ)| := by
  unfold binaryPolyCoeffL1Norm
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem coeffNorm_add_le (p q : MvPolynomial (Fin 2) ℤ) : binaryPolyCoeffL1Norm (p + q) ≤
    binaryPolyCoeffL1Norm p + binaryPolyCoeffL1Norm q := by
  rw [coeffNorm_eq_sum_of_subset (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeffNorm_eq_sum_of_subset (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeffNorm_eq_sum_of_subset (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem coeffNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    binaryPolyCoeffL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, binaryPolyCoeffL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binaryPolyCoeffL1Norm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem coeffNorm_monomial_le2 (s : Fin 2 →₀ ℕ) (c : ℤ) : binaryPolyCoeffL1Norm (monomial s c) ≤ |(c : ℝ)| := by
  rw [coeffNorm_eq_sum_of_subset MvPolynomial.support_monomial_subset]
  simp

private theorem coeffNorm_mul_le (p q : MvPolynomial (Fin 2) ℤ) : binaryPolyCoeffL1Norm (p * q) ≤
    binaryPolyCoeffL1Norm p * binaryPolyCoeffL1Norm q := by
  have hpq : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) :=
      by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hpq]
  calc binaryPolyCoeffL1Norm (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, binaryPolyCoeffL1Norm (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (coeffNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => coeffNorm_sum_le _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i : ℝ)| * |(q.coeff j : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (coeffNorm_monomial_le2 _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = binaryPolyCoeffL1Norm p * binaryPolyCoeffL1Norm q := by simp only [binaryPolyCoeffL1Norm, Finset.sum_mul_sum]

private theorem coeffNorm_one_le : binaryPolyCoeffL1Norm (1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h : (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (coeffNorm_monomial_le2 _ _).trans (by simp)

private theorem coeffNorm_pow_le (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) : binaryPolyCoeffL1Norm (p ^ k) ≤ binaryPolyCoeffL1Norm p ^ k := by
  induction k with
  | zero => simpa using coeffNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeffNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (coeffNorm_nonneg _))

private theorem coeffNorm_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    binaryPolyCoeffL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, binaryPolyCoeffL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNorm_one_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeffNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (coeffNorm_nonneg _))

private theorem coeffNorm_C_mul_le (c : ℤ) (p : MvPolynomial (Fin 2) ℤ) : binaryPolyCoeffL1Norm (C c * p) ≤ |(c :
    ℝ)| * binaryPolyCoeffL1Norm p
    :=
  (coeffNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact coeffNorm_monomial_le2 _ _)
      (coeffNorm_nonneg _))

private theorem coeffNorm_linear_form_le (a b : ℤ) :
    binaryPolyCoeffL1Norm (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) ≤ |(a : ℝ)| + |(b : ℝ)| := by
  refine (coeffNorm_add_le _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact coeffNorm_monomial_le2 _ _

theorem coeffNorm_linearSubst_le {d : ℕ} (a b c e : ℤ) {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    binaryPolyCoeffL1Norm (linearSubst2 a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) ^ d * binaryPolyCoeffL1Norm F := by
  set M : ℝ := ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) with hM
  have hWitness : ∀ i, binaryPolyCoeffL1Norm (substImages a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (coeffNorm_linear_form_le a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (coeffNorm_linear_form_le c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum : linearSubst2 a b c e F =
      ∑ m ∈ F.support, aeval (substImages a b c e) (monomial m (F.coeff m)) := by
    rw [linearSubst_eq_aeval]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (coeffNorm_sum_le _ _).trans ?_
  rw [binaryPolyCoeffL1Norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hDegSum : ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2 : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have hProdLe : binaryPolyCoeffL1Norm (m.prod fun i k => substImages a b c e i ^ k) ≤ M ^ d := by
    rw [Finsupp.prod]
    refine (coeffNorm_prod_le _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => coeffNorm_nonneg _)
      (fun i _ => (coeffNorm_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm_nonneg _) (hWitness i) _))).trans (le_of_eq
          ?_)
    rw [Finset.prod_pow_eq_pow_sum, hDegSum]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (coeffNorm_C_mul_le _ _).trans ?_
  rw [mul_comm (M ^ d)]
  exact mul_le_mul_of_nonneg_left hProdLe (abs_nonneg _)

end ArithBounds.RothTheorem2
