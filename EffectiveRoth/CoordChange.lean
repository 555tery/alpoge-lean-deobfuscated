import EffectiveRoth.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Unimodular coordinate changes on binary integer forms

Reading edition of Project 11 (`P.M69746`, lines 9–245), Alpöge–Anonymous–Claude.
Defines linear coordinate substitutions on binary forms `F(X, Y)`, shows
evaluation compatibility, preservation of homogeneity and squarefreeness over `ℚ`
for unimodular matrices (`det = ±1`), coprimality under shear, and the coefficient
ℓ¹ norm bound under linear substitution.
-/

noncomputable section

namespace EffectiveRothReading
open MvPolynomial

-- Project 11 · P.M69746 · lines 9–25
def coordChange (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F

private def substImages (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]

private def substImagesRat (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (e : ℚ) * X 1]

private def adjugateImagesRat (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (e : ℚ) * X 0 - C (b : ℚ) * X 1),
    (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (a : ℚ) * X 1 - C (c : ℚ) * X 0)]

private theorem coordChange_eq_aeval (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    coordChange a b c e F = aeval (substImages a b c e) F := rfl

-- Project 11 · P.M69746 · lines 27–37
private theorem eval_aeval_eq (g : Fin 2 → ℤ) (h : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℤ) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem evalForm_coordChange (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    evalForm (coordChange a b c e F) x y = evalForm F (a * x + b * y) (c * x + e * y) := by
  unfold evalForm
  have hval : (fun l => eval ![x, y] (substImages a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [substImages]
  rw [coordChange_eq_aeval, eval_aeval_eq, hval]

-- Project 11 · P.M69746 · lines 39–61
private theorem squarefree_of_inverse_ringHom {R G : Type*} [CommRing R] [FunLike G R R]
    [RingHomClass G R R] (f g : G) (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p)
    {P : R} (hP : Squarefree P) : Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1 : g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2

private theorem map_rat_coordChange (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (coordChange a b c e F) =
      aeval (substImagesRat a b c e) (map (Int.castRingHom ℚ) F) := by
  have hvw : ∀ i, map (Int.castRingHom ℚ) (substImages a b c e i) = substImagesRat a b c e i := by
    intro i
    fin_cases i <;> simp [substImages, substImagesRat]
  rw [coordChange_eq_aeval]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]

-- Project 11 · P.M69746 · lines 63–125
theorem isSquarefreeForm_coordChange {d : ℕ} {a b c e : ℤ} {F : MvPolynomial (Fin 2) ℤ}
    (hdet : a * e - b * c = 1 ∨ a * e - b * c = -1) (hF : IsSquarefreeForm d F) :
    IsSquarefreeForm d (coordChange a b c e F) := by
  refine ⟨?_, ?_⟩
  · have hlin : ∀ i, (substImages a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (substImages a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) hlin
    rw [one_mul] at h
    rw [coordChange_eq_aeval, aeval_def]
    exact h
  · have hz : (a * e - b * c) ^ 2 = 1 := by
      rcases hdet with h | h <;> rw [h] <;> norm_num
    have hq : ((a : ℚ) * e - b * c) ^ 2 = 1 := by exact_mod_cast hz
    have hD : (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have hcomp : ∀ (f g : Fin 2 → MvPolynomial (Fin 2) ℚ),
        (∀ i : Fin 2, aeval f (g i) = X i) → ∀ p, aeval f (aeval g p) = p := by
      intro f g hfg
      have h : (aeval f).comp (aeval g) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        simpa [AlgHom.comp_apply, AlgHom.id_apply] using hfg i
      exact AlgHom.congr_fun h
    have e1 : ∀ p, aeval (substImagesRat a b c e) (aeval (adjugateImagesRat a b c e) p) = p := by
      refine hcomp _ _ fun i => ?_
      fin_cases i
      · simp only [substImagesRat, adjugateImagesRat, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_sub, aeval_C,
          MvPolynomial.algebraMap_eq, aeval_X]
        linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
      · simp only [substImagesRat, adjugateImagesRat, Fin.mk_one, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_sub, aeval_C,
          MvPolynomial.algebraMap_eq, aeval_X]
        linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
    have e2 : ∀ p, aeval (adjugateImagesRat a b c e) (aeval (substImagesRat a b c e) p) = p := by
      refine hcomp _ _ fun i => ?_
      fin_cases i
      · simp only [substImagesRat, adjugateImagesRat, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_add, aeval_C,
          MvPolynomial.algebraMap_eq, aeval_X]
        linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
      · simp only [substImagesRat, adjugateImagesRat, Fin.mk_one, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_add, aeval_C,
          MvPolynomial.algebraMap_eq, aeval_X]
        linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
    rw [map_rat_coordChange]
    exact squarefree_of_inverse_ringHom (aeval (substImagesRat a b c e))
      (aeval (adjugateImagesRat a b c e)) e1 e2 hF.2

-- Project 11 · P.M69746 · lines 124–202
theorem formNorm_nonneg (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ formNorm p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem formNorm_eq_sum_of_subset {p : MvPolynomial (Fin 2) ℤ} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) : formNorm p = ∑ m ∈ S, |(p.coeff m : ℝ)| := by
  unfold formNorm
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem formNorm_add_le (p q : MvPolynomial (Fin 2) ℤ) :
    formNorm (p + q) ≤ formNorm p + formNorm q := by
  rw [formNorm_eq_sum_of_subset (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    formNorm_eq_sum_of_subset (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    formNorm_eq_sum_of_subset (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  change |(AddMonoidAlgebra.coeff (p + q) m : ℝ)| ≤ |(p.coeff m : ℝ)| + |(q.coeff m : ℝ)|
  rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Int.cast_add]
  exact abs_add_le _ _

private theorem formNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    formNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, formNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (formNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem formNorm_monomial_le (s : Fin 2 →₀ ℕ) (c : ℤ) :
    formNorm (monomial s c) ≤ |(c : ℝ)| := by
  rw [formNorm_eq_sum_of_subset MvPolynomial.support_monomial_subset]
  simp

private theorem formNorm_mul_le (p q : MvPolynomial (Fin 2) ℤ) :
    formNorm (p * q) ≤ formNorm p * formNorm q := by
  have hpq : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [hpq]
  calc formNorm (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, formNorm (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (formNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => formNorm_sum_le _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i : ℝ)| * |(q.coeff j : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (formNorm_monomial_le _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = formNorm p * formNorm q := by simp only [formNorm, Finset.sum_mul_sum]

private theorem formNorm_one_le : formNorm (1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h : (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (formNorm_monomial_le _ _).trans (by simp)

private theorem formNorm_pow_le (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    formNorm (p ^ k) ≤ formNorm p ^ k := by
  induction k with
  | zero => simpa using formNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (formNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (formNorm_nonneg _))

private theorem formNorm_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    formNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, formNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using formNorm_one_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (formNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (formNorm_nonneg _))

private theorem formNorm_C_mul_le (c : ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    formNorm (C c * p) ≤ |(c : ℝ)| * formNorm p :=
  (formNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact formNorm_monomial_le _ _) (formNorm_nonneg _))

private theorem formNorm_linear_le (a b : ℤ) :
    formNorm (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) ≤ |(a : ℝ)| + |(b : ℝ)| := by
  refine (formNorm_add_le _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact formNorm_monomial_le _ _

-- Project 11 · P.M69746 · lines 204–244
theorem formNorm_coordChange_le {d : ℕ} (a b c e : ℤ) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) :
    formNorm (coordChange a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) ^ d * formNorm F := by
  set M : ℝ := ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) with hM
  have hrow : ∀ i, formNorm (substImages a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (formNorm_linear_le a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (formNorm_linear_le c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum : coordChange a b c e F =
      ∑ m ∈ F.support, aeval (substImages a b c e) (monomial m (F.coeff m)) := by
    rw [coordChange_eq_aeval]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (formNorm_sum_le _ _).trans ?_
  rw [formNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2 : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have hprod : formNorm (m.prod fun i k => substImages a b c e i ^ k) ≤ M ^ d := by
    rw [Finsupp.prod]
    refine (formNorm_prod_le _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => formNorm_nonneg _)
      (fun i _ => (formNorm_pow_le _ _).trans (pow_le_pow_left₀ (formNorm_nonneg _) (hrow i) _))).trans
        (le_of_eq ?_)
    rw [Finset.prod_pow_eq_pow_sum, hdeg]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (formNorm_C_mul_le _ _).trans ?_
  rw [mul_comm (M ^ d)]
  exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

-- Project 11 · P.M11173 · lines 110–112
/-- Shear change `G'(A, B) = G(B - jA, A)` preserves coprimality of `(v, u + jv)`. -/
theorem isCoprime_shear {u v : ℤ} (j : ℤ) (huv : IsCoprime u v) : IsCoprime v (u + j * v) := by
  obtain ⟨a, b, hab⟩ := huv
  exact ⟨b - a * j, a, by linear_combination hab⟩

-- Project 11 · P.M11173 · lines 119–128
/-- Coefficient norm bound under the shear `G'(A, B) = G(B - jA, A)` for `j ≤ d + 1`. -/
theorem formNorm_shear_le {d : ℕ} {G : MvPolynomial (Fin 2) ℤ} (hG : G.IsHomogeneous d)
    {j : ℕ} (hj : j ≤ d + 1) :
    formNorm (coordChange (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * formNorm G := by
  have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
    apply max_le <;> simp <;> omega
  have hmax0 : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
  have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
  have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast hmax0
  calc formNorm (coordChange (-(j : ℤ)) 1 1 0 G)
      ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * formNorm G :=
        formNorm_coordChange_le _ _ _ _ hG
    _ ≤ ((d : ℝ) + 2) ^ d * formNorm G :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h3 h2 d) (formNorm_nonneg G)

end EffectiveRothReading
