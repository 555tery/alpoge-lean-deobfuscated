/- Reading edition
Builds the swapped homogenization of a univariate polynomial f and the monic polynomial Xᴺ
− f, then proves its degree, homogeneity, evaluation sᴺ − f(t), and coefficient height
bounds.
-/

import P.Arithmetic.N.NumberFieldCurveHeightStatements

noncomputable section
namespace ArithmeticCore.ControlledApproximation
open Polynomial D

section CoordDual
variable {F : Type} [Field F]

def swappedHomogenize (f : F[X]) (n : ℕ) : hFLe3 F :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n)

def superellipticPolynomial (f : F[X]) (n N : ℕ) : (hFLe3 F)[X] := X ^ N - C (swappedHomogenize f n)

theorem swapped_homogenize_is_homogeneous (f : F[X]) (n : ℕ) : (swappedHomogenize f n).IsHomogeneous n :=
  (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous

theorem eval_one_swapped_homogenize {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (t : F) :
    MvPolynomial.eval ![1, t] (swappedHomogenize f n) = f.eval t := by
  rw [swappedHomogenize, MvPolynomial.eval_rename]
  have hc : (![1, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hc]
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F) hn ![t, 1] rfl
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

theorem swapped_homogenize_ne_zero {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) : swappedHomogenize f n ≠ 0 := by
  intro h
  apply hf
  rw [← Polynomial.homogenize_eq_zero_iff hn]
  apply MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
  simpa [swappedHomogenize] using h

theorem superelliptic_polynomial_monic (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : (superellipticPolynomial f n N).Monic :=
  monic_X_pow_sub_C _ (by omega)

theorem nat_degree_superelliptic_polynomial (f : F[X]) (n N : ℕ) : (superellipticPolynomial f n N).natDegree = N :=
  natDegree_X_pow_sub_C

theorem coord_dual_superelliptic_polynomial (f : F[X]) {a N : ℕ} (hN : 1 ≤ N) : CoordDual a N (superellipticPolynomial f (a * N) N) where
  monic := superelliptic_polynomial_monic f _ hN
  deg := nat_degree_superelliptic_polynomial f _ N
  hom i hi := by
    rw [superellipticPolynomial, coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | hiBound3
    · have h0 : (0 : ℕ) ≠ N := by omega
      simp only [h0, ite_false, ite_true, zero_sub, Nat.sub_zero]
      exact (swapped_homogenize_is_homogeneous               f _).neg
    · by_cases hiEq2 : i = N
      · subst hiEq2
        simp only [ite_true, hiBound3.ne', ite_false, sub_zero, Nat.sub_self, mul_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · simp only [hiEq2, hiBound3.ne', ite_false, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _

theorem eval_superelliptic_polynomial {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (N : ℕ) (s t : F) :
    (superellipticPolynomial f n N).eval₂ (MvPolynomial.eval ![1, t]) s = s ^ N - f.eval t := by
  simp [superellipticPolynomial, eval₂_sub, eval_one_swapped_homogenize hn]

end CoordDual

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

private theorem ht_neg2 (x : F) : StatementData.ht (-x) = StatementData.ht x := by
  unfold StatementData.ht; rw [Height.logHeight₁_neg]

private theorem ht_nonneg4 (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem source_hp_swapped_homogenize {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) : sourceHP (swappedHomogenize f n) = sourceHU f := by
  classical
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold sourceHP sourceHU swappedHomogenize
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hinj h]
  simp only [MvPolynomial.coeff_rename_mapDomain _ hinj]
  refine Finset.sum_nbij' (fun s => s 0) (fun i => fun₀ | 0 => i | 1 => n - i)
    (fun s hs => ?_) (fun i hi => ?_) (fun s hs => ?_) (fun i _ => by simp) (fun s hs => ?_)
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · exact Polynomial.mem_support_iff.mpr hs'
    · exact absurd rfl hs'
  · have hi' := Polynomial.le_natDegree_of_mem_supp i hi
    rw [MvPolynomial.mem_support_iff, Polynomial.coeff_homogenize]
    simp only [Finsupp.update_apply, Finsupp.single_apply]
    simp only [Polynomial.mem_support_iff] at hi
    simp [show i + (n - i) = n by omega, hi]
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · ext k; fin_cases k <;> simp; omega
    · exact absurd rfl hs'
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs' ⊢
    split_ifs at hs' ⊢ with h
    · rfl
    · exact absurd rfl hs'

theorem nested_coeff_height_sum_superelliptic_le {f : F[X]} {n N : ℕ} (hn : f.natDegree ≤ n) (hN : 1 ≤ N) :
    nestedCoeffHeightSum (superellipticPolynomial f n N) ≤ sourceHU f := by
  classical
  have hnn : ∀ P : hFLe3 F, 0 ≤ sourceHP P := fun P => Finset.sum_nonneg fun _ _ => ht_nonneg4 _
  have hsub : (superellipticPolynomial f n N).support ⊆ {0, N} := by
    intro i hi
    rw [Polynomial.mem_support_iff, superellipticPolynomial, coeff_sub, coeff_X_pow, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp [h1, h2] at hi
  unfold nestedCoeffHeightSum
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _).trans ?_
  have hZeroNeN : (0 : ℕ) ≠ N := by omega
  rw [Finset.sum_pair hZeroNeN]
  have hc0 : (superellipticPolynomial f n N).coeff 0 = -swappedHomogenize f n := by
    simp [superellipticPolynomial, coeff_X_pow, hZeroNeN]
  have hCoeffOne : (superellipticPolynomial f n N).coeff N = 1 := by
    simp [superellipticPolynomial, coeff_X_pow, coeff_C, (Nat.pos_of_ne_zero hZeroNeN.symm).ne']
  have hneg : sourceHP (-swappedHomogenize f n) = sourceHP (swappedHomogenize f n) := by
    unfold sourceHP
    rw [MvPolynomial.support_neg]
    simp only [MvPolynomial.coeff_neg, ht_neg2]
  have hSourceOne : sourceHP (1 : hFLe3 F) = 0 := by
    unfold sourceHP
    rw [MvPolynomial.support_one]
    simp [StatementData.ht, Height.logHeight₁_one]
  rw [hc0, hCoeffOne, hneg, hSourceOne, source_hp_swapped_homogenize hn, add_zero]

end EffectiveMixedShimuraModelForm

end ArithmeticCore.ControlledApproximation
