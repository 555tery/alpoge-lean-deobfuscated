/- Reading edition
Bounds the absolute value of a coefficient matrix determinant by products of coefficient
sums and, for nonarchimedean absolute values, coefficient suprema.
-/

module
public import P.Arithmetic.T.TangentFormMinorSupportingStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial

private lemma to_exponent_injective2 (q N : ℕ) : Function.Injective (HomogeneousExponent2.toExponent3 (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun f : Fin q →₀ ℕ => f i) h
  simpa [HomogeneousExponent2.toExponent3] using this

private lemma sum_abs_coeff_le_coeff_norm {K : Type} [Field K] (v : AbsoluteValue K ℝ) (q N : ℕ)
    (p : MvPolynomial (Fin q) K) : ∑ μ : HomogeneousExponent2 q N, v (p.coeff μ.toExponent3) ≤ coeffSumNorm v p := by
  classical
  rw [← Finset.sum_image (f := fun m => v (p.coeff m)) (fun μ _ ν _ h => to_exponent_injective2 q N h),
    ← Finset.sum_filter_of_ne (p := fun m => m ∈ p.support)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.1 hm).2)
      (fun _ _ _ => v.nonneg _)
  · intro m _ hm
    rw [mem_support_iff]
    intro h0
    exact hm (by simp [h0])

private lemma abs_coeff_le_coeff_sup2 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K)
    (m : σ →₀ ℕ) : v (p.coeff m) ≤ coeffSupNorm3 v p := by
  by_cases hm : m ∈ p.support
  · exact le_ciSup (f := fun μ : p.support => v (p.coeff μ)) (Set.finite_range _).bddAbove ⟨m, hm⟩
  · rw [notMem_support_iff.1 hm, map_zero]
    exact Real.iSup_nonneg fun _ => v.nonneg _

private lemma nonarch_sum_le_of_forall_le2 {K ι : Type} [Field K] (v : AbsoluteValue K ℝ) (hWitness : IsNonarchimedean v)
    (s : Finset ι) (g : ι → K) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWitness _ _).trans (max_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma abs_signed_perm_prod {K n : Type} [Field K] [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (M : Matrix n n K) (σ : Equiv.Perm n) :
    v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = ∏ i, v (M (σ i) i) := by
  rw [← v.map_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem coeff_matrix_det_bounds : CoeffMatrixDetBound := by
  classical
  intro K _ v q N e
  set M := homogeneousCoeffMatrix e
  have hDetAux4 : M.det = ∑ σ : Equiv.Perm (HomogeneousExponent2 q N), Equiv.Perm.sign σ • ∏ k, M (σ k) k :=
    Matrix.det_apply M
  refine ⟨?_, fun hWitness => ?_⟩
  · calc v M.det ≤ ∑ σ : Equiv.Perm (HomogeneousExponent2 q N), ∏ k, v (M (σ k) k) := by
          rw [hDetAux4]
          refine (v.sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun σ _ => abs_signed_perm_prod v M σ
      _ = ∑ f ∈ Finset.univ.map ⟨fun σ : Equiv.Perm (HomogeneousExponent2 q N) => (σ : HomogeneousExponent2 q N → HomogeneousExponent2 q N),
            DFunLike.coe_injective⟩, ∏ k, v (M (f k) k) := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ f : HomogeneousExponent2 q N → HomogeneousExponent2 q N, ∏ k, v (M (f k) k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => v.nonneg _)
      _ = ∏ k, ∑ μ : HomogeneousExponent2 q N, v (M μ k) := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ ≤ ∏ k, coeffSumNorm v (e k) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => v.nonneg _)
            (fun k _ => sum_abs_coeff_le_coeff_norm v q N (e k))
  · rw [hDetAux4]
    refine nonarch_sum_le_of_forall_le2 v hWitness _ _ (Finset.prod_nonneg fun k _ =>
      (v.nonneg _).trans (abs_coeff_le_coeff_sup2 v (e k) 0)) fun σ _ => ?_
    rw [abs_signed_perm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun k _ => abs_coeff_le_coeff_sup2 v (e k) _

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
