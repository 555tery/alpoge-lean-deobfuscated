/- Reading edition
Combines valuation congruences, square product conditions and invariance of height under
automorphisms to bound a prime sum by the heights of a polynomial value and its argument.
-/

module
public import P.Consequences.R.RationalDistanceStructureReductions

@[expose] public section

namespace ArithmeticResults.ConjugateSquareBounds

open NumberField IsDedekindDomain Module StatementData WithZero Height ArithmeticResults.QuadraticModelGenusFormula

section Congruence

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
  [Nontrivial Γ₀] (v : Valuation R Γ₀)

private lemma valuation_prod_sub_prod_lt_one {ι : Type*} (s : Finset ι) (f g : ι → R)
    (hf : ∀ i ∈ s, v (f i) ≤ 1) (hg : ∀ i ∈ s, v (g i) ≤ 1)
    (hfg : ∀ i ∈ s, v (f i - g i) < 1) :
    v (∏ i ∈ s, f i - ∏ i ∈ s, g i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.forall_mem_insert] at hf hg hfg
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      show f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i =
        f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f j - g j) * ∏ i ∈ s, g i by ring]
    have hProdLeOne : v (∏ i ∈ s, g i) ≤ 1 := map_prod v g s ▸ Finset.prod_le_one hg.2
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' hf.1).trans_lt (ih hf.2 hg.2 hfg.2)
    · exact (mul_le_of_le_one_right' hProdLeOne).trans_lt hfg.1

private lemma valuation_eval_sub_eval_lt_one {ι S : Type*} [CommSemiring S] (φ : S →+* R)
    (P : MvPolynomial ι S) (x y : ι → R) (hP : ∀ m, v (φ (P.coeff m)) ≤ 1)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) < 1) :
    v (P.eval₂ φ x - P.eval₂ φ y) < 1 := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun m _ ↦ ?_
  rw [← mul_sub, map_mul]
  refine (mul_le_of_le_one_left' (hP m)).trans_lt ?_
  refine valuation_prod_sub_prod_lt_one v _ _ _ (fun i _ ↦ ?_) (fun i _ ↦ ?_) fun i _ ↦ ?_
  · exact (v.map_pow _ _).trans_le (pow_le_one' (hx i) _)
  · exact (v.map_pow _ _).trans_le (pow_le_one' (hy i) _)
  · simpa using valuation_prod_sub_prod_lt_one v (Finset.range (m i)) (fun _ ↦ x i)
      (fun _ ↦ y i) (fun _ _ ↦ hx i) (fun _ _ ↦ hy i) (fun _ _ ↦ hxy i)

end Congruence

variable {K : Type} [Field K] [NumberField K]

private lemma valuation_ne_one_of_square_product (v : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : v.valuation K x = exp (-1)) (hxy : IsSquare (x * y)) : v.valuation K y ≠ 1 := by
  intro hy
  obtain ⟨c, hc⟩ := hxy
  have h := congrArg (v.valuation K) hc
  rw [map_mul, map_mul, hx, hy, mul_one] at h
  have hc0 : v.valuation K c ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at h
    exact exp_ne_zero h
  rw [← exp_log hc0, ← exp_add, exp_inj] at h
  omega

private lemma eval_small_or_conjugate_large (σ : K ≃ₐ[ℚ] K) {M : ℕ} (e : Fin M → K) (z : K)
    (P : MvPolynomial (Fin 2) ℤ) (hsq : ∀ i, IsSquare ((z - e i) * σ (z - e i)))
    (hP : ∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) (v : HeightOneSpectrum (𝓞 K))
    (he : IsGoodPlace e v) (hSigmaEq8 : IsGoodPlace (σ ∘ e) v) (a : Fin M)
    (ha : v.valuation K (z - e a) = exp (-1)) :
    v.valuation K (MvPolynomial.aeval ![z, σ z] P) < 1 ∨ 1 < v.valuation K (σ z) := by
  have hNonzero : v.valuation K (σ z - σ (e a)) ≠ 1 := by
    rw [← map_sub]
    exact valuation_ne_one_of_square_product v ha (hsq a)
  have heaVal : v.valuation K (e a) = 1 := (he a).1
  have hValSigma2 : v.valuation K (σ (e a)) = 1 := (hSigmaEq8 a).1
  rcases hNonzero.lt_or_gt with hlt | hgt
  · left
    have hDiffValLt : v.valuation K (z - e a) < 1 := by
      rw [ha, ← exp_zero, exp_lt_exp]
      norm_num
    have hz : v.valuation K z ≤ 1 := by
      rw [← sub_add_cancel z (e a)]
      exact (Valuation.map_add _ _ _).trans (max_le hDiffValLt.le heaVal.le)
    have hSigmaZVal : v.valuation K (σ z) ≤ 1 := by
      rw [← sub_add_cancel (σ z) (σ (e a))]
      exact (Valuation.map_add _ _ _).trans (max_le hlt.le hValSigma2.le)
    have key := valuation_eval_sub_eval_lt_one (v.valuation K) (algebraMap ℤ K) P
      ![z, σ z] ![e a, σ (e a)] (fun m ↦ ?_) (Fin.forall_fin_two.2 ⟨hz, hSigmaZVal⟩)
      (Fin.forall_fin_two.2 ⟨heaVal.le, hValSigma2.le⟩) (Fin.forall_fin_two.2 ⟨hDiffValLt, hlt⟩)
    · rwa [← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def, hP a, sub_zero] at key
    · have h := v.valuation_le_one (K := K) (P.coeff m : 𝓞 K)
      simpa using h
  · right
    by_contra! h
    exact (lt_irrefl _) (hgt.trans_le ((Valuation.map_sub _ _ _).trans (max_le h hValSigma2.le)))

private lemma log_abs_norm_le_pos_log (v : HeightOneSpectrum (𝓞 K)) {y : K}
    (hWitness : 1 < v.valuation K y) :
    Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v y) := by
  have h0 : v.valuation K y ≠ 0 := (zero_lt_one.trans hWitness).ne'
  have h1 : exp 1 ≤ v.valuation K y := by
    rw [← exp_log h0, one_lt_exp_iff] at hWitness
    rw [← exp_log h0, exp_le_exp]
    omega
  have key : (Ideal.absNorm v.asIdeal : NNReal) ≤ WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K y) := by
    calc (Ideal.absNorm v.asIdeal : NNReal)
        = WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (exp 1) := by
          rw [WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero]
          simp [exp]
      _ ≤ _ := (WithZeroMulInt.toNNReal_strictMono
          (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone h1
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← Real.log_of_nat_eq_posLog]
  exact Real.posLog_le_posLog (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)).le
    (by exact_mod_cast key)

private lemma log_abs_norm_le_pos_log_inv (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (hWitness : v.valuation K y < 1) :
    Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  refine log_abs_norm_le_pos_log v ?_
  rw [map_inv₀]
  exact (one_lt_inv₀ (zero_lt_iff.2 (by simpa using hy))).2 hWitness

private lemma finite_support_pos_log_finite_place (x : K) :
    (fun w : FinitePlace K ↦ Real.posLog (w x)).HasFiniteSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using Function.hasFiniteSupport_zero
  · refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw ↦ ?_
    contrapose! hw
    rw [Function.notMem_mulSupport] at hw
    simp [hw]

private lemma finsum_finite_pos_log_le_log_height (x : K) :
    ∑ᶠ w : FinitePlace K, Real.posLog (w x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

private lemma abs_norm_map_equiv (τ : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    (I.map τ).absNorm = I.absNorm := by
  rw [Ideal.absNorm_eq_index, Ideal.absNorm_eq_index, ← Ideal.comap_symm]
  exact AddSubgroup.index_comap_of_surjective I.toAddSubgroup (f := (τ.symm : 𝓞 K →+ 𝓞 K))
    τ.symm.surjective

private lemma infinite_height_product_aut {ι : Type} (τ : K ≃ₐ[ℚ] K) (y : ι → K) :
    ∏ w : InfinitePlace K, (⨆ i, w (τ (y i))) ^ w.mult =
      ∏ w : InfinitePlace K, (⨆ i, w (y i)) ^ w.mult := by
  refine Fintype.prod_equiv (MulAction.toPerm τ.symm) _ _ fun w ↦ ?_
  change _ = (⨆ i, (τ.symm • w) (y i)) ^ (τ.symm • w).mult
  rw [InfinitePlace.mult, InfinitePlace.mult, InfinitePlace.isReal_smul_iff]
  simp

private lemma mul_height_integral_tuple_aut {ι : Type} [Finite ι] (τ : K ≃ₐ[ℚ] K) {y : ι → 𝓞 K} (hy : y ≠ 0) :
    mulHeight (fun i ↦ τ (y i : K)) = mulHeight (fun i ↦ (y i : K)) := by
  set ρ := RingOfIntegers.mapRingEquiv (τ : K ≃+* K)
  have hρ : ρ ∘ y ≠ 0 :=
    fun h ↦ hy (funext fun i ↦ ρ.injective (by simpa using congrFun h i))
  have hNonzero {w : ι → 𝓞 K} (hw : w ≠ 0) : (fun i ↦ (w i : K)) ≠ 0 := fun h ↦
    hw (funext fun i ↦ RingOfIntegers.coe_injective (by simpa using congrFun h i))
  have hfin {w : ι → 𝓞 K} (hw : w ≠ 0) :
      ∏ᶠ v : FinitePlace K, ⨆ i, v (w i) = ((Ideal.span (Set.range w)).absNorm : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (absNorm_mul_finprod_finitePlace_eq_one hw)
  change mulHeight (fun i ↦ ((ρ ∘ y) i : K)) = _
  rw [NumberField.mulHeight_eq (hNonzero hρ), NumberField.mulHeight_eq (hNonzero hy), hfin hρ, hfin hy,
    Set.range_comp, ← Ideal.map_span, abs_norm_map_equiv]
  congr 1
  exact infinite_height_product_aut τ fun i ↦ (y i : K)

private lemma log_height_aut (τ : K ≃ₐ[ℚ] K) (x : K) : logHeight₁ (τ x) = logHeight₁ x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hy : ![a, b] ≠ 0 := fun h ↦
    mem_nonZeroDivisors_iff_ne_zero.mp hb (by simpa using congrFun h 1)
  have key := mul_height_integral_tuple_aut τ hy
  simp only [logHeight₁_eq_log_mulHeight₁, map_div₀, mulHeight₁_div_eq_mulHeight]
  congr 1
  convert key using 2 <;> ext i <;> fin_cases i <;> rfl

theorem conjugate_square_prime_height_bound : SimpleMassEvaluationBound := by
  classical
  intro K _ _ σ M e z P hsq hP hy
  set y := MvPolynomial.aeval ![z, σ z] P
  have hle : ∀ v : HeightOneSpectrum (𝓞 K),
      (if IsGoodPlace e v ∧ IsGoodPlace (σ ∘ e) v ∧ ∃ a, v.valuation K (z - e a) = exp (-1) then
        Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
        Real.posLog (FinitePlace.mk v y⁻¹) + Real.posLog (FinitePlace.mk v (σ z)) := by
    intro v
    split_ifs with h
    · obtain ⟨he, hSigmaEq8, a, ha⟩ := h
      rcases eval_small_or_conjugate_large σ e z P hsq hP v he hSigmaEq8 a ha with h0 | h1
      · exact (log_abs_norm_le_pos_log_inv v hy h0).trans
          (le_add_of_nonneg_right Real.posLog_nonneg)
      · exact (log_abs_norm_le_pos_log v h1).trans (le_add_of_nonneg_left Real.posLog_nonneg)
    · exact add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  unfold simpleDifferenceMass mass2 ht
  rw [← add_div, ← log_height_aut σ z, ← Height.logHeight₁_inv y]
  gcongr
  refine le_trans ?_ (add_le_add (finsum_finite_pos_log_le_log_height _) (finsum_finite_pos_log_le_log_height _))
  rw [← finsum_add_distrib (finite_support_pos_log_finite_place _) (finite_support_pos_log_finite_place _),
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp only [finsum_eq_if]
  have hg : (fun v : HeightOneSpectrum (𝓞 K) ↦
      Real.posLog (FinitePlace.mk v y⁻¹) + Real.posLog (FinitePlace.mk v (σ z))).HasFiniteSupport :=
    ((finite_support_pos_log_finite_place _).add (finite_support_pos_log_finite_place _)).fun_comp_of_injective
      FinitePlace.equivHeightOneSpectrum.symm.injective
  refine finsum_le_finsum (hg.subset fun v hWitness ↦ ?_) hg hle
  have hN : 0 < Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [Function.mem_support] at hWitness ⊢
  have hv' := hle v
  split_ifs at hWitness hv'
  · exact (hN.trans_le hv').ne'
  · exact absurd rfl hWitness

end ArithmeticResults.ConjugateSquareBounds
