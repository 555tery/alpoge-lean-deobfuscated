/- Reading edition
Uses bounded monomials in polynomial roots and discriminant estimates to construct a
Galois extension of degree at most d! with controlled logarithmic discriminant.
-/

module
public import P.Roth.S.SuccessiveMinimaAndSubspaceReductions
public import P.Roth.I.IntegralApproximationAtInfinitePlaces
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import P.Roth.E.ExplicitConstantDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Module Polynomial
open scoped IntermediateField

section Discr
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem abs_discr_le_abs_discr_integral_basis (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let b₁ := (integralBasis K).reindex ((integralBasis K).indexEquiv b)
  have hint : ∀ i j, IsIntegral ℤ (b₁.toMatrix b i j) := by
    intro i j
    obtain ⟨y, hy⟩ : ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = b j := ⟨⟨b j, hb j⟩, rfl⟩
    rw [Basis.toMatrix_apply, ← hy, Basis.repr_reindex_apply, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det fun i j => hint i j)
  have heq : Algebra.discr ℚ b = (b₁.toMatrix b).det ^ 2 * (discr K : ℚ) := by
    conv_lhs => rw [← b₁.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul, coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [heq, ← hr, map_zero]
    ring
  rw [heq, ← hr, abs_mul, abs_pow]
  have h1 : (1 : ℚ) ≤ |algebraMap ℤ ℚ r| ^ 2 := by
    rw [eq_intCast, ← Int.cast_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hr0)
  nlinarith [abs_nonneg (discr K : ℚ)]

theorem abs_discr_le_factorial_pow_sq (b : Basis ι ℚ K) {X : ℝ}
    (hX : ∀ (φ : K →ₐ[ℚ] ℂ) (i : ι), ‖φ (b i)‖ ≤ X) :
    |(Algebra.discr ℚ b : ℝ)| ≤ ((Fintype.card ι).factorial * X ^ Fintype.card ι) ^ 2 := by
  classical
  have hcard : Fintype.card ι = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, finrank_eq_card_basis b]
  let e : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  let abv : AbsoluteValue ℂ ℝ := IsAbsoluteValue.toAbsoluteValue (fun z : ℂ => ‖z‖)
  have hDetNormBound : ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ≤
      (Fintype.card ι).factorial • X ^ Fintype.card ι :=
    Matrix.det_le (abv := abv) fun i j => hX _ _
  have h2 : |(Algebra.discr ℚ b : ℝ)| = ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ^ 2 := by
    rw [← norm_pow, ← h, eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h2]
  rw [nsmul_eq_mul] at hDetNormBound
  gcongr

end Discr

def boundedMonomials (R : Finset ℂ) (n : ℕ) : Set ℂ :=
  {x | ∃ e : ℂ → ℕ, (∀ r ∈ R, e r < n) ∧ ∏ r ∈ R, r ^ e r = x}

theorem pow_nat_degree_mem_span_lower_powers {p : ℚ[X]} (hp : p.Monic) {r : ℂ} (hr : aeval r p = 0) :
    r ^ p.natDegree ∈ Submodule.span ℚ (Set.range fun i : Fin p.natDegree => r ^ (i : ℕ)) := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul,
    add_eq_zero_iff_eq_neg'] at hr
  rw [hr]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩))

theorem root_mul_mem_span_bounded_monomials {p : ℚ[X]} (hp : p.Monic) {R : Finset ℂ}
    (hR : ∀ r ∈ R, aeval r p = 0) {r : ℂ} (hr : r ∈ R) {v : ℂ}
    (hWitness : v ∈ Submodule.span ℚ (boundedMonomials R p.natDegree)) :
    r * v ∈ Submodule.span ℚ (boundedMonomials R p.natDegree) := by
  classical
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    have key : ∀ k < p.natDegree,
        r ^ k * ∏ s ∈ R.erase r, s ^ e s ∈ boundedMonomials R p.natDegree := by
      intro k hk
      refine ⟨Function.update e r k, fun s hs => ?_, ?_⟩
      · by_cases h : s = r
        · subst h
          simpa using hk
        · rw [Function.update_of_ne h]
          exact he s hs
      · rw [← Finset.mul_prod_erase R _ hr, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun s hs => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [← Finset.mul_prod_erase R _ hr, ← mul_assoc, ← pow_succ']
    rcases (Nat.succ_le_of_lt (he r hr)).lt_or_eq with h | h
    · exact Submodule.subset_span (key _ h)
    · rw [Nat.succ_eq_add_one] at h
      rw [h]
      have hmem := Submodule.mem_map_of_mem
        (f := LinearMap.mulRight ℚ (∏ s ∈ R.erase r, s ^ e s)) (pow_nat_degree_mem_span_lower_powers hp (hR r hr))
      rw [← Submodule.span_image] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact key i i.2
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul q x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ q hx

theorem mem_span_bounded_monomials_of_mem_adjoin {p : ℚ[X]} (hp : p.Monic) {R : Finset ℂ}
    (hR : ∀ r ∈ R, aeval r p = 0) {x : ℂ} (hx : x ∈ Algebra.adjoin ℚ (R : Set ℂ)) :
    x ∈ Submodule.span ℚ (boundedMonomials R p.natDegree) := by
  have h1 : (1 : ℂ) ∈ Submodule.span ℚ (boundedMonomials R p.natDegree) := by
    refine Submodule.subset_span ⟨fun _ => 0, fun r hr => ?_, by simp⟩
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have := hR r hr
    rw [hp.natDegree_eq_zero.1 h0, map_one] at this
    exact one_ne_zero this
  suffices H : ∀ v ∈ Submodule.span ℚ (boundedMonomials R p.natDegree),
      x * v ∈ Submodule.span ℚ (boundedMonomials R p.natDegree) by
    simpa using H 1 h1
  induction hx using Algebra.adjoin_induction with
  | mem r hr => exact fun v hWitness => root_mul_mem_span_bounded_monomials hp hR hr hWitness
  | algebraMap q =>
    intro v hWitness
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ q hWitness
  | add x y _ _ hx hy =>
    intro v hWitness
    rw [add_mul]
    exact add_mem (hx v hWitness) (hy v hWitness)
  | mul x y _ _ hx hy =>
    intro v hWitness
    rw [mul_assoc]
    exact hx _ (hy v hWitness)

theorem galois_extension_discriminant_bound : GaloisExtensionDiscriminantBound galoisDiscriminantConstant := by
  intro d F _ _ hd σ
  classical
  obtain ⟨a, hASpec, hH⟩ := exists_small_integral_primitive_element (K := F)
  set H : ℝ := Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 with hHDef
  set p : ℚ[X] := minpoly ℚ (a : F) with hpDef
  have hPMonic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hpd : p.natDegree = d := hASpec.trans hd
  have hp0 : p ≠ 0 := hPMonic.ne_zero
  have hsep : p.Separable := Algebra.IsSeparable.isSeparable ℚ (a : F)
  have hsplit : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  set R : Finset ℂ := (p.aroots ℂ).toFinset with hRDef
  have hRootSetEq : p.rootSet ℂ = (R : Set ℂ) := by rw [rootSet_def]
  have hMemRootIff : ∀ z : ℂ, z ∈ R ↔ aeval z p = 0 := by
    intro z
    rw [← Finset.mem_coe, ← hRootSetEq, mem_rootSet]
    exact ⟨fun h => h.2, fun h => ⟨hp0, h⟩⟩
  have hAevalRootZero : ∀ r ∈ R, aeval r p = 0 := fun r hr => (hMemRootIff r).1 hr
  have hconj : ∀ r ∈ R, ∃ φ : F →+* ℂ, φ a = r := by
    intro r hr
    have h : r ∈ p.rootSet ℂ := by rw [hRootSetEq]; exact hr
    rw [hpDef, ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly] at h
    exact h
  have hOneLeH : (1 : ℝ) ≤ H := by
    have h0 : 0 ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F := by positivity
    linarith
  have hRootNormBound : ∀ r ∈ R, ‖r‖ ≤ H := by
    intro r hr
    obtain ⟨φ, rfl⟩ := hconj r hr
    have h := hH (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h
  have hRootIntegral : ∀ r ∈ R, IsIntegral ℤ r := by
    intro r hr
    obtain ⟨φ, rfl⟩ := hconj r hr
    exact a.isIntegral_coe.map φ.toIntAlgHom
  have hCardRLeD : R.card ≤ d := by
    rw [← hpd]
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' (p.map (algebraMap ℚ ℂ))).trans natDegree_map_le)
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  have hSplittingField : IsSplittingField ℚ M p := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M p
  have : NumberField M := NumberField.mk
  have : IsGalois ℚ M := IsGalois.of_separable_splitting_field hsep
  have hRootMemM : ∀ r ∈ R, r ∈ M := fun r hr =>
    IntermediateField.subset_adjoin ℚ _ (by rw [hRootSetEq]; exact hr)
  have hσ : ∀ x : F, σ x ∈ M := by
    intro x
    have hx : x ∈ ℚ⟮(a : F)⟯ := by
      rw [(Field.primitive_element_iff_minpoly_natDegree_eq (F := ℚ) (a : F)).2 hASpec]
      exact IntermediateField.mem_top
    have h2 : σ.toRatAlgHom x ∈ (ℚ⟮(a : F)⟯).map σ.toRatAlgHom :=
      (IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    refine (IntermediateField.adjoin_simple_le_iff.2 ?_) h2
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet]
    exact ⟨hp0, by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have hFinrankLeFactorial : finrank ℚ M ≤ d.factorial := by
    have : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨hsplit⟩
    rw [(IsSplittingField.algEquiv M p).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable hsep]
    calc Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet ℂ)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p ℂ)
      _ = (Nat.card (p.rootSet ℂ)).factorial := Nat.card_perm
      _ ≤ d.factorial := Nat.factorial_le (by
          rw [hRootSetEq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
          exact hCardRLeD)
  let ι : F →+* M := σ.codRestrict M hσ
  let τ : M →+* ℂ := (IntermediateField.val M).toRingHom
  refine ⟨M, inferInstance, inferInstance, inferInstance, ι, τ, ?_, hFinrankLeFactorial, ?_⟩
  · ext x
    rfl
  set S : Set M := {y | (y : ℂ) ∈ boundedMonomials R d} with hS4
  have hMonomialMemM : ∀ x ∈ boundedMonomials R d, x ∈ M := by
    rintro _ ⟨e, -, rfl⟩
    exact prod_mem fun r hr => pow_mem (hRootMemM r hr) _
  have hMemMonomialSpan : ∀ x : M, (x : ℂ) ∈ Submodule.span ℚ (boundedMonomials R d) := by
    intro x
    have hx : (x : ℂ) ∈ (IntermediateField.adjoin ℚ (p.rootSet ℂ)).toSubalgebra := x.2
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun r hr => ⟨p, hp0, (mem_rootSet.1 hr).2⟩), hRootSetEq] at hx
    have h := mem_span_bounded_monomials_of_mem_adjoin hPMonic hAevalRootZero hx
    rwa [hpd] at h
  have himage : ((IntermediateField.val M).toLinearMap) '' S = boundedMonomials R d := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hMonomialMemM y hy⟩, hy, rfl⟩
  have htop : Submodule.span ℚ S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := hMemMonomialSpan x
    rw [← himage, Submodule.span_image] at hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hx
    rwa [show y = x from Subtype.ext hyx] at hy
  obtain ⟨T, hTS, hTLinearIndependent, hTSpan⟩ := exists_linearIndependent ℚ S
  have hTopLeSpan : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : T → M)) := by
    rw [Subtype.range_coe, hTLinearIndependent, htop]
  let b := Basis.mk hTSpan hTopLeSpan
  have : Finite T := Module.Finite.finite_basis b
  let _ : Fintype T := Fintype.ofFinite T
  have hBasisMemMonomials : ∀ i, ((b i : M) : ℂ) ∈ boundedMonomials R d := by
    intro i
    rw [Basis.mk_apply]
    exact hTS i.2
  have hExistsExponents : ∀ t : M, (t : ℂ) ∈ boundedMonomials R d → ∃ e : ℂ → ℕ, (∀ r ∈ R, e r < d) ∧
      t = ∏ r ∈ R.attach, (⟨r.1, hRootMemM r.1 r.2⟩ : M) ^ e r.1 := by
    rintro t ⟨e, he, het⟩
    refine ⟨e, he, Subtype.val_injective ?_⟩
    change (t : ℂ) = (IntermediateField.val M) _
    rw [map_prod, ← het, ← Finset.prod_attach R]
    simp only [map_pow]
    rfl
  have hRootIntegralInM : ∀ r (hr : r ∈ R), IsIntegral ℤ (⟨r, hRootMemM r hr⟩ : M) := fun r hr =>
    (isIntegral_algHom_iff (x := (⟨r, hRootMemM r hr⟩ : M)) ((IntermediateField.val M).restrictScalars ℤ)
      Subtype.val_injective).1 (hRootIntegral r hr)
  have hEmbeddingRootMem : ∀ (φ : M →ₐ[ℚ] ℂ) (r : ℂ) (hr : r ∈ R), φ ⟨r, hRootMemM r hr⟩ ∈ R := by
    intro φ r hr
    have h0 : aeval (⟨r, hRootMemM r hr⟩ : M) p = 0 := by
      apply Subtype.val_injective
      change (IntermediateField.val M) (aeval _ p) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact hAevalRootZero r hr
    rw [hMemRootIff, Polynomial.aeval_algHom_apply, h0, map_zero]
  have hBasisIntegral : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    obtain ⟨e, -, he⟩ := hExistsExponents _ (hBasisMemMonomials i)
    rw [he]
    exact IsIntegral.prod _ fun r _ => (hRootIntegralInM r.1 r.2).pow _
  have hEmbeddingNormBound : ∀ (φ : M →ₐ[ℚ] ℂ) (i : T), ‖φ (b i)‖ ≤ H ^ (d * d) := by
    intro φ i
    obtain ⟨e, he, hbe⟩ := hExistsExponents _ (hBasisMemMonomials i)
    rw [hbe, map_prod, norm_prod]
    calc ∏ r ∈ R.attach, ‖φ ((⟨r.1, hRootMemM r.1 r.2⟩ : M) ^ e r.1)‖ ≤ ∏ _r ∈ R.attach, H ^ d := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => ?_
          rw [map_pow, norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg _) (hRootNormBound _ (hEmbeddingRootMem φ r.1 r.2)) _).trans
            (pow_le_pow_right₀ hOneLeH (he r.1 r.2).le)
      _ = H ^ (d * R.card) := by rw [Finset.prod_const, Finset.card_attach, ← pow_mul]
      _ ≤ H ^ (d * d) := pow_le_pow_right₀ hOneLeH (Nat.mul_le_mul_left d hCardRLeD)
  have hN : Fintype.card T ≤ d.factorial := by
    rw [← finrank_eq_card_basis b]
    exact hFinrankLeFactorial
  have hD : |(discr M : ℝ)| ≤
      ((Fintype.card T).factorial * (H ^ (d * d)) ^ Fintype.card T) ^ 2 := by
    have h1 : |(discr M : ℝ)| ≤ |(Algebra.discr ℚ b : ℝ)| := by
      have h := (Rat.cast_le (K := ℝ)).2 (abs_discr_le_abs_discr_integral_basis b hBasisIntegral)
      simpa [Rat.cast_abs] using h
    exact h1.trans (abs_discr_le_factorial_pow_sq b hEmbeddingNormBound)
  set N := Fintype.card T with hNSpec
  set L := Real.log |(discr F : ℝ)| with hLDef
  have hOneLeAbsDiscrF : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ L := Real.log_nonneg hOneLeAbsDiscrF
  have hAbsDiscrMPos : 0 < |(discr M : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast discr_ne_zero M
  have hLogHBound : Real.log H ≤ (d + 2) * (1 + L) := by
    have hs : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hOneLeAbsDiscrF
    have hHBound : H ≤ 2 ^ (d + 2) * Real.sqrt |(discr F : ℝ)| := by
      rw [hHDef, hd, pow_add]
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
      nlinarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc Real.log H ≤ Real.log (2 ^ (d + 2) * Real.sqrt |(discr F : ℝ)|) :=
          Real.log_le_log (by linarith) hHBound
      _ = (d + 2) * Real.log 2 + L / 2 := by
          rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hs).ne', Real.log_pow,
            Real.log_sqrt (abs_nonneg _)]
          push_cast
          ring
      _ ≤ (d + 2) * (1 + L) := by nlinarith
  have hLogFactorialLeSq : Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : Real.log (N.factorial : ℝ) ≤ Real.log ((N : ℝ) ^ N) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_self (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hHNeZero : H ≠ 0 := (zero_lt_one.trans_le hOneLeH).ne'
  have hLogDiscrMBound : Real.log |(discr M : ℝ)| ≤
      2 * Real.log (N.factorial : ℝ) + 2 * ((N : ℝ) * (d * d)) * Real.log H := by
    calc Real.log |(discr M : ℝ)| ≤ Real.log (((N.factorial : ℝ) * (H ^ (d * d)) ^ N) ^ 2) :=
          Real.log_le_log hAbsDiscrMPos hD
      _ = _ := by
          rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ (pow_ne_zero _ hHNeZero)),
            Real.log_pow, Real.log_pow]
          push_cast
          ring
  have hNLeFactorial : (N : ℝ) ≤ d.factorial := by exact_mod_cast hN
  have hA : (N : ℝ) ^ 2 ≤ (d.factorial : ℝ) ^ 2 * (1 + L) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hNLeFactorial 2
    nlinarith [sq_nonneg (d.factorial : ℝ)]
  have hB : 2 * ((N : ℝ) * (d * d)) * Real.log H ≤
      2 * ((N : ℝ) * (d * d)) * ((d + 2) * (1 + L)) :=
    mul_le_mul_of_nonneg_left hLogHBound (by positivity)
  have hC : (N : ℝ) * (d * d) * ((d + 2) * (1 + L)) ≤
      (d.factorial : ℝ) * (d * d) * ((d + 2) * (1 + L)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNLeFactorial (by positivity))
      (mul_nonneg (by positivity) (by linarith))
  have hgoal : (galoisDiscriminantConstant d : ℝ) * (1 + L) =
      2 * (d.factorial : ℝ) ^ 2 * (1 + L) + 2 * ((d.factorial : ℝ) * (d * d) * ((d + 2) * (1 + L))) := by
    simp only [galoisDiscriminantConstant]
    push_cast
    ring
  rw [hgoal]
  nlinarith

end ArithmeticCore.Roth2.Subspace2
