/- Reading edition
Establishes finiteness of affine chart quotients for a plane curve monic in its third
variable and uses an infinite linearly independent intersection family to produce a
nonzero common denominator in both affine charts.
-/

import Mathlib

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.AffineChartCommonDenominator

variable {L K : Type} [Field L] [Field K] [Algebra L K]

private lemma aeval_coeff_eq_one_of_monic_last {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ)
    (hMon : G.coeff (Finsupp.single 2 δ) = 1) (g : Fin 3 → Polynomial L) (e : ℕ)
    (hPointwise : ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 + d 2 = δ →
      (∏ i, g i ^ d i).coeff e = if d = Finsupp.single 2 δ then 1 else 0) :
    (aeval g G).coeff e = 1 := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, hMon]; exact one_ne_zero
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, hPointwise _ (by simp)]
    simp [hMon]
  · intro d hd hNonzero
    have hdeg := hG.degree_eq_sum_deg_support hd
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_three] at hdeg
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, hPointwise d hdeg.symm]
    simp [hNonzero]

private lemma eq_single_two_iff_zero_zero {δ : ℕ} (d : Fin 3 →₀ ℕ) (h : d 0 + d 1 + d 2 = δ) :
    d = Finsupp.single 2 δ ↔ d 0 = 0 ∧ d 1 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i <;> simp <;> omega

private lemma finite_quotient_of_aeval_ne_zero {A : Type} [CommRing A] [Algebra L A] (ψ : Fin 3 → A)
    (hsurj : Function.Surjective (aeval ψ : MvPolynomial (Fin 3) L →ₐ[L] A)) (G : MvPolynomial (Fin 3) L)
    (hG : aeval ψ G = 0) (I : Ideal A) (g : Fin 3 → Polynomial L) (t : A ⧸ I)
    (hg : ∀ i, Ideal.Quotient.mk I (ψ i) = Polynomial.aeval t (g i))
    (hp : aeval g G ≠ 0) : Module.Finite L (A ⧸ I) := by
  have hcomp : (Ideal.Quotient.mkₐ L I).comp (aeval ψ) = (Polynomial.aeval t).comp (aeval g) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    exact hg i
  have hRealization : ∀ h, Ideal.Quotient.mk I (aeval ψ h) = Polynomial.aeval t (aeval g h) := fun h => by
    have := congrArg (fun F => F h) hcomp
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this
  have hRoot5 : Polynomial.eval₂ ((Algebra.ofId L (A ⧸ I)) : L →+* A ⧸ I) t (aeval g G) = 0 := by
    change Polynomial.aeval t (aeval g G) = 0
    rw [← hRealization, hG, map_zero]
  have : Module.Finite L (AdjoinRoot (aeval g G)) := (AdjoinRoot.powerBasis hp).finite
  refine Module.Finite.of_surjective
    (AdjoinRoot.liftAlgHom (aeval g G) (Algebra.ofId L (A ⧸ I)) t hRoot5).toLinearMap ?_
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨h, rfl⟩ := hsurj r
  refine ⟨AdjoinRoot.mk _ (aeval g h), ?_⟩
  rw [AlgHom.toLinearMap_apply, AdjoinRoot.liftAlgHom_mk, hRealization]
  rfl

private lemma aeval_adjoin_surjective (ψ : Fin 3 → K) :
    Function.Surjective (aeval (fun i => (⟨ψ i, Algebra.subset_adjoin (R := L) ⟨i, rfl⟩⟩ :
      Algebra.adjoin L (Set.range ψ))) : MvPolynomial (Fin 3) L →ₐ[L] _) := by
  rintro ⟨r, hr⟩
  have hr' : r ∈ (aeval ψ : MvPolynomial (Fin 3) L →ₐ[L] K).range := by rw [← Algebra.adjoin_range_eq_range_aeval]; exact hr
  obtain ⟨h, rfl⟩ := hr'
  refine ⟨h, Subtype.ext ?_⟩
  show (Algebra.adjoin L (Set.range ψ)).val (aeval _ h) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private lemma aeval_smul_of_isHomogeneous14 {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ)
    (c : K) (X : Fin 3 → K) : aeval (fun i => c * X i) G = c ^ δ * aeval X G := by
  rw [aeval_def, eval₂_eq', aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := hG.degree_eq_sum_deg_support hd
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum] at hdeg
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hdeg]
  ring

private abbrev chartSubalgebra2 (X : Fin 3 → K) (k : Fin 3) : Subalgebra L K :=
  Algebra.adjoin L (Set.range fun i => X i * (X k)⁻¹)

private abbrev chartGenerator3 (X : Fin 3 → K) (k i : Fin 3) : chartSubalgebra2 (L := L) X k :=
  ⟨X i * (X k)⁻¹, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private lemma aeval_chartGenerator (X : Fin 3 → K) (k : Fin 3) (h : MvPolynomial (Fin 3) L) :
    ((aeval (chartGenerator3 (L := L) X k) h : chartSubalgebra2 (L := L) X k) : K) = aeval (fun i => X i * (X k)⁻¹) h := by
  show (chartSubalgebra2 (L := L) X k).val _ = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private lemma module_finite_chart_quotient {G : MvPolynomial (Fin 3) L} (X : Fin 3 → K) (k j : Fin 3) (hk : X k ≠ 0)
    (hkBound5 : k ≠ 1) (hj1 : j ≠ 1) (hjk : j ≠ k) (hX : aeval (fun i => X i * (X k)⁻¹) G = 0)
    (g : Fin 3 → Polynomial L) (hg : ∀ i, g i = if i = k then 1 else if i = 1 then 0 else Polynomial.X)
    (hp : aeval g G ≠ 0) : Module.Finite L (chartSubalgebra2 (L := L) X k ⧸ Ideal.span {chartGenerator3 (L := L) X k 1}) := by
  refine finite_quotient_of_aeval_ne_zero (chartGenerator3 X k) (aeval_adjoin_surjective _) G (Subtype.ext (by rw [aeval_chartGenerator, hX]; rfl)) _ g
    (Ideal.Quotient.mk _ (chartGenerator3 X k j)) (fun i => ?_) hp
  rw [hg i]
  split_ifs with h h'
  · subst h
    have : chartGenerator3 (L := L) X i i = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hk])
    rw [this, map_one, map_one]
  · subst h'
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  · have : i = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    subst this
    rw [Polynomial.aeval_X]

theorem exists_common_denominator_in_charts (δ : ℕ) (G : MvPolynomial (Fin 3) L)
    (X : Fin 3 → K) (hG : G.IsHomogeneous δ) (hMon : G.coeff (Finsupp.single 2 δ) = 1) (hX : aeval X G = 0)
    (h0 : X 0 ≠ 0) (h1 : X 1 = 1) (h2 : X 2 ≠ 0) (f : ℕ → K) (hf : LinearIndependent L f)
    (hfNeZero2 : ∀ j, f j ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹))
    (hf2 : ∀ j, f j ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹)) :
    ∃ c ≠ 0, ∀ i, c * X i ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) ∧
      c * X i ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := by
  have hs : ∀ k, aeval (fun i => X i * (X k)⁻¹) G = 0 := fun k => by
    rw [show (fun i => X i * (X k)⁻¹) = fun i => (X k)⁻¹ * X i from funext fun i => mul_comm _ _,
      aeval_smul_of_isHomogeneous14 hG, hX, mul_zero]
  have hp0 : aeval ![1, 0, Polynomial.X] G ≠ 0 := fun h => by
    have := aeval_coeff_eq_one_of_monic_last hG hMon ![1, 0, Polynomial.X] δ fun d hd => by
      rw [Fin.prod_univ_three]; simp only [eq_single_two_iff_zero_zero d hd]
      by_cases hBasicBound : d 1 = 0
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, one_pow, hBasicBound, pow_zero, one_mul, Polynomial.coeff_X_pow, and_true]
        split_ifs <;> first | rfl | (exfalso; omega)
      · simp [hBasicBound, zero_pow hBasicBound]
    rw [h] at this; simp at this
  have hp2 : aeval ![Polynomial.X, 0, 1] G ≠ 0 := fun h => by
    have := aeval_coeff_eq_one_of_monic_last hG hMon ![Polynomial.X, 0, 1] 0 fun d hd => by
      rw [Fin.prod_univ_three]; simp only [eq_single_two_iff_zero_zero d hd]
      by_cases hBasicBound : d 1 = 0
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, one_pow, hBasicBound, pow_zero, mul_one, Polynomial.coeff_X_pow, and_true]
        split_ifs <;> first | rfl | (exfalso; omega)
      · simp [hBasicBound, zero_pow hBasicBound]
    rw [h] at this; simp at this
  have := module_finite_chart_quotient (L := L) X 0 2 h0 (by decide) (by decide) (by decide) (hs 0) ![1, 0, Polynomial.X]
    (fun i => by fin_cases i <;> simp) hp0
  have := module_finite_chart_quotient (L := L) X 2 0 h2 (by decide) (by decide) (by decide) (hs 2) ![Polynomial.X, 0, 1]
    (fun i => by fin_cases i <;> simp) hp2
  let hFirstFamily : (ℕ →₀ L) →ₗ[L] chartSubalgebra2 (L := L) X 0 := Finsupp.linearCombination L fun j => ⟨f j, hfNeZero2 j⟩
  let BinaryField : (ℕ →₀ L) →ₗ[L] chartSubalgebra2 (L := L) X 2 := Finsupp.linearCombination L fun j => ⟨f j, hf2 j⟩
  let Λ := LinearMap.prod ((Ideal.Quotient.mkₐ L (Ideal.span {chartGenerator3 (L := L) X 0 1})).toLinearMap ∘ₗ hFirstFamily)
    ((Ideal.Quotient.mkₐ L (Ideal.span {chartGenerator3 (L := L) X 2 1})).toLinearMap ∘ₗ BinaryField)
  have hKer : LinearMap.ker Λ ≠ ⊥ := by
    intro hbot
    have : Module.Finite L (ℕ →₀ L) := Module.Finite.of_injective Λ (LinearMap.ker_eq_bot.mp hbot)
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := L) (ι := ℕ))
    exact not_finite ℕ
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKer
  have hc0 : ((hFirstFamily a : chartSubalgebra2 (L := L) X 0) : K) = Finsupp.linearCombination L f a := by
    have := Finsupp.apply_linearCombination L (chartSubalgebra2 (L := L) X 0).val.toLinearMap
      (fun j => (⟨f j, hfNeZero2 j⟩ : chartSubalgebra2 (L := L) X 0)) a
    exact this
  have hcBound3 : ((BinaryField a : chartSubalgebra2 (L := L) X 2) : K) = Finsupp.linearCombination L f a := by
    have := Finsupp.apply_linearCombination L (chartSubalgebra2 (L := L) X 2).val.toLinearMap
      (fun j => (⟨f j, hf2 j⟩ : chartSubalgebra2 (L := L) X 2)) a
    exact this
  have ha' := LinearMap.mem_ker.mp ha
  have hANeZero : Ideal.Quotient.mk (Ideal.span {chartGenerator3 (L := L) X 0 1}) (hFirstFamily a) = 0 := congrArg Prod.fst ha'
  have hDimNonneg : Ideal.Quotient.mk (Ideal.span {chartGenerator3 (L := L) X 2 1}) (BinaryField a) = 0 := congrArg Prod.snd ha'
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hANeZero)
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hDimNonneg)
  have hr0 : (r : K) * (X 1 * (X 0)⁻¹) = Finsupp.linearCombination L f a := by
    rw [← hc0, ← hr]; rfl
  have hR5 : (r' : K) * (X 1 * (X 2)⁻¹) = Finsupp.linearCombination L f a := by
    rw [← hcBound3, ← hr']; rfl
  rw [h1, one_mul] at hr0 hR5
  refine ⟨Finsupp.linearCombination L f a, fun h => ha0 (linearIndependent_iff.mp hf a h), fun i => ?_⟩
  have m0 : ∀ i, X i * (X 0)⁻¹ ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) :=
    fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have rho_inv_mul_rho : ∀ i, X i * (X 2)⁻¹ ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) :=
    fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have e0 : Finsupp.linearCombination L f a * X 0 ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) ∧
      Finsupp.linearCombination L f a * X 0 ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := by
    refine ⟨?_, ?_⟩
    · rw [← hr0, mul_assoc, inv_mul_cancel₀ h0, mul_one]; exact r.2
    · rw [← hR5, mul_assoc, mul_comm _ (X 0)]; exact Subalgebra.mul_mem _ r'.2 (rho_inv_mul_rho 0)
  have e1 : Finsupp.linearCombination L f a * X 1 ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) ∧
      Finsupp.linearCombination L f a * X 1 ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := by
    rw [h1, mul_one]
    exact ⟨hc0 ▸ (hFirstFamily a).2, hcBound3 ▸ (BinaryField a).2⟩
  have e2 : Finsupp.linearCombination L f a * X 2 ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) ∧
      Finsupp.linearCombination L f a * X 2 ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := by
    refine ⟨?_, ?_⟩
    · rw [← hr0, mul_assoc, mul_comm _ (X 2)]; exact Subalgebra.mul_mem _ r.2 (m0 2)
    · rw [← hR5, mul_assoc, inv_mul_cancel₀ h2, mul_one]; exact r'.2
  fin_cases i
  exacts [e0, e1, e2]

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.AffineChartCommonDenominator
