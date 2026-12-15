/- Reading edition
Counts bounded integer polynomials and bounds the degrees of their nonzero specializations
to prove finiteness and an explicit growth bound for elements of bounded algebraic size.
-/

module
public import P.Vojta.H.HeightTransferAndDerivationBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.P.PolynomialNormAndCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.HeightTransfer2
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

variable {σ : Type}

private def specializePolynomial2 {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem eval_specialize3 {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (specializePolynomial2 y H).eval x = aeval (fun o : Option σ => o.elim x y) H := by
  have key : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) = (aeval fun o : Option σ => o.elim x y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun key H

private theorem specialize_ne_zero {K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : specializePolynomial2 y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ))
  intro h
  apply hH
  apply (optionEquivLeft ℤ σ).injective
  rw [map_zero]
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_zero]
  exact h

private theorem specialise_nat_degree_le {K : Type} [Field K] (y : σ → K) {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : Bounded2 g H) : (specializePolynomial2 y H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans (PolynomialBoundProperties.univariate_bound_option_equiv_left hH).1

private def finsuppOfFinFunction (g : ℕ) (m : σ → Fin (g + 1)) [Finite σ] : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

private theorem natAbs_coeff_le_of_bounded3 {g : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded2 g H) (d : σ →₀ ℕ) :
    (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [notMem_support_iff.mp hd]
    simp

private theorem bounded_polynomials_finite_card_le (g : ℕ) [Fintype σ] [DecidableEq σ] :
    {H : MvPolynomial σ ℤ | Bounded2 g H}.Finite ∧
      {H : MvPolynomial σ ℤ | Bounded2 g H}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ card σ := by
  set T := Fintype.piFinset fun _ : σ → Fin (g + 1) => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  set ψ : MvPolynomial σ ℤ → (σ → Fin (g + 1)) → ℤ := fun H m => H.coeff (finsuppOfFinFunction g m)
  have maps : ∀ H ∈ {H : MvPolynomial σ ℤ | Bounded2 g H}, ψ H ∈ (T : Set ((σ → Fin (g + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h : |H.coeff (finsuppOfFinFunction g m)| ≤ 2 ^ g := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast natAbs_coeff_le_of_bounded3 hH (finsuppOfFinFunction g m)
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial σ ℤ | Bounded2 g H} := by
    intro H hH H' hHReal h
    ext d
    by_cases hd : ∀ i, d i ≤ g
    · have hm : finsuppOfFinFunction g (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [finsuppOfFinFunction]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial σ ℤ, Bounded2 g P → P.coeff d = 0 := by
        intro P hP
        apply notMem_support_iff.mp
        intro hmem
        have := (PolynomialBoundProperties.exponent_le_total_degree_of_mem_support4 P hmem i).trans hP.1
        omega
      rw [zero H hH, zero H' hHReal]
  have hT : (T : Set ((σ → Fin (g + 1)) → ℤ)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_finite_image (hT.subset (Set.image_subset_iff.mpr maps)) inj, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn ψ maps inj hT).trans (le_of_eq ?_)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
    Fintype.card_fun, Fintype.card_fin]
  congr 1
  have h2 : (2 : ℤ) ^ g = ((2 ^ g : ℕ) : ℤ) := by push_cast; rfl
  rw [h2]
  omega

private theorem alg_of_size_finite_card_le (E : IndependentParameterField) (g : ℕ) (hτ : card E.τ ≤ g) :
    {f | AlgOfSize2 g E.y f}.Finite ∧ {f | AlgOfSize2 g E.y f}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
  classical
  obtain ⟨hB, hcard⟩ := bounded_polynomials_finite_card_le (σ := Option E.τ) g
  set R : Finset E.K := hB.toFinset.biUnion fun H => (specializePolynomial2 E.y H).roots.toFinset
  have sub : {f | AlgOfSize2 g E.y f} ⊆ R := by
    rintro f ⟨H, hHNonneg, hH, hf⟩
    simp only [R, Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion, Finset.mem_coe,
      Multiset.mem_toFinset, exists_prop]
    refine ⟨H, hH, (Polynomial.mem_roots (specialize_ne_zero E.indep hHNonneg)).mpr ?_⟩
    rw [Polynomial.IsRoot.def, eval_specialize3]
    exact hf
  refine ⟨R.finite_toSet.subset sub, ?_⟩
  calc {f | AlgOfSize2 g E.y f}.ncard ≤ R.card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard sub R.finite_toSet
    _ ≤ ∑ H ∈ hB.toFinset, (specializePolynomial2 E.y H).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ hB.toFinset.card * g := by
        rw [← smul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro H hH
        rw [Set.Finite.mem_toFinset] at hH
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (specialise_nat_degree_le E.y hH))
    _ ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
        apply Nat.mul_le_mul_right
        rw [← Set.ncard_eq_toFinset_card _ hB]
        refine hcard.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ?_))
        rw [Fintype.card_option]
        omega

private theorem tower_bound_le_iterate_six {G : ℕ → ℕ} (hG : Good G) (g : ℕ) :
    (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g ≤ G^[6] g := by
  have l1 : g ≤ G^[1] g := hG.le_growth_iterate 1 g
  have one_le_I_one : 1 ≤ G^[1] g := by have := hG.add_le_iterate 1 g; omega
  have t2 : 2 ≤ G^[2] g := by have := hG.add_le_iterate 2 g; omega
  have p2 : 2 ^ g ≤ G^[2] g := hG.two_pow_le_growth l1
  have hBound2_2 : 2 * 2 ^ g ≤ G^[3] g := hG.val_prod_le_add t2 p2
  have hMulLeftLe : 2 * 2 ^ g + 1 ≤ G^[4] g := hG.val_add_le hBound2_2 (hG.up one_le_I_one (by norm_num))
  have s2 : g + 1 ≤ G^[2] g := hG.val_add_le l1 one_le_I_one
  have fourCoordinateTensor : (g + 1) ^ (g + 1) ≤ G^[4] g := hG.up (hG.twice_pow_le s2 s2) (by norm_num)
  exact hG.val_prod_le_add (hG.twice_pow_le hMulLeftLe fourCoordinateTensor) (hG.le_growth_iterate 5 g)

theorem alg_of_size_count_of_lift : AlgebraicSizeCountReduction := fun _ _ hL E g hτ =>
  ⟨(alg_of_size_finite_card_le E g hτ).1, (alg_of_size_finite_card_le E g hτ).2.trans (hL.le (tower_bound_le_iterate_six hL.1 g) (by norm_num))⟩

end ArithmeticCore.V.Main7.HeightTransfer2
