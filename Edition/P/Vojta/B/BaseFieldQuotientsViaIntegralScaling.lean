/- Reading edition
Uses a polynomial relation to scale a generated field element into an integral element and
applies a root bound to obtain a bounded quotient representation.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private def coeffL1Norm6 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_l1_norm_eq_sum_of_support_subset7 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) : coeffL1Norm6 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem coeff_l1_norm_add_le11 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm6 (P + Q) ≤ coeffL1Norm6 P + coeffL1Norm6 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset7 (P + Q) support_add, coeff_l1_norm_eq_sum_of_support_subset7 P Finset.subset_union_left,
    coeff_l1_norm_eq_sum_of_support_subset7 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeff_l1_norm_sum_le11 {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    coeffL1Norm6 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, coeffL1Norm6 (P i) :=
  Finset.le_sum_of_subadditive coeffL1Norm6 (by simp [coeffL1Norm6]) coeff_l1_norm_add_le11 s P

private theorem coeffHeight_monomial_le {σ : Type} (a : σ →₀ ℕ) (r : ℤ) :
    coeffL1Norm6 (monomial a r) ≤ r.natAbs := by
  classical
  exact ((coeff_l1_norm_eq_sum_of_support_subset7 _ support_monomial_subset).trans (by simp [coeff_monomial])).le

private theorem coeff_l1_norm_mul_le7 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm6 (P * Q) ≤ coeffL1Norm6 P * coeffL1Norm6 Q := by
  calc coeffL1Norm6 (P * Q) = coeffL1Norm6 (∑ a ∈ P.support, ∑ b ∈ Q.support,
        monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
          conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
          refine (coeff_l1_norm_sum_le11 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (coeff_l1_norm_sum_le11 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [monomial_mul_monomial]
          exact (coeffHeight_monomial_le _ _).trans_eq (Int.natAbs_mul _ _)
    _ = coeffL1Norm6 P * coeffL1Norm6 Q := by rw [coeffL1Norm6, coeffL1Norm6, Finset.sum_mul_sum]

private theorem coeff_l1_norm_pow_le4 {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    coeffL1Norm6 (P ^ n) ≤ coeffL1Norm6 P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, C_apply]
    exact coeffHeight_monomial_le _ _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_l1_norm_mul_le7 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem bounded_mono78 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, le_trans ?_ Nat.one_le_two_pow⟩
  change coeffL1Norm6 (1 : MvPolynomial σ ℤ) ≤ 1
  rw [← C_1, C_apply]
  exact coeffHeight_monomial_le _ _

private theorem bounded_mul_pow_of_le {σ : Type} {g n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) (hn : n ≤ g) : Bounded2 (g * g + g) (P * Q ^ n) := by
  have hng : n * g ≤ g * g := Nat.mul_le_mul_right g hn
  refine ⟨(totalDegree_mul _ _).trans ?_, (coeff_l1_norm_mul_le7 _ _).trans ?_⟩
  · linarith [hP.1, (totalDegree_pow Q n).trans (Nat.mul_le_mul hn hQ.1)]
  · calc coeffL1Norm6 P * coeffL1Norm6 (Q ^ n) ≤ 2 ^ g * (2 ^ g) ^ n :=
          Nat.mul_le_mul hP.2 ((coeff_l1_norm_pow_le4 Q n).trans (Nat.pow_le_pow_left hQ.2 n))
      _ ≤ 2 ^ (g * g + g) := by
          rw [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right two_pos (by nlinarith)

private theorem bounded_coeff_option_equiv_left4 {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : Bounded2 g H) (k : ℕ) : Bounded2 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Function.Injective (Finsupp.optionElim k : (σ →₀ ℕ) → Option σ →₀ ℕ) :=
    fun m m' h => Finsupp.ext fun i => by
      simpa using DFunLike.congr_fun h (some i)
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support,
        (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k),
          (H.coeff n).natAbs := by
        rw [Finset.sum_image fun m _ m' _ h => hinj h]
        simp_rw [optionEquivLeft_coeff_coeff]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        rwa [mem_support_iff, ← optionEquivLeft_coeff_coeff, ← mem_support_iff]

private theorem eval2_option_equiv_left_eq_aeval2 {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom x =
      aeval (fun o => o.elim x y) H := by
  rw [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem exists_poly_of_integral_scaled_element {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom) {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range y)) (c : MvPolynomial σ ℤ)
    {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hWx : W.eval₂ (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom
      ((aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom c * x) = 0) :
    ∃ q : MvPolynomial σ ℤ, (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom q =
      (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom c * x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : FractionRing (MvPolynomial σ ℤ) →+* K,
      φ.comp (algebraMap _ _) = (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom :=
    ⟨IsFractionRing.lift hy, RingHom.ext fun a =>
      IsFractionRing.lift_algebraMap (K := FractionRing (MvPolynomial σ ℤ)) hy a⟩
  obtain ⟨z, rfl⟩ : x ∈ φ.fieldRange := by
    refine (IntermediateField.adjoin_le_iff
      (T := φ.fieldRange.toIntermediateField fun r => ?_)).mpr ?_ hx
    · rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    · rintro _ ⟨i, rfl⟩
      exact ⟨algebraMap _ _ (X i), (RingHom.congr_fun hφ (X i)).trans (aeval_X y i)⟩
  have hint : IsIntegral (MvPolynomial σ ℤ) (algebraMap _ (FractionRing _) c * z) := by
    refine ⟨W, hW, φ.injective ?_⟩
    rw [Polynomial.hom_eval₂, hφ, map_mul, ← RingHom.comp_apply φ, hφ, hWx, map_zero]
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨q, ?_⟩
  rw [← hφ, RingHom.comp_apply, hq, map_mul, ← RingHom.comp_apply φ]

theorem base_quotient_bound_of_root_bound : ParameterQuotientOfMonicRootBound := by
  rintro G G' ⟨⟨hmono, hLinearGrowth⟩, hG'⟩ hRoot5 E g x hcard hx ⟨H, hHNonneg, hEvalBound7, hHx⟩
  set f : MvPolynomial E.τ ℤ →+* E.K := (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K).toRingHom
  have hf : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp
    (E.indep.restrictScalars (R := ℤ) (K := ℚ) (algebraMap ℤ ℚ).injective_int)
  set W := optionEquivLeft ℤ E.τ H
  have hWNeZero : W ≠ 0 := (optionEquivLeft ℤ E.τ).injective.ne hHNonneg |>.trans_eq (map_zero _)
  have hWx : W.eval₂ f x = 0 := (eval2_option_equiv_left_eq_aeval2 E.y x H).trans hHx
  have third_joint_of_generation_and_bounds : W.natDegree ≤ g :=
    (natDegree_optionEquivLeft ℤ H).trans_le ((degreeOf_le_totalDegree H none).trans hEvalBound7.1)
  have hd : 1 ≤ W.natDegree := by
    by_contra! h
    have h0 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp h)
    rw [h0, Polynomial.eval₂_C] at hWx
    exact hWNeZero (h0.trans (by rw [hf (hWx.trans f.map_zero.symm), map_zero]))
  set c := W.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hWNeZero
  have hIntegralEval : W.integralNormalization.eval₂ f (f c * x) = 0 := by
    rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd, hWx, mul_zero]
  obtain ⟨q, hfq⟩ :=
    exists_poly_of_integral_scaled_element hf hx c (Polynomial.monic_integralNormalization hWNeZero) hIntegralEval
  have hqPos2 : W.integralNormalization.eval q = 0 :=
    hf (by rw [← Polynomial.eval₂_hom, hfq, hIntegralEval, map_zero])
  have hcg : Bounded2 g c := bounded_coeff_option_equiv_left4 hEvalBound7 _
  have hBounded3 : UnivariateCoefficientBound (g * g + g) W.integralNormalization := by
    refine ⟨Polynomial.natDegree_integralNormalization.trans_le (third_joint_of_generation_and_bounds.trans (Nat.le_add_left _ _)),
      fun i => ?_⟩
    rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact bounded_one _
    · exact bounded_mul_pow_of_le (bounded_coeff_option_equiv_left4 hEvalBound7 i) hcg
        ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans third_joint_of_generation_and_bounds))
  have hqb := hRoot5 (g * g + g) E.τ W.integralNormalization q (hcard.trans (Nat.le_add_left _ _))
    (Polynomial.monic_integralNormalization hWNeZero) hBounded3 hqPos2
  have hgLe : g * g + g ≤ G g :=
    calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hLinearGrowth g
  have hIterate := hmono.monotone_iterate_of_le_map ((Nat.le_add_left g (g * g)).trans hgLe)
  refine ⟨q, c, bounded_mono78 ?_ hqb, bounded_mono78 ?_ hcg, fun h => hc (hf ?_), ?_⟩
  · exact (hmono hgLe).trans ((hIterate (show 2 ≤ 99 by norm_num)).trans (hG' g))
  · exact (Nat.le_add_left g (g * g)).trans
      (hgLe.trans ((hIterate (show 1 ≤ 99 by norm_num)).trans (hG' g)))
  · exact h.trans f.map_zero.symm
  · exact hfq.symm

end ArithmeticCore.V.Vojta.Size2
