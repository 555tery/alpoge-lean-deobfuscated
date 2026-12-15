/- Reading edition
Counts roots of integer polynomials with bounded degree and coefficients to derive a
degree-dependent positive height lower bound for nonzero elements of infinite
multiplicative order.
-/

module
public import P.Roth.E.ExponentialZeroHeightBoundParameters
public import P.Roth.E.EmbeddingNormHeightBound
public import P.Roth.A.ApproximationFormProductIdentity

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

def powerCountThreshold (d : ℕ) : ℕ := d * (2 * 6 ^ d + 1) ^ (d + 1) + 1

def heightGapDenominator (d : ℕ) : ℕ := 2 * d * powerCountThreshold d

variable {K : Type} [Field K] [NumberField K]

private theorem is_integral_of_finite_place_le_one (γ : K)
    (h : ∀ v : FinitePlace K, v γ ≤ 1) : IsIntegral ℤ γ := by
  have hWitness : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.valuation K γ ≤ 1 := by
    intro v
    have h1 := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h1
    have h2 : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K γ) ≤ 1 := by exact_mod_cast h1
    exact (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp h2
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K γ hWitness
  rw [← hy, ← RingOfIntegers.coe_eq_algebraMap]
  exact RingOfIntegers.isIntegral_coe y

private theorem finite_place_le_pair_norm (v : FinitePlace K) (γ : K) :
    v γ ≤ finiteNorm2 v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  unfold finiteNorm2
  exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp)

private theorem pair_norm_le_relative_height (v : FinitePlace K) (γ : K) :
    finiteNorm2 v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤ relativeLogHeight2 (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  classical
  have hs := finite_norm_cons_one_finite_support (F := K) ![γ]
  have hfin : finiteNorm2 v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤
      ∏ᶠ u : FinitePlace K, finiteNorm2 u (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
    rw [finprod_eq_prod_of_mulSupport_toFinset_subset _ hs (Finset.subset_insert v hs.toFinset),
      ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v _)]
    exact le_mul_of_one_le_right (zero_le_one.trans (one_le_finiteNorm_cons_one v ![γ]))
      (Finset.one_le_prod₀ fun u _ => one_le_finiteNorm_cons_one u ![γ])
  have hinf : 1 ≤ ∏ w : InfinitePlace K, infiniteNorm2 w (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (one_le_infiniteNorm_cons_one w ![γ])
  unfold relativeLogHeight2
  exact hfin.trans (le_mul_of_one_le_left
    (zero_le_one.trans ((one_le_finiteNorm_cons_one v ![γ]).trans hfin)) hinf)

private def boundedIntegerPolynomials (d C : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-(C : ℤ)) C).image
    fun c => ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)

private theorem card_bounded_integer_polynomials_le (d C : ℕ) :
    (boundedIntegerPolynomials d C).card ≤ (2 * C + 1) ^ (d + 1) := by
  unfold boundedIntegerPolynomials
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private theorem nat_degree_le_of_mem_bounded_polys2 {d C : ℕ} {p : ℤ[X]} (hp : p ∈ boundedIntegerPolynomials d C) :
    p.natDegree ≤ d := by
  unfold boundedIntegerPolynomials at hp
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.mp i.isLt

private theorem mem_bounded_integer_polynomials {d C : ℕ} (p : ℤ[X]) (hIndexWeightEq : p.natDegree ≤ d)
    (hc : ∀ i, |p.coeff i| ≤ C) : p ∈ boundedIntegerPolynomials d C := by
  unfold boundedIntegerPolynomials
  refine Finset.mem_image.mpr ⟨fun i => p.coeff i, ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => abs_le.mp (hc i)
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i)) (d + 1)]
    exact (p.as_sum_range' (d + 1) (Nat.lt_succ_of_le hIndexWeightEq)).symm

open scoped Classical in
private def boundedPolynomialRoots (K : Type) [Field K] (d C : ℕ) : Finset K :=
  (boundedIntegerPolynomials d C).biUnion fun p => (p.map (algebraMap ℤ K)).roots.toFinset

private theorem card_bounded_polynomial_roots_le (d C : ℕ) :
    (boundedPolynomialRoots K d C).card ≤ (2 * C + 1) ^ (d + 1) * d := by
  classical
  unfold boundedPolynomialRoots
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ d fun p hp => ?_).trans ?_)
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (nat_degree_le_of_mem_bounded_polys2 hp)))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_bounded_integer_polynomials_le d C)

private theorem mem_bounded_roots_of_small_conjugates {x : K} (hx : IsIntegral ℤ x) (hφ : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 3) :
    x ∈ boundedPolynomialRoots K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K) := by
  classical
  have hMin2 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  refine Finset.mem_biUnion.mpr ⟨minpoly ℤ x, mem_bounded_integer_polynomials _ ?_ ?_, ?_⟩
  · rw [← (minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ), ← hMin2]
    exact minpoly.natDegree_le x
  · intro i
    have hb := Embeddings.coeff_bdd_of_norm_le (A := ℂ) hφ i
    rw [hMin2, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at hb
    have h3 : max (3 : ℝ) 1 = 3 := by norm_num
    rw [h3] at hb
    have hch : (((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℕ) : ℝ) ≤
        2 ^ Module.finrank ℚ K := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have hr : |((minpoly ℤ x).coeff i : ℝ)| ≤ ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by
      calc |((minpoly ℤ x).coeff i : ℝ)|
          ≤ 3 ^ Module.finrank ℚ K * ((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℝ) :=
            hb
        _ ≤ 3 ^ Module.finrank ℚ K * 2 ^ Module.finrank ℚ K := by gcongr
        _ = ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by push_cast; rw [← mul_pow]; norm_num
    rw [← Int.cast_abs] at hr
    exact_mod_cast hr
  · rw [Multiset.mem_toFinset]
    refine (mem_roots ((minpoly.monic hx).map (algebraMap ℤ K)).ne_zero).mpr ?_
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact minpoly.aeval ℤ x

private theorem pow_sub_eq_one_of_pow_eq {γ : K} (h0 : γ ≠ 0) {a b : ℕ} (hab : a < b)
    (h : γ ^ a = γ ^ b) : γ ^ (b - a) = 1 := by
  have h1 : γ ^ a * γ ^ (b - a) = γ ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, h]
  exact mul_left_cancel₀ (pow_ne_zero _ h0) h1

theorem height_gap_of_not_root_of_unity : NonTorsionHeightLowerBound heightGapDenominator := by
  classical
  intro K _ _ d hd γ hGamma hRoot5
  subst hd
  have hdPos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hhNonneg2 : 0 ≤ formHeight2 ![γ] := form_height_nonneg _
  have hE : (Module.finrank ℚ K : ℝ) * formHeight2 ![γ] =
      Real.log (relativeLogHeight2 (Fin.cons 1 ![γ] : Fin (1 + 1) → K)) := by
    unfold formHeight2 affineHeight2
    rw [mul_div_cancel₀ _ hdPos.ne']
  have hN1 : (1 : ℝ) ≤ (powerCountThreshold (Module.finrank ℚ K) : ℝ) := by
    unfold powerCountThreshold; exact_mod_cast Nat.le_add_left 1 _
  have hC : (heightGapDenominator (Module.finrank ℚ K) : ℝ) * formHeight2 ![γ] =
      2 * ((powerCountThreshold (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight2 ![γ])) := by
    unfold heightGapDenominator; push_cast; ring
  by_cases hint : ∀ v : FinitePlace K, v γ ≤ 1
  ·
    have hInvMem := is_integral_of_finite_place_le_one γ hint
    by_contra hlt
    push_neg at hlt
    have hHeightNonneg13 : 0 ≤ (Module.finrank ℚ K : ℝ) * formHeight2 ![γ] := mul_nonneg hdPos.le hhNonneg2
    have hUpper : (powerCountThreshold (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight2 ![γ])
        ≤ 1 := by
      have := mul_nonneg (zero_le_one.trans hN1) hHeightNonneg13
      linarith
    have hPowBound8 : ∀ k : Fin (powerCountThreshold (Module.finrank ℚ K)), ∀ φ : K →+* ℂ,
        ‖φ (γ ^ ((k : ℕ) + 1))‖ ≤ 3 := by
      intro k φ
      have h1 := max_one_norm_le_exp_height K φ γ
      have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (powerCountThreshold (Module.finrank ℚ K) : ℝ) := by
        exact_mod_cast k.isLt
      rw [map_pow, norm_pow]
      calc ‖φ γ‖ ^ ((k : ℕ) + 1)
          ≤ Real.exp ((Module.finrank ℚ K : ℝ) * formHeight2 ![γ]) ^ ((k : ℕ) + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans h1) _
        _ = Real.exp ((((k : ℕ) + 1 : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight2 ![γ])) := by
            rw [← Real.exp_nat_mul] <;> congr 1 <;> push_cast <;> ring
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hk hHeightNonneg13).trans hUpper)
        _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hinj : Function.Injective
        fun k : Fin (powerCountThreshold (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1) := by
      intro a b hab
      simp only at hab
      by_contra hNonzero
      have hne' : (a : ℕ) ≠ b := fun h => hNonzero (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hab' | hab'
      · exact hRoot5 _ (by omega) (pow_sub_eq_one_of_pow_eq hGamma (by omega) hab)
      · exact hRoot5 _ (by omega) (pow_sub_eq_one_of_pow_eq hGamma (by omega) hab.symm)
    have hcard : powerCountThreshold (Module.finrank ℚ K) ≤
        (boundedPolynomialRoots K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)).card := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ)
        (fun k : Fin (powerCountThreshold (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1))
        (fun k _ => mem_bounded_roots_of_small_conjugates (hInvMem.pow _) (hPowBound8 k)) hinj.injOn
      simpa using this
    have hle := card_bounded_polynomial_roots_le (K := K) (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)
    unfold powerCountThreshold at hcard
    rw [Nat.mul_comm] at hle
    omega
  ·
    push_neg at hint
    obtain ⟨v, hWitness⟩ := hint
    have h2 : (2 : ℝ) ≤ v γ := by
      rw [← FinitePlace.norm_embedding_eq v γ] at hWitness ⊢
      exact FinitePlace.two_le_norm_of_one_lt_norm K _ hWitness
    have hR : (2 : ℝ) ≤ relativeLogHeight2 (Fin.cons 1 ![γ] : Fin (1 + 1) → K) :=
      h2.trans ((finite_place_le_pair_norm v γ).trans (pair_norm_le_relative_height v γ))
    have hlog : Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * formHeight2 ![γ] := by
      rw [hE]
      exact Real.log_le_log (by norm_num) hR
    have hHeightNonneg13 : 0 ≤ (Module.finrank ℚ K : ℝ) * formHeight2 ![γ] := mul_nonneg hdPos.le hhNonneg2
    have hm := mul_le_mul_of_nonneg_right hN1 hHeightNonneg13
    rw [hC]
    linarith [Real.log_two_gt_d9]

end ArithmeticCore.Roth2.Subspace2
