/- Reading edition
Uses vanishing at distinct projective points and homogeneity of iterated binary forms to
derive an evaluation determinant criterion from a linear independence hypothesis.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

public section

namespace ArithmeticResults

open MvPolynomial Finset

private noncomputable def binaryExponent (d e : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e + Finsupp.single 1 (d - e)

private lemma binary_exponent_zero (d e : ℕ) : binaryExponent d e 0 = e := by
  simp [binaryExponent]

private lemma binary_exponent_one (d e : ℕ) : binaryExponent d e 1 = d - e := by
  simp [binaryExponent]

private lemma binary_exponent_of_degree {d : ℕ} {m : Fin 2 →₀ ℕ} (hm : m.degree = d) :
    m 0 < d + 1 ∧ m = binaryExponent d (m 0) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm
  refine ⟨by omega, ?_⟩
  ext i
  fin_cases i
  · simp [binary_exponent_zero]
  · simp only [Fin.mk_one, binary_exponent_one]
    omega

private lemma eval_homogeneous_binary_form {f : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hf : f.IsHomogeneous d)
    (w : Fin 2 → ℚ) :
    eval w f =
      ∑ e ∈ range (d + 1), f.coeff (binaryExponent d e) * (w 0 ^ e * w 1 ^ (d - e)) := by
  have hinj : Set.InjOn (binaryExponent d) (range (d + 1)) := by
    intro a _ b _ h
    simpa [binary_exponent_zero] using DFunLike.congr_fun h 0
  have hsub : f.support ⊆ (range (d + 1)).image (binaryExponent d) := by
    intro m hm
    have hdeg : m.degree = d := by
      by_contra hd
      exact (mem_support_iff.mp hm) (hf.coeff_eq_zero hd)
    obtain ⟨h0, hm0⟩ := binary_exponent_of_degree hdeg
    exact mem_image.2 ⟨m 0, mem_range.2 h0, hm0.symm⟩
  rw [eval_eq', sum_subset hsub fun m _ hm => by simp [notMem_support_iff.mp hm], sum_image hinj]
  refine sum_congr rfl fun e _ => ?_
  simp [Fin.prod_univ_two, binary_exponent_zero, binary_exponent_one]

private lemma binary_form_eq_zero_of_coeffs {f : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hc : ∀ e < d + 1, f.coeff (binaryExponent d e) = 0) : f = 0 := by
  by_contra hfNeZero2
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hfNeZero2
  have hdeg : m.degree = d := by
    by_contra hd
    exact hm (hf.coeff_eq_zero hd)
  obtain ⟨h0, hm0⟩ := binary_exponent_of_degree hdeg
  exact hm (by rw [hm0]; exact hc _ h0)

private lemma binary_form_eq_zero_of_projective_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hf : f.IsHomogeneous d) (w : ι → Fin 2 → ℚ)
    (hcard : Fintype.card ι = d + 1) (hw : ∀ b, w b ≠ 0)
    (hProp : ∀ b b', b ≠ b' → w b 0 * w b' 1 ≠ w b' 0 * w b 1)
    (hZeroTerm : ∀ b, eval (w b) f = 0) : f = 0 := by
  set c : ℕ → ℚ := fun e => f.coeff (binaryExponent d e) with hc
  set p : Polynomial ℚ := ∑ e ∈ range (d + 1), Polynomial.C (c e) * Polynomial.X ^ e with hp
  have hpc : ∀ m, p.coeff m = if m < d + 1 then c m else 0 := by
    intro m
    simp [hp, Polynomial.finsetSum_coeff]
  have hpe : ∀ b, w b 1 ≠ 0 → w b 1 ^ d * p.eval (w b 0 / w b 1) = 0 := by
    intro b hb
    rw [← hZeroTerm b, eval_homogeneous_binary_form hf, hp, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hle : e ≤ d := Nat.lt_succ_iff.mp (mem_range.mp he)
    have hPowBound8 : w b 1 ^ d = w b 1 ^ (d - e) * w b 1 ^ e := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hPowBound8, div_pow, hc]
    field_simp
  have hp0 : p = 0 := by
    set S := univ.filter fun b => w b 1 ≠ 0 with hS
    have hinj : Set.InjOn (fun b => w b 0 / w b 1) S := by
      intro b hb b' hb' h
      by_contra hNonzero
      simp only [hS, mem_coe, mem_filter, mem_univ, true_and] at hb hb'
      exact hProp b b' hNonzero ((div_eq_div_iff hb hb').mp h)
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
      (S.image fun b => w b 0 / w b 1) ?_ ?_
    · rw [card_image_of_injOn hinj]
      by_cases imported_bound_spec : ∀ b, w b 1 ≠ 0
      · have hSumNondeg : S = univ := filter_true_of_mem fun b _ => imported_bound_spec b
        rw [hSumNondeg, card_univ, hcard, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hpc, ite_eq_right_iff]
        omega
      · simp only [not_forall, not_not] at imported_bound_spec
        obtain ⟨b₀, hb₀⟩ := imported_bound_spec
        have hx : w b₀ 0 ≠ 0 := by
          intro h0
          apply hw b₀
          ext i
          fin_cases i <;> simp [h0, hb₀]
        have hcd : c d = 0 := by
          have h := hZeroTerm b₀
          rw [eval_homogeneous_binary_form hf, sum_eq_single d] at h
          · simpa [hb₀, hx, hc] using h
          · intro e he hNonzero
            have : d - e ≠ 0 := by
              have := mem_range.mp he
              omega
            simp [hb₀, this]
          · intro h
            simp at h
        have hsub : univ.erase b₀ ⊆ S := by
          intro b hb
          simp only [hS, mem_filter, mem_univ, true_and]
          intro h1
          exact hProp b b₀ (ne_of_mem_erase hb) (by simp [h1, hb₀])
        have hCardEq : d ≤ S.card := by
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_univ _), card_univ, hcard] at this
          omega
        refine lt_of_lt_of_le (b := (d : WithBot ℕ)) ?_ (WithBot.coe_le_coe.mpr hCardEq)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hpc]
        split_ifs with h
        · rw [show m = d by omega]
          exact hcd
        · rfl
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      have hb1 : w b 1 ≠ 0 := (mem_filter.mp hb).2
      exact (mul_eq_zero.mp (hpe b hb1)).resolve_left (pow_ne_zero _ hb1)
  refine binary_form_eq_zero_of_coeffs hf fun e he => ?_
  have h := congrArg (fun q => Polynomial.coeff q e) hp0
  simp only [hpc, he, ite_true, Polynomial.coeff_zero] at h
  exact h

private lemma homogeneous_of_degree_eq {p : MvPolynomial (Fin 2) ℤ} {m n : ℕ} (h : p.IsHomogeneous m)
    (hmn : m = n) : p.IsHomogeneous n :=
  hmn ▸ h

private lemma intCast_isHomogeneous_zero (z : ℤ) : (z : MvPolynomial (Fin 2) ℤ).IsHomogeneous 0 := by
  convert isHomogeneous_C (Fin 2) z using 1
  simp

private lemma iterate_coordinate_homogeneous (A B : ℤ) (i : ℕ) (c : Fin 2) :
    (iteratedDuplicationForms A B i c).IsHomogeneous (4 ^ i) := by
  induction i generalizing c with
  | zero => fin_cases c <;> simpa [iteratedDuplicationForms] using isHomogeneous_X ℤ _
  | succ i ih =>
    have hU := ih 0
    have hV := ih 1
    have h2 := intCast_isHomogeneous_zero 2
    have h4 := intCast_isHomogeneous_zero 4
    have hAuxBound := intCast_isHomogeneous_zero 8
    have hA := intCast_isHomogeneous_zero A
    have hB := intCast_isHomogeneous_zero B
    push_cast at h2 h4 hAuxBound
    fin_cases c
    · show (duplicationForms A B (iteratedDuplicationForms A B i) 0).IsHomogeneous _
      simp only [duplicationForms, Matrix.cons_val_zero]
      refine ((((homogeneous_of_degree_eq (n := 4 ^ (i + 1)) (hU.pow 4) ?_).sub
        (homogeneous_of_degree_eq (n := 4 ^ (i + 1)) (((h2.mul hA).mul (hU.pow 2)).mul (hV.pow 2))
          ?_)).sub
        (homogeneous_of_degree_eq (n := 4 ^ (i + 1)) (((hAuxBound.mul hB).mul hU).mul (hV.pow 3)) ?_)).add
        (homogeneous_of_degree_eq (n := 4 ^ (i + 1)) ((hA.pow 2).mul (hV.pow 4)) ?_)) <;> ring
    · show (duplicationForms A B (iteratedDuplicationForms A B i) 1).IsHomogeneous _
      simp only [duplicationForms, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine homogeneous_of_degree_eq (n := 4 ^ (i + 1)) ((h4.mul hV).mul
        (((homogeneous_of_degree_eq (n := 3 * 4 ^ i) (hU.pow 3) ?_).add
          (homogeneous_of_degree_eq (n := 3 * 4 ^ i) ((hA.mul hU).mul (hV.pow 2)) ?_)).add
          (homogeneous_of_degree_eq (n := 3 * 4 ^ i) (hB.mul (hV.pow 3)) ?_))) ?_ <;> ring

private lemma sum_three_mul_four_pow (j : ℕ) : ∑ i ∈ range j, 3 * 4 ^ i = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    have := Nat.one_le_pow n 4 (by norm_num)
    omega

private lemma iterate_product_homogeneous (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (duplicationMonomialProduct A B j a).IsHomogeneous (4 ^ j - 1) := by
  have h3 : ∀ i : Fin j, 4 ^ (i : ℕ) * (a i : ℕ) + 4 ^ (i : ℕ) * (3 - (a i : ℕ)) =
      3 * 4 ^ (i : ℕ) := by
    intro i
    have := (a i).isLt
    rw [← mul_add, Nat.add_sub_cancel' (by omega), mul_comm]
  have hsum : ∑ i : Fin j, (4 ^ (i : ℕ) * (a i : ℕ) + 4 ^ (i : ℕ) * (3 - (a i : ℕ))) =
      4 ^ j - 1 := by
    rw [sum_congr rfl fun i _ => h3 i, Fin.sum_univ_eq_sum_range (fun i => 3 * 4 ^ i) j,
      sum_three_mul_four_pow]
  rw [← hsum]
  exact IsHomogeneous.prod _ _ _ fun i _ =>
    ((iterate_coordinate_homogeneous A B i 0).pow _).mul ((iterate_coordinate_homogeneous A B i 1).pow _)

private lemma cast_int_eval_eq_rat_eval (x : Fin 2 → ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    ((eval x p : ℤ) : ℚ) = eval (fun i => (x i : ℚ)) (map (Int.castRingHom ℚ) p) := by
  rw [eval_map, ← eq_intCast (Int.castRingHom ℚ), eval, coe_eval₂Hom, eval₂_comp_left,
    RingHom.comp_id]
  rfl

theorem evaluation_det_of_independence : IndependenceToNonzeroDeterminant := by
  intro hIndependence A B hAB j v hWitness hProp hDetAux4
  set M := duplicationEvaluationMatrix A B j v with hM
  have hdet' : (M.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hDetAux4, map_zero]
  obtain ⟨lam, hLamBound, thetaLevel⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet'
  set s : (Fin j → Fin 4) → MvPolynomial (Fin 2) ℚ :=
    fun a => map (Int.castRingHom ℚ) (duplicationMonomialProduct A B j a) with hs
  have hfNeZero2 : ∑ a, lam a • s a ≠ 0 := by
    intro h
    apply hLamBound
    funext a
    exact Fintype.linearIndependent_iff.mp (hIndependence A B hAB j) lam h a
  have hfh : (∑ a, lam a • s a).IsHomogeneous (4 ^ j - 1) := by
    refine IsHomogeneous.sum _ _ _ fun a _ => ?_
    rw [smul_eq_C_mul]
    exact ((iterate_product_homogeneous A B j a).map _).C_mul _
  refine hfNeZero2 (binary_form_eq_zero_of_projective_eval hfh (fun b i => (v b i : ℚ)) ?_ ?_ ?_ ?_)
  · have := Nat.one_le_pow j 4 (by norm_num)
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  · intro b h
    apply hWitness b
    funext i
    simpa using congrFun h i
  · intro b b' hNonzero h
    exact hProp b b' hNonzero (by exact_mod_cast h)
  · intro b
    have h := congrFun thetaLevel b
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hM, duplicationEvaluationMatrix, Matrix.of_apply,
      Pi.zero_apply, eq_intCast, cast_int_eval_eq_rat_eval] at h
    simpa [map_sum, smul_eval, hs] using h

end ArithmeticResults
