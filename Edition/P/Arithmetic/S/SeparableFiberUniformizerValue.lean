/- Reading edition
Proves that x − e has valuation exp(−1) at a place above e when the specialized polynomial
is separable and its leading coefficient remains nonzero.
-/

import P.Arithmetic.S.ShiftedReciprocalMonicModel

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module D
open scoped WithZero

section Helpers

variable {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

private lemma valuation_algebra_map_le_one7 (v : FunctionFieldPlace Ω) (c : AlgNumbers) : v.1 (algebraMap AlgNumbers Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (v.2.2 c hc).le

private lemma valuation_aeval_le_one2 (v : FunctionFieldPlace Ω) {z : Ω} (hz : v.1 z ≤ 1) (q : AlgNumbers[X]) :
    v.1 (aeval z q) ≤ 1 := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using valuation_algebra_map_le_one7 v a
  · rw [map_add]; exact v.1.map_add_le hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, map_mul, aeval_X]
    exact mul_le_one' h hz

private lemma exists_aeval_sub_eval_factor (q : AlgNumbers[X]) (e : AlgNumbers) (z : Ω) :
    ∃ q' : AlgNumbers[X], aeval z q - algebraMap AlgNumbers Ω (q.eval e) = (z - algebraMap AlgNumbers Ω e) * aeval z q' := by
  refine ⟨(q - C (q.eval e)) /ₘ (X - C e), ?_⟩
  have h := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr (show IsRoot (q - C (q.eval e)) e by simp))
  simp only [map_mul, map_sub, aeval_X, aeval_C] at h
  exact h.symm

private lemma aeval_eq_eval_as_polynomial_in_y (F : MvPolynomial (Fin 2) AlgNumbers) (x y : Ω) :
    MvPolynomial.aeval ![x, y] F = (toBivariate4 F).eval₂ (aeval x).toRingHom y := by
  rw [toBivariate4, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · ext c; simp
  · funext i; fin_cases i <;> simp

private lemma aeval_eq_leading_coeff_mul_prod_roots (p : AlgNumbers[X]) (z : Ω) :
    aeval z p = algebraMap AlgNumbers Ω p.leadingCoeff * (p.roots.map fun r => z - algebraMap AlgNumbers Ω r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
  simp [map_multiset_prod, Multiset.map_map]

private lemma exists_eval_sub_specialization_factor (P : AlgNumbers[X][X]) (e : AlgNumbers) (x y : Ω) :
    ∃ h ∈ Algebra.adjoin AlgNumbers ({x, y} : Set Ω), P.eval₂ (aeval x).toRingHom y -
      aeval y (P.map (evalRingHom e)) = (x - algebraMap AlgNumbers Ω e) * h := by
  choose q hq using fun j => exists_aeval_sub_eval_factor (P.coeff j) e x
  have hx : x ∈ Algebra.adjoin AlgNumbers ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin AlgNumbers ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), aeval x (q j) * y ^ j,
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hy _), ?_⟩
  · rw [← Polynomial.aeval_subalgebra_coe (q j) _ ⟨x, hx⟩]; exact Subtype.property _
  · rw [aeval_def, eval₂_map, eval₂_eq_sum_range, eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply, coe_evalRingHom]
    rw [← sub_mul, hq j, mul_assoc]

private lemma exists_eq_exp_neg_nat_of_le_one {t : ℤᵐ⁰} (ht : t ≠ 0) (h1 : t ≤ 1) : ∃ n : ℕ, t = WithZero.exp (-(n : ℤ)) := by
  have hl : WithZero.log t ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log ht]; simpa using h1
  exact ⟨(-WithZero.log t).toNat, by rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log ht]⟩

end Helpers

theorem valuation_sub_eq_exp_neg_one_of_separable {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (F : MvPolynomial (Fin 2) AlgNumbers) (x y : Ω)
    (e : AlgNumbers) (hgen : AlgNumbers⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0)
    (hlead : (toBivariate4 F).leadingCoeff.eval e ≠ 0) (hsep : ((toBivariate4 F).map (evalRingHom e)).Separable)
    (v : FunctionFieldPlace Ω) (hWitness : v.1 (x - algebraMap AlgNumbers Ω e) < 1) :
    v.1 (x - algebraMap AlgNumbers Ω e) = WithZero.exp (-1 : ℤ) := by
  classical
  set u := x - algebraMap AlgNumbers Ω e with huDef
  set A := Algebra.adjoin AlgNumbers ({x, y} : Set Ω) with hADef2
  have hxA : x ∈ A := Algebra.subset_adjoin (by simp)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have hConstantsMem : ∀ c : AlgNumbers, algebraMap AlgNumbers Ω c ∈ A := fun c => Subalgebra.algebraMap_mem A c
  have hvc : ∀ c : AlgNumbers, c ≠ 0 → v.1 (algebraMap AlgNumbers Ω c) = 1 := v.2.2
  have hConstantsValLeOne : ∀ c : AlgNumbers, v.1 (algebraMap AlgNumbers Ω c) ≤ 1 := valuation_algebra_map_le_one7 v
  have hvx : v.1 x ≤ 1 := by
    have : x = algebraMap AlgNumbers Ω e + u := by rw [huDef]; ring
    rw [this]; exact v.1.map_add_le (hConstantsValLeOne e) hWitness.le
  set P := toBivariate4 F with hP
  have hEvalZero : P.eval₂ (aeval x).toRingHom y = 0 := by rw [← aeval_eq_eval_as_polynomial_in_y]; exact hF
  have hCoeffValLeOne : ∀ j, v.1 (aeval x (P.coeff j)) ≤ 1 := fun j => valuation_aeval_le_one2 v hvx _
  have hLeadEvalNeZero : (P.coeff P.natDegree).eval e ≠ 0 := hlead
  have hlc : v.1 (aeval x (P.coeff P.natDegree)) = 1 := by
    obtain ⟨q, hq⟩ := exists_aeval_sub_eval_factor (P.coeff P.natDegree) e x
    have h1 : aeval x (P.coeff P.natDegree) = algebraMap AlgNumbers Ω ((P.coeff P.natDegree).eval e) + u * aeval x q := by
      rw [← hq]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left, hvc _ hLeadEvalNeZero]
    rw [hvc _ hLeadEvalNeZero, v.1.map_mul]
    exact (mul_le_of_le_one_right' (valuation_aeval_le_one2 v hvx q)).trans_lt hWitness
  have hvy : v.1 y ≤ 1 := by
    by_contra hy
    push Not at hy
    have hs := hEvalZero
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hlt : v.1 (∑ j ∈ Finset.range P.natDegree, aeval x (P.coeff j) * y ^ j) < v.1 y ^ P.natDegree := by
      refine v.1.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy))) fun j hj => ?_
      rw [v.1.map_mul, v.1.map_pow]
      exact (mul_le_of_le_one_left' (hCoeffValLeOne j)).trans_lt (pow_lt_pow_right₀ hy (Finset.mem_range.mp hj))
    rw [hs, Valuation.map_neg, v.1.map_mul, v.1.map_pow, hlc, one_mul] at hlt
    exact lt_irrefl _ hlt
  have hValLeOneOnA : ∀ z ∈ A, v.1 z ≤ 1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · rw [h]; exact hvx
      · rw [h]; exact hvy
    | algebraMap c => exact hConstantsValLeOne c
    | add a b _ _ ha hb => exact v.1.map_add_le ha hb
    | mul a b _ _ ha hb => rw [v.1.map_mul]; exact mul_le_one' ha hb

  set specializedPoly := P.map (evalRingHom e) with hPMapDef
  have hLeadingCoeffNeZero : specializedPoly.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hsep.ne_zero
  obtain ⟨h, hHMem, hh⟩ := exists_eval_sub_specialization_factor P e x y
  rw [hEvalZero, zero_sub] at hh
  have hEvalNegMul : aeval y specializedPoly = -(u * h) := by rw [← hh, neg_neg]
  have hEvalValLtOne : v.1 (aeval y specializedPoly) < 1 := by
    rw [hEvalNegMul, Valuation.map_neg, v.1.map_mul]
    exact (mul_le_of_le_one_right' (hValLeOneOnA h hHMem)).trans_lt hWitness
  have hDiffValLeOne : ∀ r : AlgNumbers, v.1 (y - algebraMap AlgNumbers Ω r) ≤ 1 := fun r => by
    rw [sub_eq_add_neg, ← map_neg]; exact v.1.map_add_le hvy (hConstantsValLeOne _)
  obtain ⟨y₀, hy₀, hvw⟩ : ∃ y₀ ∈ specializedPoly.roots, v.1 (y - algebraMap AlgNumbers Ω y₀) < 1 := by
    by_contra hno
    push Not at hno
    have hp : (specializedPoly.roots.map fun r => v.1 (y - algebraMap AlgNumbers Ω r)).prod = 1 :=
      Multiset.prod_eq_one fun a ha => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
        exact le_antisymm (hDiffValLeOne r) (hno r hr)
    rw [aeval_eq_leading_coeff_mul_prod_roots, v.1.map_mul, hvc _ hLeadingCoeffNeZero, one_mul, map_multiset_prod, Multiset.map_map] at hEvalValLtOne
    simp only [Function.comp_def] at hEvalValLtOne
    rw [hp] at hEvalValLtOne
    exact lt_irrefl _ hEvalValLtOne
  set w := y - algebraMap AlgNumbers Ω y₀ with hyEq9
  set isChartPlace := algebraMap AlgNumbers Ω specializedPoly.leadingCoeff * ((specializedPoly.roots.erase y₀).map fun r => y - algebraMap AlgNumbers Ω r).prod
    with hNatDegEq
  have hAevalEq2 : aeval y specializedPoly = w * isChartPlace := by
    rw [aeval_eq_leading_coeff_mul_prod_roots, ← Multiset.cons_erase hy₀, Multiset.map_cons, Multiset.prod_cons, hNatDegEq, hyEq9]
    ring
  have hCofactorMem : isChartPlace ∈ A := by
    refine A.mul_mem (hConstantsMem _) (Subalgebra.multiset_prod_mem _ fun a ha => ?_)
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha
    exact A.sub_mem hyA (hConstantsMem r)
  have hCofactorValOne : v.1 isChartPlace = 1 := by
    rw [hNatDegEq, v.1.map_mul, hvc _ hLeadingCoeffNeZero, one_mul, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    have hRNeRoot : r ≠ y₀ := ((nodup_roots hsep).mem_erase_iff.mp hr).1
    have hyr : y - algebraMap AlgNumbers Ω r = algebraMap AlgNumbers Ω (y₀ - r) + w := by rw [hyEq9, map_sub]; ring
    simp only [Function.comp_apply]
    rw [hyr, Valuation.map_add_eq_of_lt_left, hvc _ (sub_ne_zero.mpr hRNeRoot.symm)]
    rwa [hvc _ (sub_ne_zero.mpr hRNeRoot.symm)]
  have hCofactorNeZero : isChartPlace ≠ 0 := by intro h0; rw [h0, map_zero] at hCofactorValOne; exact zero_ne_one hCofactorValOne
  have hMulCofactorEq : w * isChartPlace = -(u * h) := hAevalEq2.symm.trans hEvalNegMul

  have hDecompose : ∀ z ∈ A, ∃ c : AlgNumbers, ∃ a ∈ A, ∃ b ∈ A, z = algebraMap AlgNumbers Ω c + u * a + w * b := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · exact ⟨e, 1, A.one_mem, 0, A.zero_mem, by rw [h, huDef]; ring⟩
      · exact ⟨y₀, 0, A.zero_mem, 1, A.one_mem, by rw [h, hyEq9]; ring⟩
    | algebraMap c => exact ⟨c, 0, A.zero_mem, 0, A.zero_mem, by ring⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', rfl⟩ := ih'
      exact ⟨c + c', a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', by rw [map_add]; ring⟩
    | mul z z' _ hz' ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', hDecompPrime⟩ := ih'
      refine ⟨c * c', algebraMap AlgNumbers Ω c * a' + a * z', A.add_mem (A.mul_mem (hConstantsMem c) ha') (A.mul_mem ha hz'),
        algebraMap AlgNumbers Ω c * b' + b * z', A.add_mem (A.mul_mem (hConstantsMem c) hb') (A.mul_mem hb hz'), ?_⟩
      rw [hDecompPrime, map_mul]; ring
  have hFractionStep : ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → ∃ c : AlgNumbers, ∃ a' ∈ A, ∃ s' ∈ A, v.1 s' = 1 ∧
      a / s = algebraMap AlgNumbers Ω c + u * (a' / s') := by
    intro a ha s hs hvs
    obtain ⟨c, a₁, ha₁, b₁, hb₁, hADecomp⟩ := hDecompose a ha
    obtain ⟨d, a₂, ha₂, b₂, hb₂, hseq⟩ := hDecompose s hs
    have hα : a * isChartPlace = algebraMap AlgNumbers Ω c * isChartPlace + u * (a₁ * isChartPlace - h * b₁) := by
      rw [hADecomp]; linear_combination b₁ * hMulCofactorEq
    have hσ : s * isChartPlace = algebraMap AlgNumbers Ω d * isChartPlace + u * (a₂ * isChartPlace - h * b₂) := by
      rw [hseq]; linear_combination b₂ * hMulCofactorEq
    have hDenomTermMem : a₂ * isChartPlace - h * b₂ ∈ A := A.sub_mem (A.mul_mem ha₂ hCofactorMem) (A.mul_mem hHMem hb₂)
    have hNumerTermMem : a₁ * isChartPlace - h * b₁ ∈ A := A.sub_mem (A.mul_mem ha₁ hCofactorMem) (A.mul_mem hHMem hb₁)
    have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hvs; exact zero_ne_one hvs
    have hd : d ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at hσ
      have := congrArg v.1 hσ
      rw [Valuation.map_mul v.1 s isChartPlace, hvs, hCofactorValOne, one_mul, Valuation.map_mul] at this
      exact absurd this (ne_of_gt ((mul_le_of_le_one_right' (hValLeOneOnA _ hDenomTermMem)).trans_lt hWitness))
    have hD0 : algebraMap AlgNumbers Ω d ≠ 0 := (_root_.map_ne_zero _).mpr hd
    refine ⟨c / d, algebraMap AlgNumbers Ω d * (a₁ * isChartPlace - h * b₁) - algebraMap AlgNumbers Ω c * (a₂ * isChartPlace - h * b₂),
      A.sub_mem (A.mul_mem (hConstantsMem d) hNumerTermMem) (A.mul_mem (hConstantsMem c) hDenomTermMem), algebraMap AlgNumbers Ω d * isChartPlace * s,
      A.mul_mem (A.mul_mem (hConstantsMem d) hCofactorMem) hs, by rw [v.1.map_mul, v.1.map_mul, hvc d hd, hCofactorValOne, hvs, one_mul, one_mul], ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination (algebraMap AlgNumbers Ω d) * hα - (algebraMap AlgNumbers Ω c) * hσ

  have hPowBound8 : ∀ n : ℕ, ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → a / s ≠ 0 → v.1 (a / s) = WithZero.exp (-(n : ℤ)) →
      ∃ k : ℕ, v.1 (a / s) = v.1 u ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha s hs hvs hz hValAux
    obtain ⟨c, a', ha', s', hs', hvs', heq⟩ := hFractionStep a ha s hs hvs
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_add] at heq
      have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at heq; exact hz heq
      have hz' : a' / s' ≠ 0 := by rintro h0; rw [h0, mul_zero] at heq; exact hz heq
      have hle : v.1 (a' / s') ≤ 1 := by rw [v.1.map_div, hvs', div_one]; exact hValLeOneOnA a' ha'
      obtain ⟨m, hm⟩ := exists_eq_exp_neg_nat_of_le_one ((Valuation.ne_zero_iff _).mpr hz') hle
      obtain ⟨mu, hValEq16⟩ := exists_eq_exp_neg_nat_of_le_one ((Valuation.ne_zero_iff _).mpr hu0) hWitness.le
      have hMuNeZero : mu ≠ 0 := by rintro rfl; rw [hValEq16] at hWitness; simp at hWitness
      have hn : (n : ℤ) = mu + m := by
        rw [heq, v.1.map_mul, hValEq16, hm, ← WithZero.exp_add, WithZero.exp_inj] at hValAux
        omega
      obtain ⟨k, hk⟩ := ih m (by omega) a' ha' s' hs' hvs' hz' hm
      exact ⟨k + 1, by rw [heq, v.1.map_mul, hk, pow_succ, mul_comm]⟩
    · refine ⟨0, ?_⟩
      rw [heq, pow_zero, Valuation.map_add_eq_of_lt_left, hvc c hc]
      rw [hvc c hc, v.1.map_mul, v.1.map_div, hvs', div_one]
      exact (mul_le_of_le_one_right' (hValLeOneOnA a' ha')).trans_lt hWitness
  have hValPow : ∀ g ∈ A, g ≠ 0 → ∃ k : ℕ, v.1 g = v.1 u ^ k := by
    intro g hg hg0
    obtain ⟨n, hn⟩ := exists_eq_exp_neg_nat_of_le_one ((Valuation.ne_zero_iff _).mpr hg0) (hValLeOneOnA g hg)
    simpa using hPowBound8 n g hg 1 A.one_mem (by simp) (by simpa using hg0) (by simpa using hn)
  obtain ⟨π, hπ⟩ := v.2.1 (WithZero.exp (-1 : ℤ))
  have hPiMem : π ∈ AlgNumbers⟮x, y⟯ := hgen ▸ IntermediateField.mem_top
  obtain ⟨g, hg, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hPiMem
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_div, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hTNeZero : t ≠ 0 := by rintro rfl; rw [div_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨i, hi⟩ := hValPow g hg hg0
  obtain ⟨j, hj⟩ := hValPow t ht hTNeZero
  rw [v.1.map_div, hi, hj] at hπ
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hi hj hπ
    rcases i with _ | i
    · rcases j with _ | j
      · simp only [pow_zero, div_one] at hπ
        exact absurd (WithZero.exp_eq_one.mp hπ.symm) (by norm_num)
      · simp at hj; exact absurd hj hTNeZero
    · simp at hi; exact absurd hi hg0
  · obtain ⟨mu, hValEq16⟩ := exists_eq_exp_neg_nat_of_le_one ((Valuation.ne_zero_iff _).mpr hu0) hWitness.le
    rw [hValEq16, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hπ
    simp only [nsmul_eq_mul] at hπ
    have h1 : (mu : ℤ) * ((i : ℤ) - j) = 1 := by linear_combination -hπ
    rw [hValEq16, Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg mu) h1]

end ArithmeticCore.PlaneModel2
