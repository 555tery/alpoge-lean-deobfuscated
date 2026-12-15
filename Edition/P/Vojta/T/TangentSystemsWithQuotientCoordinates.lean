/- Reading edition
Extends a tangent polynomial system by adjoining quotient equations, proves the extended
tangent identities, and controls the additional polynomial sizes and height contributions.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField Height MvPolynomial Module
open Fintype (card)

section MainLemmas2

private theorem bounded_mono110 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem coeff_sum_eq_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem sum_nat_abs_coeff_sub_le2 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [coeff_sum_eq_of_support_subset (P - Q) (support_sub σ P Q),
    coeff_sum_eq_of_support_subset P Finset.subset_union_left, coeff_sum_eq_of_support_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

private theorem coeff_sum_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

private theorem bounded_rename_of_injective18 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem bounded_mul_X_sub {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) (i : σ) : Bounded2 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (sum_nat_abs_coeff_sub_le2 _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [coeff_sum_mul_X, pow_succ]
    have := hP.2
    have := hQ.2
    omega

end MainLemmas2

section Quotients

variable {σ ν κ F : Type} [Field F]

private def includeVariables : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

private theorem include_variables_injective : Function.Injective (includeVariables : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

private def extendCoordinates {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

private theorem extend_comp_embedding {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    extendCoordinates x u ∘ includeVariables = x :=
  funext fun l => by cases l <;> rfl

private theorem aeval_extend_rename (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (extendCoordinates x u) (rename includeVariables P) = aeval x P := by
  rw [aeval_rename, extend_comp_embedding]

private theorem aeval_extend_pderiv_rename (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (extendCoordinates x u) (pderiv (includeVariables l) (rename includeVariables P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename include_variables_injective, aeval_extend_rename]

private theorem pderiv_new_var_rename_eq_zero (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (includeVariables : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [includeVariables] at hl

private theorem tangent_sum_extend_rename [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, extendCoordinates v v' l * aeval (extendCoordinates x u) (pderiv l (rename includeVariables P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, pderiv_new_var_rename_eq_zero, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (aeval_extend_pderiv_rename x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (aeval_extend_pderiv_rename x u (.inr j) P))

private def quotientSystem (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename includeVariables (ρ i))
    fun k => rename includeVariables (q k) * X (.inr (.inr k)) - rename includeVariables (p k)

private theorem tangent_quotient_system [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : IsTangentData ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    IsTangentData (quotientSystem ρ p q) (extendCoordinates x u) fun s => extendCoordinates (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (aeval_extend_rename x u _).trans (hT.1 i)
    · simp only [quotientSystem, Sum.elim_inr, map_sub, map_mul, aeval_extend_rename, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (extendCoordinates x u) (pderiv (.inr j) (quotientSystem ρ p q i))
    have hTopLeftBlock : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact aeval_extend_pderiv_rename x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, quotientSystem, pderiv_new_var_rename_eq_zero]
    have hBottomRightBlock : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, quotientSystem, pderiv_new_var_rename_eq_zero, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [aeval_extend_rename]
    rw [← Matrix.fromBlocks_toBlocks M, hTopLeftBlock, h12, hBottomRightBlock, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (tangent_sum_extend_rename x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (extendCoordinates x u) (pderiv l (quotientSystem ρ p q (.inr k))) =
          aeval (extendCoordinates x u) (pderiv l (rename includeVariables (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (extendCoordinates x u) (pderiv l (rename includeVariables (p k))) := by
        intro l
        simp only [quotientSystem, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (extendCoordinates x u)), map_zero,
          mul_ite, mul_one, mul_zero, aeval_extend_rename, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [extendCoordinates, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        tangent_sum_extend_rename]
      simp only [extendCoordinates, Sum.elim_inr]
      linear_combination h

end Quotients

section SelectionBounds

private def quotientSystemBound (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + g * G g) + 2

private theorem quotient_bound_add_le_growth_twice {G : ℕ → ℕ} (hG : Good G) (g d : ℕ) :
    quotientSystemBound G g + d ≤ G (G (g + d)) := by
  set a := G (g + d)
  have hb : g + d + 2 ≤ a := (Nat.le_self_pow (by omega) _).trans (hG.2 _)
  have hg : (g + 1) * (1 + g * G g) ≤ (a + 1) * (1 + a * a) :=
    Nat.mul_le_mul (by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (hG.1 (by omega : g ≤ g + d))) 1)
  calc quotientSystemBound G g + d ≤ (a + 2) ^ 3 := by
        unfold quotientSystemBound
        nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem two_mul_le_growth4 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b ≤ G b := by
  have : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem growth_iterate_mono_index {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun c => (Nat.le_mul_of_pos_left c two_pos).trans
    (two_mul_le_growth4 hG c)) h b

private theorem absorb_quotient_height_sum {S U A d L C C' : ℝ} {g n : ℕ} (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hd : 0 ≤ d) (hL : 1 ≤ L) (hU : U ≤ g * A * (d + S)) (hn : (g + 1) * (1 + g * A) ≤ n + 1)
    (hC : C + d ≤ C') : 1 / (n + 1) * (S + U) + C * L ≤ 1 / (g + 1) * S + C' * L := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have h1 : 1 / (n + 1) * (S + U) ≤ 1 / (g + 1) * S + d := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN]
    have e : 1 / (g + 1) * S * ((g + 1) * (1 + g * A)) = S * (1 + g * A) := by
      field_simp
    have m : 1 / (g + 1) * S * ((g + 1) * (1 + g * A)) ≤ 1 / (g + 1) * S * (n + 1) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hn hd, mul_nonneg (mul_nonneg (Nat.cast_nonneg g) hA) hd]
  nlinarith [mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ L)]

end SelectionBounds

theorem quotient_bound_of_tangent_estimates : QuotientJacobianOfTangentBound := by
  intro G G' hGG' hGrowth6 hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu hv'
  classical
  have hG := hGG'.1
  set n := quotientSystemBound G g
  have hgn : g + 1 ≤ n := by
    have := Nat.le_mul_of_pos_right (g + 1) (by positivity : 0 < 1 + g * G g)
    simp only [n, quotientSystemBound]
    omega
  have hSumCardLe : card (σ ⊕ (ν ⊕ κ)) ≤ n := by
    simp only [Fintype.card_sum] at hcard ⊢
    omega
  have hRhoBound2 : ∀ i, Bounded2 n (quotientSystem ρ p q i) := by
    rintro (i | k)
    · exact bounded_mono110 (by omega) (bounded_rename_of_injective18 include_variables_injective (hρ i))
    · exact bounded_mono110 hgn (bounded_mul_X_sub (bounded_rename_of_injective18 include_variables_injective (hpq k).1)
        (bounded_rename_of_injective18 include_variables_injective (hpq k).2) _)
  rcases hF n σ (ν ⊕ κ) (quotientSystem ρ p q) hSumCardLe hRhoBound2 F (extendCoordinates x u) _
    (tangent_quotient_system hT hu hv') with ⟨H, hH, hb, hz⟩ | hI
  · refine .inl ⟨H, hH, bounded_mono110 ?_ hb, hz⟩
    calc G n ≤ G^[3] g := hG.1 (quotient_bound_add_le_growth_twice hG g 0)
      _ ≤ G^[99] g := growth_iterate_mono_index hG (by norm_num) g
      _ ≤ G' g := hGG'.2 g
  refine .inr fun a b ha hb => (hI (fun w s => .inr (.inr (a w s)))
    (fun w s => .inr (.inr (b w s))) ha hb).trans ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (extendCoordinates x u l) =
      ∑ l, logHeight₁ (x l) + ∑ k, logHeight₁ (u k) := by
    simp only [Fintype.sum_sum_type, extendCoordinates, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  have hk : ∀ k, logHeight₁ (u k) ≤ G g * (finrank ℚ F + ∑ l, logHeight₁ (x l)) := by
    intro k
    have h := hGrowth6 g F (σ ⊕ ν) x (u k) ⟨p k, q k, (hpq k).1, (hpq k).2, (hu k).1, (hu k).2⟩
    simp only [ht, ← Finset.sum_div] at h
    rw [div_le_iff₀ hd] at h
    calc _ ≤ _ := h
      _ = _ := by field_simp
  have hU : ∑ k, logHeight₁ (u k) ≤
      g * (G g : ℝ) * (finrank ℚ F + ∑ l, logHeight₁ (x l)) := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]
    have : (card κ : ℝ) ≤ g := by
      simp only [Fintype.card_sum] at hcard
      exact_mod_cast (by omega : card κ ≤ g)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set d := finrank ℚ F
  have hC : G (n + d) + d ≤ G' (g + d) := by
    have h3 : G (n + d) ≤ G^[3] (g + d) := hG.1 (quotient_bound_add_le_growth_twice hG g d)
    have h0 : d ≤ G^[3] (g + d) := by
      have := growth_iterate_mono_index hG (Nat.zero_le 3) (g + d)
      rw [Function.iterate_zero_apply] at this
      omega
    calc G (n + d) + d ≤ 2 * G^[3] (g + d) := by omega
      _ ≤ G^[4] (g + d) := (two_mul_le_growth4 hG _).trans   (Function.iterate_succ_apply' G 3 _).ge
      _ ≤ G^[99] (g + d) := growth_iterate_mono_index hG            (by norm_num) _
      _ ≤ G' (g + d) := hGG'.2 _
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [hsum]
  exact absorb_quotient_height_sum (by positivity) (by positivity) hd.le hL hU
    (by exact_mod_cast (by simp only [n, quotientSystemBound]; omega)) (by exact_mod_cast hC)

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
