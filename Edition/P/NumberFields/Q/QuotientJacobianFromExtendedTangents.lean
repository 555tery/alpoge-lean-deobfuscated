/- Reading edition
Adjoins equations representing polynomial quotients, extends tangent vectors using the
quotient rule, and derives the quotient logarithmic Jacobian bound from tangent estimates.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V
open ArithmeticCore.V.Vojta (Good Lift Bounded2 Exceptional2 IsTangentData tangentLogMinor QuotientHeightBound)
open Fintype (card)

private def coeffNorm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_eq_sum_of_support_subset {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffNorm P = ∑ a ∈ S, (P.coeff a).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeff_norm_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset (support_add (p := P) (q := Q)),
    coeff_norm_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    coeff_norm_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    simp only [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem coeff_norm_neg3 {σ : Type} (P : MvPolynomial σ ℤ) : coeffNorm (-P) = coeffNorm P := by
  simp [coeffNorm, support_neg, Int.natAbs_neg]

private theorem coeff_norm_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) : coeffNorm (P * X i) = coeffNorm P := by
  unfold coeffNorm
  rw [support_mul_X, Finset.sum_map]
  simp only [addRightEmbedding_apply, coeff_mul_X]

private theorem bounded_mono227 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono227 h hb, hz⟩

private theorem bounded_rename_of_injective34 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : coeffNorm (rename f P) = coeffNorm P := by
    unfold coeffNorm
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  exact (le_of_eq h).trans hP.2

private theorem bounded_mul_X_sub {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (i : σ) (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) : Bounded2 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (Nat.le_succ g))), ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · calc coeffNorm (Q * X i - P) ≤ coeffNorm (Q * X i) + coeffNorm (-P) := by
          rw [sub_eq_add_neg]; exact coeff_norm_add_le _ _
      _ = coeffNorm Q + coeffNorm P := by rw [coeff_norm_mul_X, coeff_norm_neg3]
      _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hQ.2 hP.2
      _ = 2 ^ (g + 1) := by ring

private theorem add_two_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  ((Nat.pow_one (b + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

private theorem two_mul_le_growth5 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private theorem iterate_le_iterate_of_le41 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (by have := add_two_le_growth hG b; omega) h

private theorem succ_mul_one_add_mul_growth_add_le_iterate {G : ℕ → ℕ} (hG : Good G) {g N : ℕ} (h : g ≤ N) :
    (g + 1) * (1 + g * G g) + N ≤ G (G N) := by
  have hGMono : G g ≤ G N := hG.1 h
  have hNM : N + 2 ≤ G N := add_two_le_growth hG N
  have h3 : (G N + 2) ^ 3 ≤ G (G N) :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ G N + 2)).trans (hG.2 (G N))
  have hCubeExpand : (G N + 2) ^ 3 = (G N + 1) * (1 + G N * G N) + G N + (5 * G N * G N + 10 * G N + 7) := by ring
  have hm : (g + 1) * (1 + g * G g) ≤ (G N + 1) * (1 + G N * G N) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul (by omega) hGMono) 1)
  omega

private theorem twice_quotient_stage_bound_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * G ((g + 1) * (1 + g * G g)) ≤ G' g := by
  have h1 : G ((g + 1) * (1 + g * G g)) ≤ G^[3] g := hL.1.1 (by have := succ_mul_one_add_mul_growth_add_le_iterate hL.1 (le_refl g); omega)
  have h2 : 2 * G^[3] g ≤ G^[4] g := two_mul_le_growth5 hL.1 _ |>.trans_eq (Function.iterate_succ_apply' _ _ _).symm
  have h3 := iterate_le_iterate_of_le41 hL.1 (by norm_num : 4 ≤ 99) g
  have h4 := hL.2 g
  omega

private theorem one_add_quotient_height_le_lift (hT : heightRecursionProperties) {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ)
    (F : Type) [Field F] [NumberField F] :
    1 + parameterBound4 (G ((g + 1) * (1 + g * G g))) F ≤ parameterBound4 (G' g) F := by
  obtain ⟨-, hmono, hControl4, -, hmul⟩ := hT F
  set B := G ((g + 1) * (1 + g * G g))
  have hB : 1 ≤ B := by have := add_two_le_growth hL.1 ((g + 1) * (1 + g * G g)); omega
  have h1 : (1 : ℝ) ≤ parameterBound4 B F := (by exact_mod_cast hB : (1 : ℝ) ≤ B).trans (hControl4 B)
  have h2 : ((2 : ℕ) : ℝ) * parameterBound4 B F ≤ parameterBound4 (2 * B) F := hmul B 2
  have h3 : parameterBound4 (2 * B) F ≤ parameterBound4 (G' g) F := hmono _ _ (twice_quotient_stage_bound_le_lift hL g)
  push_cast at h2
  linarith

section Specialization13
variable {σ ν κ : Type}

private def extendVars (σ ν κ : Type) : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

private theorem extend_vars_injective : Function.Injective (extendVars σ ν κ) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩

private theorem sum_eq_sum_old_vars_add_sum_new_vars [Fintype σ] [Fintype ν] [Fintype κ] {R : Type} [AddCommMonoid R] (f : σ ⊕ (ν ⊕ κ) → R) :
    ∑ l, f l = ∑ l, f (extendVars σ ν κ l) + ∑ k, f (.inr (.inr k)) := by
  simp [Fintype.sum_sum_type, extendVars, add_assoc]

private def quotientSystem2 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename (extendVars σ ν κ) (ρ i))
    fun k => rename (extendVars σ ν κ) (q k) * X (.inr (.inr k)) - rename (extendVars σ ν κ) (p k)

private theorem pderiv_new_var_rename_eq_zero (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (extendVars σ ν κ) P) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hm => ?_
  obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ hm
  cases i <;> simp [extendVars] at hi

private theorem tangent_quotient_system2 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {F : Type} [Field F] {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F}
    (hT : IsTangentData ρ x v) (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hWitness : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    IsTangentData (quotientSystem2 ρ p q) (Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u))
      (fun s => Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) := by
  set y : σ ⊕ (ν ⊕ κ) → F := Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)
  have hyx : y ∘ extendVars σ ν κ = x := by
    funext l; cases l <;> rfl
  have hyInr : ∀ k, y (.inr (.inr k)) = u k := fun k => rfl
  have heval : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, aeval y (rename (extendVars σ ν κ) P) = aeval x P := fun P => by
    rw [aeval_rename, hyx]
  have hPderivRename : ∀ l (P : MvPolynomial (σ ⊕ ν) ℤ),
      pderiv (extendVars σ ν κ l) (rename (extendVars σ ν κ) P) = rename (extendVars σ ν κ) (pderiv l P) :=
    fun l P => pderiv_rename extend_vars_injective l P
  have hPderivNew : ∀ (l : σ ⊕ ν) (k : κ),
      pderiv (extendVars σ ν κ l) (X (.inr (.inr k)) : MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ) = 0 := fun l k =>
    pderiv_X_of_ne (by cases l <;> simp [extendVars])
  have hnew : ∀ k k', aeval y (pderiv (.inr (.inr k)) (quotientSystem2 ρ p q (.inr k'))) =
      if k' = k then aeval x (q k) else 0 := fun k k' => by
    by_cases h : k' = k
    · subst h; simp [quotientSystem2, pderiv_new_var_rename_eq_zero, heval]
    · simp [quotientSystem2, pderiv_new_var_rename_eq_zero, h, pderiv_X_of_ne (fun e => h (Sum.inr_injective (Sum.inr_injective e)))]
  refine ⟨fun i => ?_, ?_, fun s t => hT.2.2.1 s t, fun s i => ?_⟩
  · cases i with
    | inl i => simp [quotientSystem2, heval, hT.1 i]
    | inr k => simp [quotientSystem2, heval, hyInr, (hu k).2]
  · let C : Matrix κ ν F := Matrix.of fun k j => aeval y (pderiv (.inr (.inl j)) (quotientSystem2 ρ p q (.inr k)))
    have hJacEq : (Matrix.of fun i j => aeval y (pderiv (.inr j) (quotientSystem2 ρ p q i))) =
        Matrix.fromBlocks (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))) 0 C
          (Matrix.diagonal fun k => aeval x (q k)) := by
      ext i j
      rcases i with i | k <;> rcases j with j | j
      · exact (congrArg (aeval y) (hPderivRename (.inr j) (ρ i))).trans (heval _)
      · simp [quotientSystem2, pderiv_new_var_rename_eq_zero]
      · rfl
      · rw [Matrix.of_apply, hnew, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
        by_cases h : k = j
        · subst h; simp
        · simp [h]
    rw [hJacEq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.mpr fun k _ => (hu k).1)
  · rw [sum_eq_sum_old_vars_add_sum_new_vars]
    cases i with
    | inl i =>
      have h := hT.2.2.2 s i
      simp only [quotientSystem2, Sum.elim_inl, pderiv_new_var_rename_eq_zero, map_zero, mul_zero, Finset.sum_const_zero,
        add_zero, hPderivRename, heval]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      cases l <;> rfl
    | inr k =>
      have hk := hWitness s k
      have hsum : ∑ k', (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (.inr (.inr k')) *
          aeval y (pderiv (.inr (.inr k')) (quotientSystem2 ρ p q (.inr k))) = v' s k * aeval x (q k) := by
        simp only [hnew]
        simp
      rw [hsum]
      have hold' : ∀ l, aeval y (pderiv (extendVars σ ν κ l) (quotientSystem2 ρ p q (.inr k))) =
          aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k)) := fun l => by
        simp [quotientSystem2, hPderivRename, heval, hPderivNew, hyInr]
        ring
      simp only [hold']
      have hElimEmbed : ∀ l, (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (extendVars σ ν κ l) = v s l := by
        intro l; cases l <;> rfl
      simp only [hElimEmbed]
      have : ∑ l, v s l * (aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k))) =
          -∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← hk]
      ring

end Specialization13

theorem quotient_jacobian_of_tangent_bound : QuotientJacobianOfTangentBound := by
  intro hT0 G G' hL hQ hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu hWitness
  classical
  have hCardLe : card κ ≤ g := by omega
  have hgg' : g + 1 ≤ (g + 1) * (1 + g * G g) := Nat.le_mul_of_pos_right _ (by omega)
  have hc : card (σ ⊕ (ν ⊕ κ)) ≤ (g + 1) * (1 + g * G g) := by
    simp only [Fintype.card_sum] at hcard ⊢; omega
  have hb : ∀ i, Bounded2 ((g + 1) * (1 + g * G g)) (quotientSystem2 ρ p q i) := by
    rintro (i | k)
    · exact bounded_mono227 (by omega) (bounded_rename_of_injective34 extend_vars_injective (hρ i))
    · exact bounded_mono227 hgg' (bounded_mul_X_sub _ (bounded_rename_of_injective34 extend_vars_injective (hpq k).1)
        (bounded_rename_of_injective34 extend_vars_injective (hpq k).2))
  rcases hF _ σ (ν ⊕ κ) (quotientSystem2 ρ p q) hc hb F _ _ (tangent_quotient_system2 hT hu hWitness) with hE | hF'
  · exact Or.inl (exceptional_mono ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (twice_quotient_stage_bound_le_lift hL g)) hE)
  refine Or.inr fun a b ha hb' => (hF' (fun w t => .inr (.inr (a w t))) (fun w t => .inr (.inr (b w t))) ha hb').trans ?_
  set d := finrank ℚ F with hd
  set S := ∑ l, logHeight₁ (x l) with hS
  have hdPos : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hu1 : ∀ k, logHeight₁ (u k) ≤ G g * (d + S) := fun k => by
    have h := hQ g F (σ ⊕ ν) x (u k) ⟨p k, q k, (hpq k).1, (hpq k).2, (hu k).1, (hu k).2⟩
    simp only [StatementData.ht, ← Finset.sum_div] at h
    rw [← hd, ← hS] at h
    have h2 : logHeight₁ (u k) / d * d ≤ G g * (1 + S / d) * d := mul_le_mul_of_nonneg_right h hdPos.le
    rw [div_mul_cancel₀ _ hdPos.ne'] at h2
    calc logHeight₁ (u k) ≤ G g * (1 + S / d) * d := h2
      _ = G g * (d + S) := by field_simp
  have hU : ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      S + card κ * (G g * (d + S)) := by
    rw [sum_eq_sum_old_vars_add_sum_new_vars]
    refine add_le_add (le_of_eq ?_) ?_
    · exact Finset.sum_congr rfl fun l _ => by cases l <;> rfl
    · calc ∑ k, logHeight₁ (u k) ≤ ∑ _k : κ, (G g * (d + S) : ℝ) := Finset.sum_le_sum fun k _ => hu1 k
        _ = card κ * (G g * (d + S)) := by simp
  have hm1 : ((1 + card κ * G g : ℕ) : ℝ) * (g + 1) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : (1 + card κ * G g) * (g + 1) ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) hCardLe
      nlinarith
    exact_mod_cast this
  have hCardBound : ((card κ * G g : ℕ) : ℝ) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : card κ * G g ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) hCardLe
      nlinarith
    exact_mod_cast this
  have hθ := mul_le_mul_of_nonneg_left (one_add_quotient_height_le_lift hT0 hL g F) hdPos.le
  set g' := (g + 1) * (1 + g * G g)
  have hpos : (0 : ℝ) < g' + 1 := by positivity
  have hHeightBound : 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      1 / ((g : ℝ) + 1) * S + d := by
    push_cast at hm1 hCardBound
    have h1 : (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      linarith
    have h2 : ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      exact hCardBound
    calc 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l)
        ≤ 1 / ((g' : ℝ) + 1) * ((1 + (card κ : ℝ) * G g) * S + (card κ : ℝ) * G g * d) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) * S + ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) * d := by
          ring
      _ ≤ 1 / ((g : ℝ) + 1) * S + 1 * d :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hS0) (mul_le_mul_of_nonneg_right h2 hdPos.le)
      _ = 1 / ((g : ℝ) + 1) * S + d := by ring
  linarith

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
