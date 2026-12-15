/- Reading edition
Combines height estimates for linear systems, homogeneous polynomial relations, and
torsion sampling to obtain bounded coefficients for theta relations with a nonvanishing
partial derivative.
-/

import P.Periods.T.ThetaSectionsAndTorsionNonvanishing

namespace Reduction24.BoxCounting

open Height Matrix Module

variable {L : Type} [Field L] [NumberField L]

theorem logHeight_prod_le_sum {α : Type} [Fintype α] {ι : Type} [Finite ι] (x : α → ι → L) :
    logHeight (fun I : α → ι => ∏ a, x a (I a)) ≤ ∑ a, logHeight (x a) := by
  by_cases h : ∀ a, x a ≠ 0
  · exact (logHeight_fun_prod_eq (ι := fun _ => ι) h).le
  · obtain ⟨a, ha⟩ := not_forall.1 h
    have e : (fun I : α → ι => ∏ a, x a (I a)) = 0 :=
      funext fun I => Finset.prod_eq_zero (Finset.mem_univ a) (congrFun (not_not.1 ha) _)
    rw [e, logHeight_zero]
    exact Finset.sum_nonneg fun a _ => logHeight_nonneg _

theorem log_height_uncurry_le_sum2 {α : Type} [Fintype α] {ι : Type} [Finite ι] (x : α → ι →
    L) (hx : ∀ a, ∃ j, x a j = 1) :
    logHeight (fun s : α × ι => x s.1 s.2) ≤ ∑ a, logHeight (x a) := by
  classical
  choose j hj using hx
  refine le_trans (le_of_eq ?_)
    ((logHeight_comp_le (fun s : α × ι => Function.update j s.1 s.2) _).trans (logHeight_prod_le_sum x))
  congr 1
  funext s
  rw [Function.comp_apply, Finset.prod_eq_single s.1 (fun b _ hb => by
    rw [Function.update_of_ne hb, hj]) (by simp),
    Function.update_self]

private theorem log_height_eq_zero_of_cube_eq_self2 {ι : Type} [Finite ι] {x : ι → L} (hx : x ^ 3 = x) :
    logHeight x = 0 := by
  have e := logHeight_pow x 3
  rw [hx, Nat.cast_ofNat] at e
  linarith

theorem log_height_adjugate_column_le {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n L) (j : n) :
    logHeight (fun m => B.adjugate m j) ≤ Fintype.card n * Fintype.card n * finrank ℚ L + ∑ i,
      logHeight (B i) := by
  let A : n × Equiv.Perm n → L := fun s => if s.2 j = s.1 then ((s.2.sign : ℤ) : L) else 0
  let T : Equiv.Perm n → L := fun σ => ∏ i, B.updateRow j 1 i (σ i)
  have e : (fun m => B.adjugate m j) = fun m => ∑ σ, A (m, σ) * T σ := funext fun m => by
    rw [adjugate_apply, ← det_transpose, det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [A, T, transpose_apply]
    split_ifs with h
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases eq_or_ne i j with rfl | hi
      · simp [h]
      · simp [hi]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h]), mul_zero, zero_mul]
  have hA : logHeight A = 0 := log_height_eq_zero_of_cube_eq_self2 <| funext fun s => by
    simp only [A, Pi.pow_apply]
    split_ifs
    · rcases Int.units_eq_one_or s.2.sign with h | h <;> rw [h] <;> norm_num
    · norm_num
  have hT : logHeight T ≤ ∑ i, logHeight (B i) := by
    refine ((logHeight_comp_le (fun σ : Equiv.Perm n => (σ : n → n)) _).trans
      (logHeight_prod_le_sum fun i => B.updateRow j 1 i)).trans (Finset.sum_le_sum fun i _ => ?_)
    rcases eq_or_ne i j with rfl | hi
    · rw [updateRow_self, logHeight_one]
      exact logHeight_nonneg _
    · rw [updateRow_ne hi]
  have hn : Real.log (Nat.card (Equiv.Perm n)) ≤ Fintype.card n * Fintype.card n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    refine (Real.log_le_log (Nat.cast_pos.2 (Nat.factorial_pos _))
      (Nat.cast_le.2 (Nat.factorial_le_pow _))).trans ?_
    rw [Nat.cast_pow, Real.log_pow]
    gcongr
    exact Real.log_le_self (Nat.cast_nonneg _)
  have h := logHeight_linearMap_apply_le A T
  rw [NumberField.totalWeight_eq_finrank, hA] at h
  rw [e]
  nlinarith [Nat.cast_nonneg (α := ℝ) (finrank ℚ L)]

omit [NumberField L] in
private theorem exists_basis_extension {n Λ : Type} [Fintype n] [DecidableEq n] (r : Λ → n → L) :
    ∃ B : Matrix n n L, B.det ≠ 0 ∧ (∀ j, B j ∈ Set.range r ∨ ∃ m, B j = Pi.single m 1) ∧
      ∀ l, r l ∈ Submodule.span L (Set.range r ∩ Set.range B) := by
  obtain ⟨s, hs, hLinIndep13, hli⟩ := exists_linearIndependent L (Set.range r)
  have ht : ⊤ ≤ Submodule.span L (s ∪ Set.range (Pi.basisFun L n)) :=
    (Pi.basisFun L n).span_eq.ge.trans (Submodule.span_mono Set.subset_union_right)
  let b := Basis.extendLe (K := L) hli Set.subset_union_left ht
  let c := b.reindex (b.indexEquiv (Pi.basisFun L n))
  have hc : Set.range c = Set.range b := b.range_reindex _
  refine ⟨of c, ?_, fun j => ?_, fun l => ?_⟩
  · exact ((isUnit_iff_isUnit_det _).1
      (linearIndependent_rows_iff_isUnit.1 c.linearIndependent)).ne_zero
  · refine (Basis.extendLe_subset hli Set.subset_union_left ht (hc ▸ Set.mem_range_self j)).imp
      (fun h => hs h) ?_
    rintro ⟨m, hm⟩
    exact ⟨m, hm.symm.trans (Pi.basisFun_apply _ _ _)⟩
  · refine Submodule.span_mono (Set.subset_inter hs ?_) (hLinIndep13 ▸ Submodule.subset_span
      (Set.mem_range_self l))
    exact (Basis.subset_extendLe hli Set.subset_union_left ht).trans hc.ge

theorem exists_bounded_kernel_separator {n Λ : Type} [Fintype n] (i : L →+* ℂ) (r : Λ → n →
    L) {h : ℝ} (h0 : 0 ≤ h)
    (hr : ∀ l, logHeight (r l) ≤ h) (c w : n → ℂ) (hw : ∀ l, ∑ m, w m * i (r l m) = 0) (hc : ∑ m,
      w m * c m ≠ 0) :
    ∃ v : n → L, (∀ l, ∑ m, v m * r l m = 0) ∧ ∑ m, i (v m) * c m ≠ 0 ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card n * (Fintype.card n * finrank ℚ L + h) := by
  classical
  obtain ⟨B, hB, hB2, hLinIndep13⟩ := exists_basis_extension r
  have e : (c ᵥ* B.adjugate.map i) ⬝ᵥ (B.map i *ᵥ w) = i B.det * ∑ m, w m * c m := by
    rw [← dotProduct_mulVec, mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, smul_one_eq_diagonal,
      diagonal_map (map_zero i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [mulVec_diagonal]; ring
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (e.trans_ne (mul_ne_zero ((map_ne_zero i).2 hB) hc))
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hj
  obtain ⟨m₀, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have hm₀ : B.adjugate m₀ j ≠ 0 := (map_ne_zero i).1 (right_ne_zero_of_mul hm)
  have kill : ∀ x ∈ Submodule.span L (Set.range r ∩ Set.range B),
    x ⬝ᵥ (fun m => B.adjugate m j) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨l, hl⟩, k, rfl⟩ := hx
      have hk : k ≠ j := by
        rintro rfl
        refine h2 (Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (hw l))
        rw [hl, mul_comm]
        rfl
      exact (congrFun (congrFun (mul_adjugate B) k) j).trans (by simp [hk])
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  refine ⟨(B.adjugate m₀ j)⁻¹ • fun m => B.adjugate m j, fun l => ?_, ?_, ⟨m₀, inv_mul_cancel₀ hm₀⟩,
    ?_⟩
  · change _ ⬝ᵥ r l = 0
    rw [smul_dotProduct, dotProduct_comm, kill _ (hLinIndep13 l), smul_zero]
  · refine Eq.trans_ne ?_ (mul_ne_zero ((map_ne_zero i).2 (inv_ne_zero hm₀)) h1)
    simp only [vecMul, dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, map_apply]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [logHeight_smul_eq_logHeight _ (inv_ne_zero hm₀)]
    have hs : ∑ k, logHeight (B k) ≤ ∑ _k : n, h := Finset.sum_le_sum fun k _ => by
      rcases hB2 k with ⟨l, hl⟩ | ⟨m, hm⟩
      · exact hl ▸ hr l
      · rw [hm, log_height_eq_zero_of_cube_eq_self2 (funext fun a => by simp [Pi.single_apply])]
        exact h0
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    linarith [log_height_adjugate_column_le B j]

end Reduction24.BoxCounting

namespace Reduction24.BoxCounting

open MvPolynomial Matrix

variable {A ι κ : Type}

def HasSimultaneousNonvanishing (p : A → ι → ℂ) : Prop := ∀ (τ : Type) [Finite τ] (H : τ → MvPolynomial ι ℂ),
  (∀ t, (∃ n, (H t).IsHomogeneous n) ∧ ∃ a, eval (p a) (H t) ≠ 0) → ∃ a, ∀ t, eval (p a) (H t) ≠ 0

theorem sum_pderiv_rename2 [Fintype ι] [Fintype κ] (f : κ → ι) (x v : ι → ℂ) (Q : MvPolynomial κ ℂ) :
    ∑ b, eval x (pderiv b (rename f Q)) * v b = ∑ i, eval (x ∘ f) (pderiv i Q) * v (f i) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, pderiv_mul, map_add, eval_X, add_mul, Finset.sum_add_distrib,
      pderiv_X, eval_rename,
      Function.comp_apply]
    congr 1
    · simp only [mul_right_comm _ (x (f i)), ← Finset.sum_mul, hp]
    · simp [Pi.single_apply, apply_ite]

private theorem exists_eq_C_of_homogeneous_zero {Q : MvPolynomial κ ℂ} (hQ : Q.IsHomogeneous 0) :
    ∃ c, Q = C c :=
  ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hQ)⟩

private theorem exists_vanishing_with_nonzero_derivative [Fintype κ] [Nonempty A] (q : A → κ → ℂ) (n : ℕ) :
    ∀ Q : MvPolynomial κ ℂ, Q ≠ 0 → Q.IsHomogeneous n → (∀ a, eval (q a) Q = 0) →
      ∃ (R : MvPolynomial κ ℂ) (m : ℕ) (i : κ), R.IsHomogeneous m ∧ (∀ a, eval (q a) R = 0) ∧
        ∃ a, eval (q a) (pderiv i R) ≠ 0 := by
  induction n with
  | zero =>
    intro Q h0 hQ hWitness
    obtain ⟨c, rfl⟩ := exists_eq_C_of_homogeneous_zero hQ
    have hc := hWitness (Classical.arbitrary A)
    rw [eval_C] at hc
    exact absurd (by rw [hc, C_0]) h0
  | succ n ih =>
    intro Q h0 hQ hWitness
    obtain ⟨i, hi⟩ : ∃ i, pderiv i Q ≠ 0 := by
      by_contra! h
      have e := hQ.sum_X_mul_pderiv
      simp only [h, mul_zero, Finset.sum_const_zero] at e
      exact h0 ((smul_eq_zero.1 e.symm).resolve_left n.succ_ne_zero)
    by_cases h : ∀ a, eval (q a) (pderiv i Q) = 0
    · exact ih _ hi hQ.pderiv h
    · exact ⟨Q, _, i, hQ, hWitness, not_forall.1 h⟩

theorem exists_algebraically_independent_selection [Fintype ι] [Fintype κ] [DecidableEq κ] {p : A → ι → ℂ} (F : A →
    Matrix ι κ ℂ) (hp : HasSimultaneousNonvanishing p)
    (kernel : ∀ n (Q : MvPolynomial ι ℂ), Q.IsHomogeneous n → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * F a b j = 0)
    (rank : ∀ a, ∃ f : κ → ι, ((F a).submatrix f id).det ≠ 0) :
    ∃ f : κ → ι, ∀ (Q : MvPolynomial κ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) →
      Q = 0 := by
  by_contra! h
  have : Nonempty A := (hp Empty (fun t => t.elim) fun t => t.elim).nonempty
  choose Q n h1 h2 h3 using h
  choose R m i hR hWitness hd using fun f => exists_vanishing_with_nonzero_derivative (fun a => p a ∘ f) _ _ (h3 f) (h1 f)
    (h2 f)
  obtain ⟨a, ha⟩ := hp (κ → ι) (fun f => rename f (pderiv (i f) (R f))) fun f =>
    ⟨⟨_, (hR f).pderiv.rename_isHomogeneous⟩, by simpa only [eval_rename] using hd f⟩
  obtain ⟨f, hf⟩ := rank a
  refine hf (exists_vecMul_eq_zero_iff.1
    ⟨fun j => eval (p a ∘ f) (pderiv j (R f)), fun e => ha f ?_, funext fun j => ?_⟩)
  · rw [eval_rename]
    exact congrFun e (i f)
  · have e := kernel _ _ (hR f).rename_isHomogeneous (fun a => by
      rw [eval_rename]; exact hWitness f a) a j
    rw [sum_pderiv_rename2 f (p a) fun b => F a b j] at e
    exact e

private theorem exists_rename_some_of_pderiv_none_zero {Q : MvPolynomial (Option κ) ℂ}
    (h : pderiv none Q = 0) :
    ∃ R, rename some R = Q := by
  classical
  refine exists_rename_eq_of_vars_subset_range Q some (Option.some_injective _) fun x hx => ?_
  rcases x with _ | x
  · obtain ⟨d, hd, hx⟩ := (mem_vars_iff_mem_support _).1 hx
    have e := coeff_pderiv (i := none) Q (d - Finsupp.single none 1)
    rw [h, tsub_add_cancel_of_le
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hx)))] at e
    exact absurd e.symm (mul_ne_zero (mem_support_iff.1 hd) (Nat.cast_add_one_ne_zero _))
  · exact ⟨x, rfl⟩

theorem exists_relation_pderiv_none_ne_zero {q : A → Option κ → ℂ} (hq : HasSimultaneousNonvanishing q) (i : κ)
    (free : ∀ (Q : MvPolynomial κ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (q a ∘ some) Q = 0) →
      Q = 0) (n : ℕ) :
    ∀ Q : MvPolynomial (Option κ) ℂ, Q ≠ 0 → Q.IsHomogeneous n → (∀ a, eval (q a) Q = 0) →
      ∃ R : MvPolynomial (Option κ) ℂ, R.IsHomogeneous n ∧ (∀ a, eval (q a) R = 0) ∧
        ∃ a, eval (q a) (pderiv none R) ≠ 0 := by
  have key : ∀ n (Q : MvPolynomial (Option κ) ℂ), Q ≠ 0 → Q.IsHomogeneous n →
    (∀ a, eval (q a) Q = 0) →
      pderiv none Q ≠ 0 := fun n Q h0 hQ hWitness h => by
    obtain ⟨R, rfl⟩ := exists_rename_some_of_pderiv_none_zero h
    rw [free R n ((IsHomogeneous.rename_isHomogeneous_iff (Option.some_injective _)).1 hQ)
      fun a => by simpa only [eval_rename] using hWitness a] at h0
    exact h0 (map_zero _)
  induction n with
  | zero =>
    intro Q h0 hQ hWitness
    obtain ⟨c, rfl⟩ := exists_eq_C_of_homogeneous_zero hQ
    exact absurd pderiv_C (key 0 _ h0 hQ hWitness)
  | succ n ih =>
    intro Q h0 hQ hWitness
    by_cases h : ∀ a, eval (q a) (pderiv none Q) = 0
    · obtain ⟨R, hR, hw, hd⟩ := ih _ (key _ Q h0 hQ hWitness) hQ.pderiv h
      have hX : ∃ a, eval (q a) (X (some i)) ≠ 0 := by
        by_contra! hX
        exact X_ne_zero i (free (X i) 1 (isHomogeneous_X _ _) fun a => by simpa using hX a)
      obtain ⟨a, ha⟩ := hq Bool (fun t => cond t (X (some i)) (pderiv none R)) <| by
        rintro (_ | _)
        exacts [⟨⟨_, hR.pderiv⟩, hd⟩, ⟨⟨_, isHomogeneous_X _ _⟩, hX⟩]
      refine ⟨R * X (some i), hR.mul (isHomogeneous_X _ _), fun a => by simp [hw a], a, ?_⟩
      rw [pderiv_mul, pderiv_X_of_ne (by simp), mul_zero, add_zero, map_mul]
      exact mul_ne_zero (ha false) (ha true)
    · exact ⟨Q, hQ, hWitness, not_forall.1 h⟩

theorem exists_independent_homogeneous_family [Fintype κ] (t : ℕ) :
    ∃ P : (κ → Fin (t + 1)) → MvPolynomial (Option κ) ℂ,
    (∀ u, (P u).IsHomogeneous (Fintype.card κ * t)) ∧ LinearIndependent ℂ P := by
  let s : (κ → Fin (t + 1)) → Option κ →₀ ℕ := fun u =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim (∑ i, (t - u i)) fun i => u i
  refine ⟨basisMonomials _ ℂ ∘ s, fun u => ?_,
    (basisMonomials _ ℂ).linearIndependent.comp s fun u v h => ?_⟩
  · rw [coe_basisMonomials]
    refine isHomogeneous_monomial _ ?_
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    change ∑ i, (t - u i) + ∑ i, (u i : ℕ) = _
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (u i).is_le]
    simp
  · exact funext fun i => Fin.ext (DFunLike.congr_fun h (some i))

theorem exists_relation_of_dependent_evals {τ : Type} [Fintype τ] (q : A → κ → ℂ) {P : τ →
    MvPolynomial κ ℂ} {n : ℕ}
    (hP : ∀ u, (P u).IsHomogeneous n) (hi : LinearIndependent ℂ P)
    (hd : ¬ LinearIndependent ℂ fun u a => eval (q a) (P u)) :
    ∃ Q : MvPolynomial κ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous n ∧ ∀ a, eval (q a) Q = 0 := by
  obtain ⟨c, hc, u, hu⟩ := Fintype.not_linearIndependent_iff.1 hd
  refine ⟨∑ u, c u • P u, fun h => hu (Fintype.linearIndependent_iff.1 hi c h u),
    IsHomogeneous.sum _ _ _ fun u _ => (homogeneousSubmodule κ ℂ n).smul_mem _ (hP u), fun a => ?_⟩
  simpa using congrFun hc a

theorem exists_monomial_expansion5 [Fintype κ] (d : ℕ) : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous d →
    ∃ ρ : (Fin d → κ) → ℂ, Q = ∑ m, C (ρ m) * ∏ j, X (m j) := by
  induction d with
  | zero =>
    intro Q hQ
    obtain ⟨c, rfl⟩ := exists_eq_C_of_homogeneous_zero hQ
    exact ⟨fun _ => c, by simp⟩
  | succ d ih =>
    intro Q hQ
    choose ρ hρ using fun i => ih (pderiv i Q) hQ.pderiv
    refine ⟨fun m => ((d + 1 : ℕ) : ℂ)⁻¹ * ρ (m 0) (Fin.tail m), ?_⟩
    have e : Q = C ((d + 1 : ℕ) : ℂ)⁻¹ * ∑ i, X i * pderiv i Q := by
      rw [hQ.sum_X_mul_pderiv, nsmul_eq_mul, ← mul_assoc,
        ← map_natCast (C : ℂ →+* MvPolynomial κ ℂ), ← C_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.succ_ne_zero), C_1, one_mul]
    rw [e, ← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hρ i, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, C_mul]
    change _ = C _ * C (ρ i m) * _
    ring

end Reduction24.BoxCounting

section

open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open MvPolynomial Height Module BoxCounting

theorem computable_projectionBound : Computable₂ projectionBoundConstant := by
  have hg : Computable fun x : ℕ × ℕ => x.1 + 1 := BasicComputability.computable_nat_add4 .fst (.const 1)
  have hd : Computable fun x : ℕ × ℕ => relationDegree2 x.1 x.2 :=
    BasicComputability.computable_nat_mul4 hg (BasicComputability.computable_nat_pow4
      (BasicComputability.computable_nat_mul4 hg (BasicComputability.computable_nat_pow4 .snd (.const 2))) .fst)
  have hn : Computable fun x : ℕ × ℕ => (x.1 + 2) ^ relationDegree2 x.1 x.2 :=
    BasicComputability.computable_nat_pow4 (BasicComputability.computable_nat_add4 .fst (.const 2)) hd
  have hN : Computable fun x : ℕ × ℕ => x.2 ^ x.1 := BasicComputability.computable_nat_pow4 .snd .fst
  exact BasicComputability.computable_nat_add4 (BasicComputability.computable_nat_mul4
    (BasicComputability.computable_nat_mul4 hN hN) (BasicComputability.computable_nat_mul4 hn
    (BasicComputability.computable_nat_add4 hn hd))) hd

namespace BoxCounting

theorem exists_small_height_relation {A Λ κ L : Type} [Fintype κ] [Field L] [NumberField L]
    (i : L →+* ℂ) {q : A → κ → ℂ}
    {t : Λ → A} {x : Λ → κ → L} {h : ℝ} (h0 : 0 ≤ h) (hx : ∀ l, RepresentsPoint3 i (x l) (q (t l)))
    (hh : ∀ l, logHeight (x l) ≤ h) {d : ℕ}
    (dense : ∀ ρ : (Fin d → κ) → ℂ, (∀ l, ∑ m, ρ m * ∏ j, q (t l) (m j) = 0) → ∀ a, ∑ m, ρ m * ∏ j,
      q a (m j) = 0)
    {R : MvPolynomial κ ℂ} (hR : R.IsHomogeneous d) (hWitness : ∀ a, eval (q a) R = 0) {s : κ}
    (hd : ∃ a, eval (q a) (pderiv s R) ≠ 0) :
    ∃ v : (Fin d → κ) → L, (∀ a, eval (q a) (∑ m, C (i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (q a) (pderiv s (∑ m, C (i (v m)) * ∏ j, X (m j) : MvPolynomial κ ℂ)) ≠ 0) ∧
        (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card κ ^ d * (Fintype.card κ ^ d * finrank ℚ L + d * h) := by
  obtain ⟨ρ, rfl⟩ := exists_monomial_expansion5 d R hR
  obtain ⟨a, ha⟩ := hd
  have value : ∀ (w : (Fin d → κ) → ℂ) l,
      ∑ m, w m * ∏ j, q (t l) (m j) = 0 ↔ ∑ m, w m * i (∏ j, x l (m j)) = 0 := fun w l => by
    obtain ⟨c, c0, e⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * i _), Finset.mul_sum, e]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, eval_prod, eval_X] at hWitness ha ⊢
  obtain ⟨v, v1, v2, v3, hBound64⟩ := exists_bounded_kernel_separator i (fun l (m : Fin d → κ) => ∏ j, x l (m j))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (logHeight_prod_le_sum fun _ => x l).trans (by
      simpa using mul_le_mul_of_nonneg_left (hh l) d.cast_nonneg))
    _ ρ (fun l => (value ρ l).1 (hWitness _)) ha
  refine ⟨v, dense _ fun l => (value _ l).2 ?_, ⟨a, v2⟩, v3, by simpa using hBound64⟩
  simpa only [map_sum, map_mul, map_zero] using congrArg i (v1 l)

variable {g N M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : Type}

theorem hasSimultaneousNonvanishing_theta (h : IsPeriodMatrix Ω) (hN : Even N) (f : κ → BoundedCoordinatePair (Fin g) N) :
    HasSimultaneousNonvanishing fun a => thetaCoordinate2 N Ω a ∘ f := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (PeriodicThetaForm.prod_ne_zero3 h Finset.univ
    (fun t _ => periodicThetaForm_eval_homogeneous h hN f (hn t)) fun t _ => Function.ne_iff.2 (hH t).2)
  rw [Finset.prod_apply] at ha
  exact ⟨a, fun t => Finset.prod_ne_zero_iff.1 ha t (Finset.mem_univ t)⟩

theorem exists_homogeneous_chart_numerator (h : IsPeriodMatrix Ω) (hN : Even N) (N₀ : N ≠ 0) (f : Option (Option (Fin g)) →
    BoundedCoordinatePair (Fin g) N) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (relationDegree2 g N) ∧ ∀ a,
      eval (thetaCoordinate2 N Ω a ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := exists_independent_homogeneous_family (κ := Option (Fin g)) (((g + 1) * N ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine exists_relation_of_dependent_evals _ hP hi fun hi => ?_
  have e := PeriodicThetaForm.card_le_of_linearIndependent3 h hN N₀ (by positivity) (fun u => periodicThetaForm_eval_homogeneous h hN f (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem relation_extends_from_torsion [Fintype κ] (dense : LatticeNonvanishingProperty) (h : IsPeriodMatrix Ω)
    (hN : Even N) (M₀ : M ≠ 0) {d : ℕ}
    (hM : N * d.factorial ∣ M) (f : κ → BoundedCoordinatePair (Fin g) N) (ρ : (Fin d → κ) → ℂ)
    (hρ : ∀ l, ∑ m, ρ m * ∏ j, thetaCoordinate2 N Ω (scaledLatticePoint M l) (f (m j)) = 0) (a : RealCoordinatePair (Fin g)) :
    ∑ m, ρ m * ∏ j, thetaCoordinate2 N Ω a (f (m j)) = 0 := by
  by_contra ha
  obtain ⟨l, hl⟩ := dense g N M d 1 Ω {∑ m, C (ρ m) * ∏ j, X (0, f (m j))} h hN M₀ hM
    (by
      rw [Finset.sum_singleton]
      refine (IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul ?_ _).totalDegree_le
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
        isHomogeneous_X ℂ ((0 : Fin 1), f (m j)))
    fun H hH => by
      rw [Finset.mem_singleton.1 hH]
      exact ⟨⟨∑ _j : Fin d, Pi.single 0 1, IsWeightedHomogeneous.sum _ _ _ fun m _ =>
        (IsWeightedHomogeneous.prod _ _ _ fun j _ => isWeightedHomogeneous_X ℂ _ _).C_mul _⟩,
        fun _ => a, by simpa using ha⟩
  exact hl _ (Finset.mem_singleton_self _) (by simpa using hρ (l 0))

theorem eval_pderiv_rename_elim {ι : Type} [Fintype ι] [Fintype κ] {f : κ →
    ι} {b : ι} (hb : b ∉ Set.range f) (x : ι → ℂ)
    (Q : MvPolynomial (Option κ) ℂ) :
    eval x (pderiv b (rename (fun o => o.elim b f) Q)) = eval (x ∘ fun o =>
      o.elim b f) (pderiv none Q) := by
  classical
  have c := sum_pderiv_rename2 (fun o : Option κ => o.elim b f) x (Pi.single b 1) Q
  have hf : ∀ o, f o ≠ b := fun o h => hb ⟨o, h⟩
  simpa [Fintype.sum_option, Pi.single_apply, hf] using c

theorem exists_small_height_relation3 (hLattice15 : TorsionValueHeightBound) (dense : LatticeNonvanishingProperty) {L : Type} [Field L]
    [NumberField L]
    (z : AlgebraicThetaPoint g M L) (hN : Even N) (M₀ : M ≠ 0) (hM : N * (relationDegree2 g N).factorial ∣ M)
    (e : Option (Option (Fin g)) →
      BoundedCoordinatePair (Fin g) N) (free : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n,
      Q.IsHomogeneous n → (∀ a, eval ((thetaCoordinate2 N z.Ω a ∘ e) ∘ some) Q = 0) → Q = 0) :
    ∃ v : (Fin (relationDegree2 g N) → Option (Option (Fin g))) → L,
      (∀ a, eval (thetaCoordinate2 N z.Ω a ∘ e) (∑ m, C (z.i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (thetaCoordinate2 N z.Ω a ∘ e) (pderiv none (∑ m, C (z.i (v m)) * ∏ j,
        X (m j) : MvPolynomial _ ℂ)) ≠ 0) ∧
      (∃ m, v m = 1) ∧ logHeight v ≤ ((g + 2) ^ relationDegree2 g N * ((g + 2) ^ relationDegree2 g N +
        relationDegree2 g N) : ℕ) * (logHeight z.y + finrank ℚ L) := by
  choose x hx hh using hLattice15 g N M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  obtain ⟨Q, hQMem, hQ, hWitness⟩ :=
    exists_homogeneous_chart_numerator z.isPeriodMatrix hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) e
  obtain ⟨R, hR, hw, hs⟩ :=
    exists_relation_pderiv_none_ne_zero (hasSimultaneousNonvanishing_theta z.isPeriodMatrix hN e) none free _ Q hQMem hQ hWitness
  obtain ⟨v, v1, v2, v3, hBound64⟩ :=
    exists_small_height_relation z.i (q := fun a => thetaCoordinate2 N z.Ω a ∘ e) (t := scaledLatticePoint M)
    (x := fun l => x l ∘ e) h0 (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ e) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (hh l))
      (relation_extends_from_torsion dense z.isPeriodMatrix hN M₀ hM e) hR hw hs
  refine ⟨v, v1, v2, v3, hBound64.trans ?_⟩
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, ← Nat.cast_pow]
  generalize (g + 2) ^ relationDegree2 g N = n
  generalize relationDegree2 g N = d
  push_cast
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg n.cast_nonneg h0,
    mul_nonneg (d.cast_nonneg (α := ℝ)) (finrank ℚ L).cast_nonneg]

end BoxCounting

theorem projective_chart_bounds_hold (kernel : VanishingDerivativeRelation) (hLattice15 : TorsionValueHeightBound) (dense : LatticeNonvanishingProperty) :
    HasComputableDerivativeWitness projectionBoundConstant := by
  intro g N M L _ _ z hN hI M₀ hM
  have hd : relationDegree2 g N ≤ projectionBoundConstant g N := Nat.le_add_left _ _
  obtain ⟨f, free⟩ := exists_algebraically_independent_selection (p := thetaCoordinate2 N z.Ω) (thetaJetMatrix N z.Ω) (hasSimultaneousNonvanishing_theta z.isPeriodMatrix hN id)
    (fun n Q => kernel g N n z.Ω Q z.isPeriodMatrix) fun a => Function.ne_iff.1 (hI _ z.isPeriodMatrix a)
  choose ρ rho4 derivBound4 hSwapFixThree hFourBound2 using fun b : BoundedCoordinatePair (Fin g) N => exists_small_height_relation3 hLattice15 dense z hN M₀
    ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial hd)).trans hM) (fun o => o.elim b f) free
  refine ⟨f, _, ρ, hd, free, ?_, fun b hb => ?_⟩
  · refine ((BoxCounting.log_height_uncurry_le_sum2 ρ hSwapFixThree).trans (Finset.sum_le_sum fun b _ =>
      hFourBound2 b)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))
  · intro P
    have e : P = rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (z.i (ρ b m)) * ∏ j,
      X (m j)) := by
      simp only [P, map_sum, map_mul, map_prod, rename_C, rename_X]
    simp only [e, eval_rename, eval_pderiv_rename_elim hb]
    exact ⟨rho4 b, derivBound4 b⟩

end Reduction24

end
