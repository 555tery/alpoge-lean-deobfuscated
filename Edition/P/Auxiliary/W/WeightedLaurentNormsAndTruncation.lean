/- Reading edition
Studies integer Laurent polynomials with exponent-weighted norms, proving norm
subadditivity and submultiplicativity, support bounds, dyadic weighted evaluation,
truncation estimates, and decomposition into signed binary digits times monomials.
-/

module

public import P.Auxiliary.I.IndicatorAndSignLemmas

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : ExponentVector → Prop} {a b w : LaurentPoly} {ι : Type}

private lemma totalExp_add (e e' : ExponentVector) : exponentSum (e + e') = exponentSum e + exponentSum e' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma totalExp_single (i : ℕ) (k : ℤ) : exponentSum (Finsupp.single i k) = k := Finsupp.sum_single_index rfl
private lemma totalExp_zero : exponentSum 0 = 0 := rfl
private lemma totalExp_eq_sum_range {e : ExponentVector} (h : ∀ j ∈ e.support, j < i) : exponentSum e = ∑ k ∈ range i, e k :=
  Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ fun _ _ => rfl
private lemma absExp_eq_sum_of_subset {e : ExponentVector} {s : Finset ℕ} (h : e.support ⊆ s) : exponentWeight e =
    ∑ k ∈ s, (e k).natAbs :=
  Finsupp.sum_of_support_subset e h _ fun _ _ => rfl
private lemma absExp_add_le (e e' : ExponentVector) : exponentWeight (e + e') ≤ exponentWeight e + exponentWeight e' := by
  rw [absExp_eq_sum_of_subset (Finsupp.support_add (g₁ := e) (g₂ := e')), absExp_eq_sum_of_subset (e := e) subset_union_left,
    absExp_eq_sum_of_subset (e := e') subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _
private lemma absExp_single (i : ℕ) (k : ℤ) : exponentWeight (Finsupp.single i k) = k.natAbs := Finsupp.sum_single_index rfl
private lemma natAbs_le_absExp (e : ExponentVector) (k : ℕ) : (e k).natAbs ≤ exponentWeight e := by
  rw [absExp_eq_sum_of_subset (subset_insert k e.support)]
  exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)

private lemma intCast_eq_single (z : ℤ) : (z : LaurentPoly) = AddMonoidAlgebra.single 0 z := by
  rw [AddMonoidAlgebra.intCast_def, Int.cast_id]
private lemma eq_sum_single_coeff (w : LaurentPoly) : w = ∑ e ∈ w.coeff.support, AddMonoidAlgebra.single e (w.coeff e) :=
  (AddMonoidAlgebra.sum_coeff_single w).symm

private def wt (D : ℕ) (e : ExponentVector) : ℝ := 2 ^ ((exponentWeight e : ℝ) / D)
private lemma one_le_wt (D : ℕ) (e : ExponentVector) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma wt_nonneg (D : ℕ) (e : ExponentVector) : 0 ≤ wt D e := zero_le_one.trans (one_le_wt D e)
private lemma wt_add_le (D : ℕ) (e e' : ExponentVector) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D))
  exact_mod_cast absExp_add_le e e'
private lemma norm_eq_sum_of_subset {s : Finset ExponentVector} (h : w.coeff.support ⊆ s) :
    norm2 D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e :=
  Finsupp.sum_of_support_subset w.coeff h _ fun _ _ => by simp
private lemma norm_single2 (e : ExponentVector) (z : ℤ) : norm2 D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  rw [norm2, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), wt]
private lemma coeff_term_le_norm (e : ExponentVector) : |(w.coeff e : ℝ)| * wt D e ≤ norm2 D w := by
  rw [norm_eq_sum_of_subset (subset_insert e w.coeff.support)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (wt_nonneg D e)) (mem_insert_self _ _)
private lemma sum_abs_coeff_le_norm : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ norm2 D w := by
  rw [norm_eq_sum_of_subset Subset.rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_wt D e)

lemma normOf_nonneg (D w) : 0 ≤ norm2 D w :=
  (mul_nonneg (abs_nonneg _) (wt_nonneg D 0)).trans (coeff_term_le_norm (w := w) 0)
@[simp] lemma norm_from_zero_zero : norm2 D 0 = 0 := by simp [norm2]
@[simp] lemma norm_one3 : norm2 D 1 = 1 := by simp [AddMonoidAlgebra.one_def, norm_single2, wt, exponentWeight]
@[simp] lemma norm_neg3 : norm2 D (-w) = norm2 D w := by
  rw [norm_eq_sum_of_subset (w := -w) (s := w.coeff.support) (by simp), norm_eq_sum_of_subset (w := w) Subset.rfl]
  simp
lemma norm_add_le2 : norm2 D (a + b) ≤ norm2 D a + norm2 D b := by
  have h : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [norm_eq_sum_of_subset h, norm_eq_sum_of_subset (w := a) subset_union_left, norm_eq_sum_of_subset (w := b) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (wt_nonneg D e)
private lemma norm_sum_le_aux (s : Finset ι) (f : ι → LaurentPoly) : norm2 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm2 D (f i) :=
  Finset.le_sum_of_subadditive (norm2 D) norm_from_zero_zero.le (fun _ _ => norm_add_le2) s f
lemma norm_mul_le2 : norm2 D (a * b) ≤ norm2 D a * norm2 D b := by
  conv_lhs => rw [eq_sum_single_coeff a, eq_sum_single_coeff b, sum_mul_sum]
  rw [norm_eq_sum_of_subset (w := a) Subset.rfl, norm_eq_sum_of_subset (w := b) Subset.rfl, sum_mul_sum]
  refine (norm_sum_le_aux _ _).trans (sum_le_sum fun e _ => (norm_sum_le_aux _ _).trans (sum_le_sum fun e' _ => ?_))
  rw [AddMonoidAlgebra.single_mul_single, norm_single2, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (wt_add_le D e e') (by positivity)
lemma norm_sum_le2 (s : Finset ι) (f : ι → LaurentPoly) : norm2 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm2 D (f i) := norm_sum_le_aux s f
lemma norm_prod_le (s : Finset ι) (f : ι → LaurentPoly) : norm2 D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, norm2 D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact norm_mul_le2.trans (mul_le_mul_of_nonneg_left ih (normOf_nonneg _ _))
lemma IsSign.norm_from_zero_le (h : IsSign w) : norm2 D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma norm_indicator_le_one (p : Prop) : norm2 D (indicator2 p) ≤ 1 := (IsSign.indicator2 p).norm_from_zero_le
lemma norm_mono_le_two {p : SignType × ℤ} (h : |p.2| ≤ D) : norm2 D (mono i p) ≤ 2 := by
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ ?_ (Nat.cast_nonneg D))).trans
      (Real.rpow_one 2).le
    rw [absExp_single, Nat.cast_le]
    exact Int.ofNat_le.1 ((Int.natCast_natAbs p.2).trans_le h)
  rw [mono, norm_single2]
  exact (mul_le_of_le_one_left (wt_nonneg _ _) h1).trans h2
lemma norm_monomial (e : ExponentVector) : norm2 D (monomialOf e) = 2 ^ ((exponentWeight e :
    ℝ) / D) := by simp [monomialOf, norm_single2, wt]
lemma abs_coeff_le_of_norm {c : ℕ} (h : norm2 D w ≤ 2 ^ c) (e : ExponentVector) : |w.coeff e| ≤ 2 ^ c := by
  have := ((le_mul_of_one_le_right (abs_nonneg _) (one_le_wt D e)).trans (coeff_term_le_norm (w := w) e)).trans h
  exact_mod_cast this
lemma stage_sequence_length_le {c : ℕ} (hD : 0 < D) (h : norm2 D w ≤ 2 ^ c) {e : ExponentVector} (he :
    e ∈ w.coeff.support) : exponentWeight e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ (c : ℝ) := by
    rw [Real.rpow_natCast]
    exact ((le_mul_of_one_le_left (wt_nonneg D e) h1).trans (coeff_term_le_norm e)).trans h
  rw [wt, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀' (by exact_mod_cast hD)] at h2
  exact_mod_cast h2

private lemma supportedIn_single {e : ExponentVector} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    VarsInRange lo hi (AddMonoidAlgebra.single e z) := fun e' hOneLeE4 => by
  rw [AddMonoidAlgebra.coeff_single] at hOneLeE4
  rwa [mem_singleton.1 (Finsupp.support_single_subset hOneLeE4)]
lemma VarsInRange.mono (h : VarsInRange lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : VarsInRange lo' hi' w :=
  fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma VarsInRange.topPath : VarsInRange lo hi 0 := fun e he => by simp at he
lemma VarsInRange.intCast2 (z : ℤ) : VarsInRange lo hi (z : LaurentPoly) := intCast_eq_single z ▸ supportedIn_single z (by simp)
lemma IsSign.f670928 (h : IsSign w) : VarsInRange lo hi w := by
  obtain ⟨s, rfl⟩ := h
  rw [← SignType.intCast_cast]
  exact VarsInRange.intCast2 _
lemma VarsInRange.add (h : VarsInRange lo hi a) (h' : VarsInRange lo hi b) : VarsInRange lo hi (a + b) := fun e he => by
  rw [AddMonoidAlgebra.coeff_add] at he
  exact (mem_union.1 (Finsupp.support_add he)).elim (h e) (h' e)
lemma VarsInRange.mul (h : VarsInRange lo hi a) (h' : VarsInRange lo hi b) : VarsInRange lo hi (a * b) := fun e he j hj => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  exact (mem_union.1 (Finsupp.support_add hj)).elim (h e₁ h₁ j) (h' e₂ h₂ j)
lemma VarsInRange.sum2 {s : Finset ι} {f : ι → LaurentPoly} (h : ∀ i ∈ s, VarsInRange lo hi (f i)) : VarsInRange lo hi (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => VarsInRange.add) VarsInRange.topPath h
lemma VarsInRange.abelianProd {s : Finset ι} {f : ι → LaurentPoly} (h : ∀ i ∈ s, VarsInRange lo hi (f i)) :
    VarsInRange lo hi (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => VarsInRange.mul) IsSign.one2.f670928 h
lemma supportedIn_mono (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : VarsInRange lo hi (mono i p) :=
  supportedIn_single _ fun j hj => by
    rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨h1, h2⟩
lemma supportedIn_monomial {e : ExponentVector} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : VarsInRange lo hi
    (monomialOf e) := supportedIn_single 1 h

private lemma weightedEval_zero : evalOn P 0 = 0 := by simp [evalOn]
private lemma weightedEval_eq_sum :
    evalOn P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-exponentSum e) else 0 := rfl
lemma weightedEval_add : evalOn P (a + b) = evalOn P a + evalOn P b := by
  unfold evalOn
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun e => by simp) fun e x y => ?_
  split_ifs <;> simp [add_mul]
lemma weightedEval_sum (s : Finset ι) (f : ι → LaurentPoly) : evalOn P (∑ i ∈ s, f i) = ∑ i ∈ s, evalOn P (f i) :=
  map_sum (⟨⟨evalOn P, weightedEval_zero⟩, fun _ _ => weightedEval_add⟩ : LaurentPoly →+ ℚ) f s
lemma weightedEval_intCast_mul (z : ℤ) : evalOn P ((z : LaurentPoly) * w) = z * evalOn P w := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]
  exact map_zsmul (⟨⟨evalOn P, weightedEval_zero⟩, fun _ _ => weightedEval_add⟩ : LaurentPoly →+ ℚ) z w
lemma weightedEval_single (e : ExponentVector) (z : ℤ) :
    evalOn P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-exponentSum e) else 0 := by
  rw [evalOn, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma weightedEval_mul_of_invariant (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    evalOn P (a * b) = evalOn P a * ev b := by
  conv_lhs => rw [eq_sum_single_coeff a, eq_sum_single_coeff b, sum_mul_sum]
  rw [weightedEval_eq_sum (w := a), ev, weightedEval_eq_sum (w := b), sum_mul_sum, weightedEval_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [weightedEval_sum]
  refine sum_congr rfl fun e' hOneLeE4 => ?_
  rw [AddMonoidAlgebra.single_mul_single, weightedEval_single, ite_eq_left trivial, if_congr (hP e e' hOneLeE4) rfl rfl]
  split_ifs
  · rw [totalExp_add, neg_add, zpow_add₀ two_ne_zero, Int.cast_mul, mul_mul_mul_comm]
  · rw [zero_mul]
lemma ev_mul : ev (a * b) = ev a * ev b := weightedEval_mul_of_invariant fun _ _ _ => Iff.rfl
lemma ev_mono (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  rw [ev, mono, weightedEval_single, ite_eq_left trivial, totalExp_single]
lemma ev_intCast (z : ℤ) : ev (z : LaurentPoly) = z := by
  simp [ev, intCast_eq_single, weightedEval_single, totalExp_zero]
lemma weightedEval_mul_of_supported (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : VarsInRange i (i + 1) b) :
    evalOn P (a * b) = evalOn P a * ev b := by
  refine weightedEval_mul_of_invariant fun e e' hOneLeE4 => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' hOneLeE4 j hj
    exact mem_singleton.2 (by omega)
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma prefixOk_add_single_iff (h : j ≤ i) (e : ExponentVector) (k : ℤ) : PrefixBounded H j (e + Finsupp.single i k) ↔
    PrefixBounded H j e := by
  refine forall₂_congr fun l hl => ?_
  have : ∑ m ∈ range (l + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (l + 1), e m :=
    sum_congr rfl fun m hm => by
      have : m ≠ i := by have := mem_range.1 hm; omega
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]
  rw [this]
private lemma prefixOk_succ_iff {e : ExponentVector} :
    PrefixBounded H (i + 1) e ↔ PrefixBounded H i e ∧ 0 < ∑ k ∈ range (i + 1), e k ∧ ∑ k ∈ range (i + 1), e k ≤ H i := by
  simp only [PrefixBounded, Nat.forall_lt_succ_right]
private lemma prefixOk_succ_iff_of_supported (h : VarsInRange 0 (i + 1) w) {e : ExponentVector} (he : e ∈ w.coeff.support) :
    PrefixBounded H (i + 1) e ↔ PrefixBounded H i e ∧ 0 < exponentSum e ∧ exponentSum e ≤ H i := by
  rw [prefixOk_succ_iff, totalExp_eq_sum_range fun j hj => (h e he j hj).2]
private lemma totalExp_bounds_of_prefixOk (hi : 1 ≤ i) (h : VarsInRange 0 i w) {e : ExponentVector} (he : e ∈ w.coeff.support)
    (hw : PrefixBounded H i e) : 0 < exponentSum e ∧ exponentSum e ≤ H (i - 1) := by
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  exact ((prefixOk_succ_iff_of_supported h he).1 hw).2

private lemma weightedEval_congr {Q : ExponentVector → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : evalOn P w = evalOn Q w :=
  sum_congr rfl fun e he => if_congr (h e he) rfl rfl
private lemma weightedEval_split (Q : ExponentVector → Prop) :
    evalOn P w = evalOn (fun e => P e ∧ Q e) w + evalOn (fun e => P e ∧ ¬ Q e) w := by
  simp only [weightedEval_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases P e <;> by_cases Q e <;> simp [*]
private lemma dyadic_of_totalExp_le {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → exponentSum e ≤ k) :
    IsDyadicMultiple (-k) (evalOn P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - exponentSum e).toNat else 0, ?_⟩
  rw [weightedEval_eq_sum, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · simp
private lemma abs_weightedEval_le_norm_div {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ exponentSum e) :
    (|evalOn P w| : ℝ) ≤ norm2 D w / 2 ^ k := by
  refine le_trans ?_ (div_le_div_of_nonneg_right sum_abs_coeff_le_norm (by positivity))
  rw [weightedEval_eq_sum, Rat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · push_cast
    rw [abs_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))) (abs_nonneg _)
  · rw [Rat.cast_zero, abs_zero]
    positivity

lemma abs_truncEval_le_norm (hi : 1 ≤ i) (h : VarsInRange 0 i w) : (|frameEval H i w| : ℝ) ≤ norm2 D w := by
  simpa [frameEval] using abs_weightedEval_le_norm_div (D := D) (k := 0) fun e he hw => (totalExp_bounds_of_prefixOk (H :=
      H) hi h he hw).1.le
lemma truncEval_dyadic (hi : 1 ≤ i) (h : VarsInRange 0 i w) : IsDyadicMultiple (-(H (i - 1) : ℤ)) (frameEval H i w) :=
  dyadic_of_totalExp_le fun _ he hw => (totalExp_bounds_of_prefixOk hi h he hw).2
lemma truncEval_succ_eq (hi : 1 ≤ i) (h : VarsInRange 0 i w) (hH : H (i - 1) ≤ H i) : frameEval H (i + 1) w = frameEval H i w := by
  refine weightedEval_congr fun e he => ?_
  rw [prefixOk_succ_iff_of_supported (h.mono le_rfl (Nat.le_succ i)) he, and_iff_left_iff_imp]
  intro hw
  obtain ⟨h1, h2⟩ := totalExp_bounds_of_prefixOk hi h he hw
  exact ⟨h1, h2.trans (Int.ofNat_le.2 hH)⟩
lemma truncEval_monomial_intCast (h : 0 < H 0) (z : ℤ) :
    frameEval H 1 (monomialOf (Finsupp.single 0 (H 0)) * (z : LaurentPoly)) = z / 2 ^ H 0 := by
  have hw : PrefixBounded H 1 (Finsupp.single 0 (H 0)) := by simpa [PrefixBounded] using h
  rw [frameEval, mul_comm, weightedEval_intCast_mul, monomialOf, weightedEval_single, ite_eq_left hw, totalExp_single]
  simp [div_eq_mul_inv]

lemma IsNearInteger.refl2 {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : IsNearInteger ε a a := ⟨0, by simpa using h⟩
lemma IsNearInteger.trans {ε ε' a b c : ℚ} (h : IsNearInteger ε a b) (h' : IsNearInteger ε' b c) : IsNearInteger (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', le_trans ?_ ((abs_add_le _ _).trans (add_le_add hz hz'))⟩
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring
lemma IsNearInteger.mono {ε ε' a b : ℚ} (h : IsNearInteger ε a b) (h' : ε ≤ ε') : IsNearInteger ε' a b := h.imp fun _ k => k.trans h'
lemma IsNearInteger.add_right2 {ε a b : ℚ} (h : IsNearInteger ε a b) (c : ℚ) : IsNearInteger ε (a + c) (b + c) := by
  simpa only [IsNearInteger, add_sub_add_right_eq_sub] using h

theorem trunc {c s : ℕ} (h : VarsInRange 0 (i + 1) w) (hn : norm2 D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    IsNearInteger (1 / 2 ^ s) (frameEval H i w) (frameEval H (i + 1) w) := by
  obtain ⟨z, hz⟩ : IsDyadicMultiple (-0) (evalOn (fun e => PrefixBounded H i e ∧ exponentSum e ≤ 0) w) :=
      dyadic_of_totalExp_le fun _ _ h => h.2
  have hStackBound := abs_weightedEval_le_norm_div (D := D) (w := w) (k := c + s)
    (P := fun e => (PrefixBounded H i e ∧ ¬ exponentSum e ≤ 0) ∧ ¬ exponentSum e ≤ H i) fun e _ h => by have := h.2; omega
  have hnext : frameEval H (i + 1) w = evalOn (fun e => (PrefixBounded H i e ∧ ¬ exponentSum e ≤ 0) ∧ exponentSum e ≤ H i) w :=
    weightedEval_congr fun e he => by rw [prefixOk_succ_iff_of_supported h he, not_le, and_assoc]
  refine ⟨z, ?_⟩
  rw [hnext, frameEval, weightedEval_split fun e => exponentSum e ≤ 0, hz,
    weightedEval_split (P := fun e => PrefixBounded H i e ∧ ¬ exponentSum e ≤ 0) fun e => exponentSum e ≤ H i]
  have hle : norm2 D w / 2 ^ (c + s) ≤ 1 / 2 ^ s := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hn) (by positivity)
  have hq : |evalOn (fun e => (PrefixBounded H i e ∧ ¬ exponentSum e ≤ 0) ∧ ¬ exponentSum e ≤ H i) w| ≤ 1 / 2 ^ s := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact hStackBound.trans hle
  convert hq using 2
  rw [neg_zero, zpow_zero]
  ring

lemma AgreesOffVar.refl2 (w : LaurentPoly) : AgreesOffVar i w w := fun _ _ _ => rfl
lemma AgreesOffVar.mul {a' b' : LaurentPoly} (h : AgreesOffVar i a' a) (h' : AgreesOffVar i b' b) :
    AgreesOffVar i (a' * b') (a * b) := fun P hP L => by
  rw [← mul_assoc, h' P hP, mul_right_comm, h P hP, mul_assoc, mul_comm b]
lemma AgreesOffVar.sum2 {s : Finset ι} {f f' : ι → LaurentPoly} (h : ∀ k ∈ s, AgreesOffVar i (f' k) (f k)) :
    AgreesOffVar i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := fun P hP L => by
  rw [mul_sum, mul_sum, weightedEval_sum, weightedEval_sum]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma AgreesOffVar.abelianProd {s : Finset ι} {f f' : ι → LaurentPoly} (h : ∀ k ∈ s, AgreesOffVar i (f' k) (f k)) :
    AgreesOffVar i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => exact AgreesOffVar.refl2 _
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))
lemma AgreesOffVar.frameEval {a' : LaurentPoly} (h : AgreesOffVar i a' a) (L : LaurentPoly) : frameEval H i (L * a') =
    frameEval H i (L * a) :=
  h _ (fun e k => prefixOk_add_single_iff le_rfl e k) L
private lemma exists_signed_digits_nat : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1
  | 0, n, h => ⟨Fin.elim0, by simpa using h⟩
  | c + 1, n, h => by
    by_cases hn : n < 2 ^ c
    · obtain ⟨b, hb⟩ := exists_signed_digits_nat hn
      exact ⟨Fin.snoc (α := fun _ => SignType) b 0, by simp [Fin.sum_univ_castSucc, hb]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      obtain ⟨b, hb⟩ := exists_signed_digits_nat (c := c) (n := m) (by rw [pow_succ] at h; omega)
      exact ⟨Fin.snoc (α := fun _ => SignType) b 1, by simp [Fin.sum_univ_castSucc, hb]⟩
lemma exists_signed_binary_expansion {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  have hlt : z.natAbs < 2 ^ (c + 1) := by
    have : z.natAbs ≤ 2 ^ c := by exact_mod_cast (Int.natCast_natAbs z).trans_le h
    exact this.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  obtain ⟨b, hb⟩ := exists_signed_digits_nat hlt
  rcases Int.natAbs_eq z with e | e
  · exact ⟨b, e.trans hb⟩
  · exact ⟨fun k => -b k, by rw [e, hb]; simp⟩
def exponentVector {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : ExponentVector := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section exponentVector
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma exponentVector_apply (hWitness : v.Injective) (n : R → ℕ) (r : R) : exponentVector v d n (v r) = (n r : ℤ) - d := by
  rw [exponentVector, Finsupp.finsetSum_apply, Fintype.sum_eq_single r fun r' hr => Finsupp.single_eq_of_ne (hWitness.ne hr).symm,
    Finsupp.single_eq_same]
private lemma exponentVector_apply_of_not_mem (n : R → ℕ) (hj : j ∉ Set.range v) : exponentVector v d n j = 0 := by
  rw [exponentVector, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun r _ => Finsupp.single_eq_of_ne fun e => hj ⟨r, e.symm⟩
private lemma exponentVector_injective (hWitness : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => exponentVector v d fun r => n r := fun n n' h => by
  ext r
  have := congrArg (fun e : ExponentVector => e (v r)) h
  simp only [exponentVector_apply hWitness] at this
  omega
private lemma exists_exponentVector_eq (hWitness : v.Injective) {e : ExponentVector} (hl : exponentWeight e ≤
    d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (exponentVector v d fun r => n r) = e := by
  have hb : ∀ r, (e (v r)).natAbs ≤ d := fun r => (natAbs_le_absExp e _).trans hl
  refine ⟨fun r => ⟨(e (v r) + d).toNat, by have := hb r; omega⟩, Finsupp.ext fun j => ?_⟩
  by_cases hj : j ∈ Set.range v
  · obtain ⟨r, rfl⟩ := hj
    have := hb r
    simp only [exponentVector_apply hWitness]
    omega
  · rw [exponentVector_apply_of_not_mem _ hj, Finsupp.notMem_support_iff.1 (mt (he j) hj)]
end exponentVector

private lemma equiv_mono_neg_pow (s : SignType) (k : ℕ) : AgreesOffVar i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : LaurentPoly) :=
  fun P hP L => by
    rw [weightedEval_mul_of_supported hP (supportedIn_mono _ le_rfl (Nat.lt_succ_self i)), ev_mono, mul_comm L,
        weightedEval_intCast_mul, mul_comm]
    simp

theorem dual_core_variant {R : Type} [Fintype R] {v : R → ℕ} (hWitness : v.Injective) {c : ℕ} (hD : 0 < D) (h : norm2 D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      AgreesOffVar i (∑ n, ∑ k, monomialOf (exponentVector v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  set ex : (R → Fin (2 * (D * c) + 1)) → ExponentVector := fun n => exponentVector v (D * c) fun r => n r with hex
  choose b hb using fun n => exists_signed_binary_expansion (abs_coeff_le_of_norm h (ex n))
  refine ⟨b, ?_⟩
  have hsupp : w.coeff.support ⊆ univ.image ex := fun e he => by
    obtain ⟨n, hn⟩ := exists_exponentVector_eq hWitness (stage_sequence_length_le hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have hsum : ∑ n, ∑ k, monomialOf (ex n) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : LaurentPoly) = w := by
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single w,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => AddMonoidAlgebra.single_zero _,
      sum_image (exponentVector_injective hWitness).injOn]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← Int.cast_sum, ← hb n, intCast_eq_single, monomialOf, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [← hsum]
  exact AgreesOffVar.sum2 fun n _ => AgreesOffVar.sum2 fun k _ => (AgreesOffVar.refl2 _).mul (equiv_mono_neg_pow _ _)

end
end AuxiliaryTheory.SignedSumProduct
