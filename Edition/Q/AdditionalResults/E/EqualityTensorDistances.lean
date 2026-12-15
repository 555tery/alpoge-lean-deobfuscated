/- Reading edition
Computes equality tensor values as powers of alphabet cardinality and derives a bounded
pseudometric controlling the cost of moving a tensor control coordinate.
-/

module
public import Q.AdditionalResults.T.TensorRestrictionFunctionals
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace TensorRestrictions
open Finset Filter
set_option linter.unusedSectionVars false

lemma le_of_pow_le_poly_mul_pow {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra hc
  have hr : 1 < x / y := (one_lt_div hy).2 (not_le.1 hc)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))
  rw [mul_zero] at this
  refine absurd (ge_of_tendsto' (b := 1) this fun n => ?_) (by norm_num)
  have hx : 0 < x := hy.trans (not_le.1 hc)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc', one_le_div (by positivity), pow_succ, mul_right_comm, div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]; exact h n

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : FiniteTensor K V → ℝ}

noncomputable def wittVariables (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  indicator2 (x u = x v ∧ x u = x w)

noncomputable def g (φ : FiniteTensor K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (ofFunction (wittVariables K Bool u v w))) / Real.log 2
noncomputable def d (φ : FiniteTensor K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma SubFamily.triple_eq_mono_card (h : SubFamily φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (ofFunction (wittVariables K X u v w)) ≤ φ (ofFunction (wittVariables K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.upper_companion (RatRestricts.sub' (fun _ => e) fun x => by simp [wittVariables])

lemma SubFamily.triple_eq_fun_pow (h : SubFamily φ) (n u v w) :
    φ (ofFunction (wittVariables K (Fin n → X) u v w)) = φ (ofFunction (wittVariables K X u v w)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp [wittVariables, scale2, prod_boolIndicator, funext_iff, forall_and]

lemma SubFamily.one_le_triple_eq (h : SubFamily φ) [Nonempty X] (u v w) : 1 ≤ φ (ofFunction (wittVariables K X u v w)) :=
  h.one_le_height _ (fun _ => Classical.arbitrary X) (by simp [wittVariables])

lemma SubFamily.g_nonneg2 (h : SubFamily φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_triple_eq u v w)) (Real.log_nonneg one_le_two)
lemma SubFamily.d_nonneg (h : SubFamily φ) (u v) : 0 ≤ d φ u v := h.g_nonneg2 ..

lemma SubFamily.triple_eq_bool_eq_two_rpow (h : SubFamily φ) (u v w) : φ (ofFunction (wittVariables K Bool u v w)) = 2 ^ g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.one_le_triple_eq u v w))]

lemma SubFamily.triple_eq_eq_card_rpow (h : SubFamily φ) [Nonempty X] (u v w) :
    φ (ofFunction (wittVariables K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.g_nonneg2 u v w
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g φ u v w) ^ n = (a ^ n) ^ g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (le_of_pow_le_poly_mul_pow (C := 2 ^ g φ u v w) 0 (by positivity) fun n => ?_)
    (le_of_pow_le_poly_mul_pow (C := 2 ^ g φ u v w) 0 (one_pos.trans_le (h.one_le_triple_eq u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.triple_eq_fun_pow, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.triple_eq_mono_card (Y := Fin (k + 1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.triple_eq_fun_pow, h.triple_eq_bool_eq_two_rpow, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.triple_eq_mono_card (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.triple_eq_fun_pow, h.triple_eq_bool_eq_two_rpow, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma SubFamily.triple_eq_le_two_rpow (h : SubFamily φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (ofFunction (wittVariables K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (wittVariables K X u v w) 0, h.zero]; positivity
  · rw [h.triple_eq_eq_card_rpow, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg2 ..)

lemma SubFamily.two_rpow_le_triple_eq (h : SubFamily φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (ofFunction (wittVariables K X u v w)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by
    have : (0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.triple_eq_eq_card_rpow, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg2 ..)

lemma le_of_two_rpow_le_two_rpow {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma RatRestricts.move (u v : V) (G : X → (V → Y) → K) : RatRestricts (controlledTensor u G)
    (tensor2 (wittVariables K X u v v) (controlledTensor v G)) := by
  classical
  by_cases huv : u = v
  · subst huv
    exact RatRestricts.sub' (fun _ s => (s.1, s)) fun x => by simp [tensor2, wittVariables]
  · refine RatRestricts.trans (T := controlledTensor v fun (t : X) (z : V → X × Y) =>
      indicator2 ((z u).1 = t) * G t fun w => (z w).2) ?_ ?_
    · exact RatRestricts.of_linear_combination_eq v (fun _ _ => (1:K)) fun z => by simp [controlledTensor]
    · exact RatRestricts.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [tensor2, wittVariables, controlledTensor, huv]

lemma SubFamily.move (h : SubFamily φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (ofFunction (controlledTensor u G)) ≤ 2 ^ (r * d φ u v) * φ (ofFunction (controlledTensor v G)) := by
  refine (h.upper_companion (RatRestricts.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.triple_eq_le_two_rpow hr ..) (h.nonneg2 _)

lemma d_comm (u v) : d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [wittVariables]; congr 1; grind

lemma SubFamily.d_self (h : SubFamily φ) (u) : d φ u u = 0 := by
  refine le_antisymm (le_of_two_rpow_le_two_rpow ?_) (h.d_nonneg ..)
  rw [d, ← h.triple_eq_bool_eq_two_rpow, Real.rpow_zero]
  convert h.single_coordinate_le_one u fun _ : Bool => (1:K) using 3; ext; simp [wittVariables]

lemma SubFamily.d_le_one (h : SubFamily φ) (u v) : d φ u v ≤ 1 := by
  refine le_of_two_rpow_le_two_rpow ?_
  rw [d, ← h.triple_eq_bool_eq_two_rpow, Real.rpow_one]
  refine (h.val_sum_le_log_card (fun (b : Bool) x => (if x u = b then 1 else 0) * if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [wittVariables]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.single_coordinate_le_one v fun s => if s = b then 1 else 0)
    exact h.upper_companion (RatRestricts.compare_of_coordinate_dependence u (fun s => if s = b then 1 else 0) (fun _ s =>
        s) fun x => rfl)

lemma SubFamily.degree_blockSum_ge (h : SubFamily φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  refine le_of_two_rpow_le_two_rpow ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z : V → Bool) => indicator2 (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.triple_eq_bool_eq_two_rpow u w, ← h.triple_eq_bool_eq_two_rpow v w]
  refine (h.upper_companion (RatRestricts.sub' (fun _ s => (s, s)) fun x => by simp [wittVariables, controlledTensor])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases hWitness : v = w
  · subst hWitness
    exact (h.single_coordinate_le_one v fun s : Bool × Bool => indicator2 (s.1 = s.2)).trans (h.one_le_triple_eq ..)
  · exact h.upper_companion (RatRestricts.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [wittVariables, controlledTensor, hWitness])

lemma SubFamily.exists_basis_rank_le_card_sq (h : SubFamily φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (ofFunction fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) := by
  refine (h.upper_companion (RatRestricts.linear_combination2 p a fun i z => b (z q) i)).trans
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.single_coordinate_le_one q fun s : X × Y => b s.2 s.1)

end TensorRestrictions
