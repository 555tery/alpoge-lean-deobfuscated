/- Reading edition
Defines the k-step closure of a set under ring operations and inversion together with
bounded-degree polynomials over it, proving closure rules, finiteness, evaluation,
composition, division and paired-field compatibility lemmas.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FieldClosureComparison
open Polynomial Set
section
variable {A : Type} [CommRing A] [Inv A] {S S' : Set A} {i j k d e : ℕ} {a b : A} {f g : A[X]}
def valClosure : ℕ → Set A → Set A
  | 0, S => insert 0 (insert 1 S)
  | k + 1, S => valClosure k S ∪ image2 (· + ·) (valClosure k S) (valClosure k S) ∪ image2 (· * ·) (valClosure k S) (valClosure k S) ∪ (- ·) '' valClosure k S ∪ (·⁻¹) '' valClosure k S
theorem up (h : a ∈ valClosure j S) (l : j ≤ k := by omega) : a ∈ valClosure k S := by
  induction l with
  | refl => exact h
  | step _ h => exact .inl (.inl (.inl (.inl h)))
theorem coe_coeff_ne_zero : 0 ∈ valClosure k S := up (j := 0) (.inl rfl)
theorem one_mem_val_closure : 1 ∈ valClosure k S := up (j := 0) (.inr (.inl rfl))
theorem base_proof (h : a ∈ S) : a ∈ valClosure k S := up (j := 0) (.inr (.inr h))
theorem add (p : a ∈ valClosure k S) (q : b ∈ valClosure k S) : a + b ∈ valClosure (k + 1) S := .inl (.inl (.inl (.inr ⟨a, p, b, q, rfl⟩)))
theorem mul (p : a ∈ valClosure k S) (q : b ∈ valClosure k S) : a * b ∈ valClosure (k + 1) S := .inl (.inl (.inr ⟨a, p, b, q, rfl⟩))
theorem neg2 (p : a ∈ valClosure k S) : -a ∈ valClosure (k + 1) S := .inl (.inr ⟨a, p, rfl⟩)
theorem inv2 (p : a ∈ valClosure k S) : a⁻¹ ∈ valClosure (k + 1) S := .inr ⟨a, p, rfl⟩
theorem sub2 (p : a ∈ valClosure k S) (q : b ∈ valClosure k S) : a - b ∈ valClosure (k + 2) S := sub_eq_add_neg a b ▸ add (up p) (neg2 q)
theorem val_closure_subset_add (h : S ⊆ valClosure j S') : valClosure k S ⊆ valClosure (j + k) S' := by
  induction k with
  | zero => rintro _ (rfl | rfl | a); exacts [coe_coeff_ne_zero, one_mem_val_closure, h a]
  | succ k t =>
    rintro _ ((((a | ⟨_, p, _, q, rfl⟩) | ⟨_, p, _, q, rfl⟩) | ⟨_, p, rfl⟩) | ⟨_, p, rfl⟩)
    exacts [up (t a), add (t p) (t q), mul (t p) (t q), neg2 (t p), inv2 (t p)]
theorem mono26 (h : S ⊆ S') : valClosure k S ⊆ valClosure k S' := fun _ a => up (val_closure_subset_add (j := 0) (fun _ b => base_proof (h b)) a)
theorem closure_finite_of_finite (h : S.Finite) : (valClosure k S).Finite := by
  induction k with
  | zero => exact (h.insert _).insert _
  | succ k t => exact (((t.union (t.image2 _ t)).union (t.image2 _ t)).union (t.image _)).union (t.image _)
theorem sum2 {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ valClosure k S) : ∑ i ∈ s, x i ∈ valClosure (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact coe_coeff_ne_zero
  | cons i s n t =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact add (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem abelianProd {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ valClosure k S) : ∏ i ∈ s, x i ∈ valClosure (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact one_mem_val_closure
  | cons i s n t =>
    rw [Finset.prod_cons, Finset.card_cons]
    exact mul (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem pow (h : a ∈ valClosure k S) (n : ℕ) : a ^ n ∈ valClosure (k + n) S := by simpa using abelianProd (s := .range n) fun _ _ => h
theorem exists_aux_bound_of_ack_estimates (n : ℕ) : (n : A) ∈ valClosure n S := by simpa using sum2 (k := 0) (S := S) (s := .range n) fun _ _ => one_mem_val_closure
omit [Inv A] in
def Poly2 (d : ℕ) (S : Set A) : Set A[X] := {f | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ S}
omit [Inv A] in
theorem Poly2.mono (h : f ∈ Poly2 d S) (s : S ⊆ S') (l : d ≤ e := by omega) : f ∈ Poly2 e S' := ⟨h.1.trans l, fun i => s (h.2 i)⟩
omit [Inv A] in
theorem Poly2.fin (h : S.Finite) : (Poly2 d S).Finite := Finite.of_injOn (f := fun (f : A[X]) (i : Fin (d + 1)) => f.coeff i)
  (t := {g | ∀ i, g i ∈ S}) (fun _ a i => a.2 i.1) (fun _ a _ b e => (ext_iff_natDegree_le a.1 b.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩)
  (Finite.pi' fun _ : Fin (d + 1) => h)
namespace Poly2
theorem up (h : f ∈ Poly2 d (valClosure j S)) (l : d ≤ e := by omega) (l' : j ≤ k := by omega) : f ∈ Poly2 e (valClosure k S) := mono h (fun _ a => FieldClosureComparison.up a l') l
theorem degree_le_of_bounded_shear (h : a ∈ valClosure k S) (l : i ≤ d := by omega) : monomial i a ∈ Poly2 d (valClosure k S) :=
  ⟨(natDegree_monomial_le a).trans l, fun j => by rw [coeff_monomial]; split_ifs; exacts [h, coe_coeff_ne_zero]⟩
theorem C (h : a ∈ valClosure k S) : C a ∈ Poly2 d (valClosure k S) := degree_le_of_bounded_shear h
theorem topPath : (0 : A[X]) ∈ Poly2 d (valClosure k S) := ⟨Nat.zero_le _, fun _ => coe_coeff_ne_zero⟩
theorem X (l : 1 ≤ d := by omega) : X ∈ Poly2 d (valClosure k S) := degree_le_of_bounded_shear one_mem_val_closure
variable (p : f ∈ Poly2 d (valClosure k S))
include p
theorem add (q : g ∈ Poly2 d (valClosure k S)) : f + g ∈ Poly2 d (valClosure (k + 1) S) :=
  ⟨natDegree_add_le_of_degree_le p.1 q.1, fun i => coeff_add f g i ▸ FieldClosureComparison.add (p.2 i) (q.2 i)⟩
theorem neg2 : -f ∈ Poly2 d (valClosure (k + 1) S) := ⟨(natDegree_neg f).trans_le p.1, fun i => coeff_neg f i ▸ FieldClosureComparison.neg2 (p.2 i)⟩
theorem sub2 (q : g ∈ Poly2 d (valClosure k S)) : f - g ∈ Poly2 d (valClosure (k + 2) S) := sub_eq_add_neg f g ▸ add (up p) (neg2 q)
theorem genericFiberMap (h : a ∈ valClosure k S) : Polynomial.C a * f ∈ Poly2 d (valClosure (k + 1) S) :=
  ⟨(natDegree_C_mul_le a f).trans p.1, fun i => coeff_C_mul f ▸ FieldClosureComparison.mul h (p.2 i)⟩
theorem mul (q : g ∈ Poly2 e (valClosure k S)) : f * g ∈ Poly2 (d + e) (valClosure (k + (d + e) + 2) S) := ⟨natDegree_mul_le_of_le p.1 q.1, fun i => by
  obtain l | l := le_or_gt i (d + e)
  · rw [coeff_mul]; exact FieldClosureComparison.up (sum2 fun x _ => FieldClosureComparison.mul (p.2 _) (q.2 _)) (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le p.1 q.1).trans_lt l)]; exact coe_coeff_ne_zero⟩
theorem shiftDerivation : derivative f ∈ Poly2 (d - 1) (valClosure (k + d + 1) S) := ⟨(natDegree_derivative_le f).trans (Nat.sub_le_sub_right p.1 1), fun i => by
  rw [coeff_derivative, ← Nat.cast_succ]
  obtain l | l := le_or_gt (i + 1) d
  · exact FieldClosureComparison.mul (FieldClosureComparison.up (p.2 _)) (FieldClosureComparison.up (exists_aux_bound_of_ack_estimates _))
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt l), zero_mul]; exact coe_coeff_ne_zero⟩
theorem ev (h : a ∈ valClosure k S) : f.eval a ∈ valClosure (k + 2 * d + 2) S := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
  exact FieldClosureComparison.up (sum2 (k := k + d + 1) fun i m => FieldClosureComparison.mul (FieldClosureComparison.up (p.2 i)) (FieldClosureComparison.up (pow h i) (by simp at m; omega))) (by simp; omega)
theorem ratio_scalar_descends (q : g ∈ Poly2 1 (valClosure k S)) : f.comp g ∈ Poly2 d (valClosure (k + d * (d + 3)) S) := by
  induction d generalizing f with
  | zero => rw [eq_C_of_natDegree_le_zero p.1, C_comp]; exact C (p.2 0)
  | succ d t =>
    rw [← f.divX_mul_X_add, add_comp, mul_comp, X_comp, C_comp]
    exact up (add (mul (t ⟨by rw [natDegree_divX_eq_natDegree_tsub_one]; have := p.1; omega, fun i => by rw [coeff_divX]; exact p.2 _⟩) (up q))
      (C (FieldClosureComparison.up (p.2 0)))) le_rfl (by ring_nf; omega)
omit p in
theorem isBetweenAt_of_affine [Nontrivial A] (m : g.Monic) (n : ℕ) : ∀ k f, g ∈ Poly2 d (valClosure k S) → f ∈ Poly2 d (valClosure k S) → f.degree < n →
    ∃ q ∈ Poly2 d (valClosure (k + 4 * n) S), ∃ r ∈ Poly2 d (valClosure (k + 4 * n) S), f = g * q + r ∧ r.degree < g.degree := by
  induction n with
  | zero => exact fun k f _ p l => ⟨0, topPath, f, p, by simp, l.trans_le (zero_le_degree_iff.2 m.ne_zero)⟩
  | succ n t =>
    intro k f a p l
    obtain c | c := lt_or_ge f.degree g.degree
    · exact ⟨0, topPath, f, up p, by simp, c⟩
    have o : f ≠ 0 := fun o => m.ne_zero (degree_eq_bot.1 (le_bot_iff.1 (by simpa only [o, degree_zero] using c)))
    have u := div_wf_lemma ⟨c, o⟩ m
    obtain ⟨q, b, r, b', e, l'⟩ := t (k + 3) _ (up a) ⟨(natDegree_le_natDegree u.le).trans p.1, fun i => by
      rw [coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
      exact FieldClosureComparison.sub2 (FieldClosureComparison.up (p.2 i)) (FieldClosureComparison.mul (p.2 _) (by split_ifs; exacts [a.2 _, coe_coeff_ne_zero]))⟩
      (u.trans_le (Order.le_of_lt_succ (by exact_mod_cast l)))
    exact ⟨_, up (add b (degree_le_of_bounded_shear (FieldClosureComparison.up (p.2 f.natDegree)) ((Nat.sub_le _ g.natDegree).trans p.1))), r, up b', by
      rw [← C_mul_X_pow_eq_monomial, coeff_natDegree]; linear_combination e, l'⟩
end Poly2
end
section
variable {K K' : Type} [Field K] [Field K'] {S S' : Set (K × K')} {k d : ℕ} {f : (K × K')[X]}
def Z (S : Set (K × K')) : Prop := ∀ u ∈ S, u.1 = 0 ↔ u.2 = 0
theorem Z.inv2 (h : Z S) {u} (m : u ∈ S) (o : u ≠ 0) : u⁻¹ * u = 1 :=
  Prod.ext (inv_mul_cancel₀ fun e => o (Prod.ext e ((h u m).1 e))) (inv_mul_cancel₀ fun e => o (Prod.ext ((h u m).2 e) e))
theorem Z.monic_inv_leading_coeff_mul (h : Z S) (p : f ∈ Poly2 d S) (o : f ≠ 0) : (C f.leadingCoeff⁻¹ * f).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one (h.inv2 (p.2 _) (leadingCoeff_ne_zero.2 o))
theorem fst_eval (b : K × K') : (f.eval b).1 = (f.map (.fst K K')).eval b.1 := by
  simpa using (eval₂_hom (p := f) (.fst K K') b).symm.trans (eval_map _ _).symm
theorem eventually_ge_all (b : K × K') : (f.eval b).2 = (f.map (.snd K K')).eval b.2 := by
  simpa using (eval₂_hom (p := f) (.snd K K') b).symm.trans (eval_map _ _).symm
structure StepClosedFiltration {A : Type} [CommRing A] (G : ℕ → Set A) : Prop where
  one : 0 ∈ G 0 ∧ 1 ∈ G 0
  st : ∀ k, ∀ a ∈ G k, a ∈ G (k + 1) ∧ -a ∈ G (k + 1) ∧ ∀ b ∈ G k, a + b ∈ G (k + 1) ∧ a * b ∈ G (k + 1)
theorem StepClosedFiltration.up {A : Type} [CommRing A] {G : ℕ → Set A} (g : StepClosedFiltration G) : Monotone G := monotone_nat_of_le_succ fun k a m => (g.st k a m).1
theorem rescaleUnit {G : ℕ → Set (K × K')} (g : StepClosedFiltration G) (s : S ⊆ G 0) (z : Z (G (2 * k))) :
    ∀ u ∈ valClosure k S, ∃ p ∈ G (2 * k), ∃ q ∈ G (2 * k), IsUnit q ∧ u * q = p := by
  induction k with
  | zero => exact fun u m => ⟨u, by rcases m with rfl | rfl | m; exacts [g.one.1, g.one.2, s m], 1, g.one.2, isUnit_one, mul_one u⟩
  | succ k t =>
    have hGMono : G (2 * k) ⊆ G (2 * (k + 1)) := g.up (by omega)
    have m : ∀ {a b}, a ∈ G (2 * k) → b ∈ G (2 * k) → a * b ∈ G (2 * k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
    replace t := t fun u a => z u (hGMono a)
    rintro _ ((((a | ⟨x, a, y, b, rfl⟩) | ⟨x, a, y, b, rfl⟩) | ⟨x, a, rfl⟩) | ⟨x, a, rfl⟩) <;> obtain ⟨p, a1, q, a2, a3, haEq⟩ := t _ a
    · exact ⟨p, hGMono a1, q, hGMono a2, a3, haEq⟩
    · obtain ⟨p', b1, q', b2, first_index_card_le_two_pow_T, hNormPowBound2⟩ := t _ b
      exact ⟨_, ((g.st _ _ (m a1 b2)).2.2 _ (m b1 a2)).1, _, (g.st _ _ (m a2 b2)).1, a3.mul first_index_card_le_two_pow_T, by rw [← haEq, ← hNormPowBound2]; ring⟩
    · obtain ⟨p', b1, q', b2, first_index_card_le_two_pow_T, hNormPowBound2⟩ := t _ b
      exact ⟨_, (g.st _ _ (m a1 b1)).1, _, (g.st _ _ (m a2 b2)).1, a3.mul first_index_card_le_two_pow_T, by rw [← haEq, ← hNormPowBound2]; ring⟩
    · exact ⟨_, (g.st _ _ (g.st _ _ a1).2.1).1, q, hGMono a2, a3, by rw [← haEq]; ring⟩
    obtain rfl | o := eq_or_ne p 0
    · exact ⟨0, hGMono a1, q, hGMono a2, a3, by rw [a3.mul_left_eq_zero.1 haEq]; ext <;> simp⟩
    have := IsUnit.of_mul_eq_one_right _ (z.inv2 (hGMono a1) o)
    refine ⟨q, hGMono a2, p, hGMono a1, this, ?_⟩
    obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (isUnit_of_mul_isUnit_left (haEq ▸ this))
    rw [← haEq]; ext <;> simp [c.ne_zero, c'.ne_zero]
structure UniformPowerComparison (r : K → K → Prop) : Prop where
  zero : ∀ x, x = 0 ↔ r x 0 ∧ r 0 x
  sc : ∀ x y z, z ≠ 0 → (r (x * z ^ 2) (y * z ^ 2) ↔ r x y)
variable (r : K → K → Prop) (r' : K' → K' → Prop)
def withinBounds (S : Set (K × K')) : Prop := ∀ u ∈ S, ∀ v ∈ S, r u.1 v.1 ↔ r' u.2 v.2
def Core : Prop := ∀ d S, S.Finite → withinBounds r r' (valClosure (ack 4 (ack 4 d)) S) → ∀ b, ∃ b', withinBounds r r' (eval (b, b') '' Poly2 d (valClosure 0 S))
variable {r r'}
omit [Field K] [Field K'] in
theorem withinBounds.mono (h : withinBounds r r' S') (s : S ⊆ S') : withinBounds r r' S := fun u a v b => h u (s a) v (s b)
variable (ρ : UniformPowerComparison r) (ρ' : UniformPowerComparison r')
include ρ ρ'
theorem withinBounds.z (h : withinBounds r r' S) (o : 0 ∈ S) : Z S := fun u a => by rw [ρ.zero, ρ'.zero]; exact (h u a 0 o).and (h 0 o u a)
theorem withinBounds.rescaleUnit {G : ℕ → Set (K × K')} (g : StepClosedFiltration G) (s : S ⊆ G 0) (h : withinBounds r r' (G (2 * k + 2))) : withinBounds r r' (valClosure k S) := fun u a v b => by
  have t := FieldClosureComparison.rescaleUnit g s ((h.mono (g.up (Nat.le_add_right _ 2))).z ρ ρ' (g.up (Nat.zero_le _) g.one.1))
  obtain ⟨⟨_, a1, q, a2, a3, rfl⟩, _, b1, q', b2, first_index_card_le_two_pow_T, rfl⟩ := And.intro (t u a) (t v b)
  have m : ∀ {k a b}, a ∈ G k → b ∈ G k → a * b ∈ G (k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
  have := h _ (m (m a1 a2) (m b2 b2)) _ (m (m b1 b2) (m a2 a2))
  obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (a3.mul first_index_card_le_two_pow_T)
  rw [show u * q * q * (q' * q') = u * (q * q') ^ 2 by ring, show v * q' * q' * (q * q) = v * (q * q') ^ 2 by ring] at this
  exact (ρ.sc _ _ _ c.ne_zero).symm.trans (this.trans (ρ'.sc _ _ _ c'.ne_zero))
theorem withinBounds.generatorInAdjoin {β : K × K'} (h : withinBounds r r' (eval β '' Poly2 (2 ^ (2 * k + 2)) (valClosure (8 ^ (2 * k + 2)) S))) : withinBounds r r' (valClosure k (insert β S)) := by
  refine withinBounds.rescaleUnit ρ ρ' (G := fun j => eval β '' Poly2 (2 ^ j) (valClosure (8 ^ j) S)) ⟨⟨⟨_, Poly2.C coe_coeff_ne_zero, eval_C⟩, _, Poly2.C one_mem_val_closure, eval_C⟩, ?_⟩ ?_ h
  · rintro j _ ⟨f, p, rfl⟩
    have := Nat.pow_le_pow_left (show 2 ≤ 8 by omega) j
    have := Nat.two_pow_pos j
    exact ⟨⟨f, Poly2.up p, rfl⟩, ⟨_, Poly2.up (Poly2.neg2 p), eval_neg _ _⟩, by
      rintro _ ⟨g, q, rfl⟩; exact ⟨⟨_, Poly2.up (Poly2.add p q), eval_add⟩, _, Poly2.up (Poly2.mul p q), eval_mul⟩⟩
  · rintro _ (rfl | a); exacts [⟨_, Poly2.X, eval_X⟩, ⟨_, Poly2.C (base_proof a), eval_C⟩]
end
end PureShimuraBounds2.FieldClosureComparison
