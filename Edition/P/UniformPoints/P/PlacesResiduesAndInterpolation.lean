/- Reading edition
Proves uniqueness and scaling properties of residues, finiteness of exceptional places for
finite tuples, and existence of a transcendental function with prescribed residue
conditions.
-/

import P.AdditionalResults.P.PlaceRestrictionAndProductFormula

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.FunctionFieldPlaces
open E291425
variable {k E ν : Type} [Field k] [Field E] [Algebra k E]

theorem residue_unique {v : IndexSet k E} {a : E} {x y : k} (h : v.OrderGE (a - algebraMap k E x) 1) (h' : v.OrderGE (a - algebraMap k E y) 1) : x = y := by
  have := h'.sub2 h
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact sub_eq_zero.1 (v.ordGe_one_algebraMap_iff.1 this)

theorem dominates_mul_sub {v : IndexSet k E} {a b : E} {x y : k} (h : v.OrderGE (a - algebraMap k E x) 1) (h' : v.OrderGE (b - algebraMap k E y) 1) :
    v.OrderGE (a * b - algebraMap k E (x * y)) 1 := by
  have prodB : v.OrderGE b 0 := by simpa using (h'.mono zero_le_one).add (v.ordGe_zero_algebraMap y)
  have := (h.mul prodB).add ((v.ordGe_zero_algebraMap x).mul h')
  rw [add_zero] at this
  convert this using 1
  rw [map_mul]; ring

theorem residue_smul_proportional {v : IndexSet k E} {α : ν → E} {e : E} {T t : ν → k} (h : ∀ j, v.OrderGE (α j - algebraMap k E (T j)) 1) (h' : ∀ j, v.OrderGE ((e • α) j - algebraMap k E (t j)) 1)
    (hTNe4 : T ≠ 0) (t0 : t ≠ 0) : ∃ c ≠ (0 : k), t = c • T := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hTNe4
  have q : t = (t j / T j) • T := funext fun l => by
    have a := dominates_mul_sub (h j) (h' l)
    rw [show α j * (e • α) l = α l * (e • α) j by simp only [Pi.smul_apply, smul_eq_mul]; ring] at a
    have b := residue_unique a (dominates_mul_sub (h l) (h' j))
    have hj' : T j ≠ 0 := hj
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination b
  exact ⟨_, fun z => t0 (by rw [q, z, zero_smul]), q⟩

open MvPolynomial in
theorem aeval_substitution_commutes {τ : Type} (β : ν → MvPolynomial τ E) (c : k) (R : MvPolynomial (Option ν) k) :
    aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (aeval (fun o : Option ν => o.elim (X none) fun l => rename some (β l)) R : MvPolynomial (Option τ) E) =
      aeval β (aeval (fun o : Option ν => o.elim (C c) X) R : MvPolynomial ν k) := by
  have e (f : MvPolynomial τ E) : aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (rename some f) = f := (aeval_rename _ _ _).trans (aeval_X_left_apply f)
  induction R using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add P Q p q => simp only [map_add, p, q]
  | mul_X P o p =>
    simp only [map_mul, p, aeval_X]
    cases o
    · simp [MvPolynomial.algebraMap_apply]
    · exact congrArg _ ((e _).trans (aeval_X β _).symm)

variable [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k E]

theorem infinite_places_of_pole {v : IndexSet k E} {ζ : E} (h : v.ord2 ζ < 0) : Infinite (IndexSet k E) := by
  have z (c : k) : ∃ w : IndexSet k E, w.OrderGE (ζ - algebraMap k E c) 1 := by
    by_contra! n
    have o (w : IndexSet k E) : w.ord2 (ζ - algebraMap k E c) ≤ 0 := by
      by_contra! p
      exact n w ((w.ordGe_ord_self _).mono p)
    have s := (finsum_neg_part_ord_eq_degree (k := k) (ζ - algebraMap k E c)).trans (finsum_pos_part_ord_eq_degree _).symm
    simp only [fun w => max_eq_right (o w), finsum_zero] at s
    have l := single_le_finsum v (hasFiniteSupport_neg_part (ζ - algebraMap k E c)) fun _ => le_max_right _ _
    rw [s] at l
    have g : v.OrderGE (ζ - algebraMap k E c) 0 := (v.ordGe_ord_self _).mono (by have := le_max_left (-v.ord2 (ζ - algebraMap k E c)) 0; omega)
    have g' : v.OrderGE ζ 0 := by simpa using g.add (v.ordGe_zero_algebraMap c)
    rcases v.ordGe_iff.1 g' with e | e
    · simp [e] at h
    · omega
  choose w hw using z
  exact .of_injective w fun c c' e => residue_unique (hw c) (e ▸ hw c')

theorem ratIndicator {g : ℕ} (genus_estimates_of_divisor_lower_bound : ∀ D D' : IndexSet k E →₀ ℕ, g + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : IndexSet k E, v.OrderGE f (D' v - D v))
    (P : IndexSet k E) (Z : Finset (IndexSet k E)) (ne : Z.Nonempty) (hP : P ∉ Z) : ∃ χ : E, Transcendental k χ ∧ indexWeight k χ ≤ g + Z.card ∧
      (∀ w : IndexSet k E, w.OrderGE (χ - algebraMap k E 0) 1 → w = P) ∧ ∀ w ∈ Z, w.OrderGE (χ - algebraMap k E 1) 1 := by
  classical
  obtain ⟨ψ, chart_reciprocal_coord, h⟩ := genus_estimates_of_divisor_lower_bound (.single P (g + Z.card)) (∑ w ∈ Z, .single w 1) (by simp [map_sum])
  have hDataZ (w) (hw : w ∈ Z) : w.val ψ < 1 := by
    have n : P ≠ w := fun e => hP (e ▸ hw)
    refine w.ordGe_one_iff.1 ((h w).mono ?_)
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hw, n]
  have h0 (w) (n : w ≠ P) : w.OrderGE (1 + ψ) 0 := w.ordGe_zero_one.add ((h w).mono (by simp [Finsupp.single_apply, n.symm]; positivity))
  have h1 : P.OrderGE (1 + ψ) (-((g + Z.card : ℕ) : ℤ)) := (P.ordGe_zero_one.mono (by omega)).add ((h P).mono (by rw [Finsupp.single_eq_same]; omega))
  have u1 (w) (hw : w ∈ Z) : w.val (1 + ψ) = 1 := w.val.map_one_add_of_lt (hDataZ w hw)
  obtain ⟨w0, hw0⟩ := ne
  have u0 : 1 + ψ ≠ 0 := fun e => by simpa [e] using u1 w0 hw0
  have e1 : (1 + ψ)⁻¹ - algebraMap k E 1 = -ψ * (1 + ψ)⁻¹ := by rw [map_one]; field_simp; ring
  have f1 (w) (hw : w ∈ Z) : w.OrderGE ((1 + ψ)⁻¹ - algebraMap k E 1) 1 := by
    rw [e1, w.ordGe_one_iff, map_mul, map_inv₀, u1 w hw, Valuation.map_neg]; simpa using hDataZ w hw
  have hAtZero3 (w : IndexSet k E) (hw : w.OrderGE (1 + ψ)⁻¹ 1) : w = P := by
    by_contra n
    have := (h0 w n).mul hw
    rw [mul_inv_cancel₀ u0, zero_add, w.ordGe_one_iff] at this
    simp at this
  refine ⟨(1 + ψ)⁻¹, E291425.transcendental_iff_ne_algebra_map.2 fun c e => ?_, ?_, fun w hw => hAtZero3 w (by simpa using hw), f1⟩
  · have c1 : c = 1 := residue_unique (v := w0) (a := (1 + ψ)⁻¹) (by simp [e]) (f1 w0 hw0)
    subst c1
    exact mul_ne_zero (neg_ne_zero.2 chart_reciprocal_coord) (inv_ne_zero u0) (e1.symm.trans (by simp [e]))
  · obtain ⟨T, t1, t2⟩ := exists_zero_places_sum_eq_degree (k := k) (1 + ψ)⁻¹
    have := (P.ordGe_iff.1 h1).resolve_left u0
    rcases Finset.subset_singleton_iff.1 (fun w hw => Finset.mem_singleton.2 (hAtZero3 w ((w.ordGe_ord_self _).mono ((t1 w).1 hw))) : T ⊆ {P}) with e | e
    · rw [e, Finset.sum_empty] at t2; omega
    · rw [e, Finset.sum_singleton, IndexSet.order_inv2] at t2; omega

theorem finite_places_without_tuple_residue [Finite ν] (α : ν → E) : {w : IndexSet k E | ¬ ∃ t : ν → k, ∀ j, w.OrderGE (α j - algebraMap k E (t j)) 1}.Finite := by
  refine (Set.finite_iUnion fun j => finite_ord_ne_zero (k := k) (α j)).subset fun w hw => ?_
  by_contra n
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at n
  choose t ht using fun j => w.exists_const_order_sub_ge_one (n j ▸ w.ordGe_ord_self (α j))
  exact hw ⟨t, ht⟩

end UniformPoints2.FunctionFieldPlaces
