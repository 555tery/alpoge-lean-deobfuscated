/- Reading edition
Characterizes weighted tuple bounds using a coordinate of maximal valuation and
establishes closure properties for these bounds and finite linear combinations of
sections.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

open ArithmeticCore.Hyperbolic2 ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.TraceSectionBounds

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def Dominated (ξ : Fin n → K) (J : ℕ) (w : K) : Prop :=
  Dominates2 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ J) w

variable {ξ : Fin n → K} {J J' : ℕ} {w w' : K}

theorem weighted_tuple_bound_iff_max : Dominated k ξ J w ↔
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∀ i0 : Fin (n + 1), (∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) →
        O.valuation w ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) ^ J := by
  constructor
  · intro h O hO i0 hmax
    obtain ⟨j, hj⟩ := h O hO
    rw [map_pow] at hj
    exact hj.trans (pow_le_pow_left₀ zero_le (hmax j) J)
  · intro h O hO
    obtain ⟨i0, hi0Max⟩ := Finite.exists_max fun i => O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i)
    exact ⟨i0, by rw [map_pow]; exact h O hO i0 hi0Max⟩

theorem one_le_max_valuation_cons_one {O : ValuationSubring K} {i0 : Fin (n + 1)}
    (hmax : ∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) :
    1 ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) := by
  simpa using hmax 0

theorem Dominated.zero24 : Dominated k ξ J 0 :=
  weighted_tuple_bound_iff_max.2 fun O _ _ _ => by simp

theorem Dominated.add (h : Dominated k ξ J w) (h' : Dominated k ξ J w') :
    Dominated k ξ J (w + w') := by
  refine weighted_tuple_bound_iff_max.2 fun O hO i0 hmax => ?_
  exact (O.valuation.map_add w w').trans
    (max_le (weighted_tuple_bound_iff_max.1 h O hO i0 hmax) (weighted_tuple_bound_iff_max.1 h' O hO i0 hmax))

theorem Dominated.smul (c : k) (h : Dominated k ξ J w) :
    Dominated k ξ J (algebraMap k K c * w) := by
  refine weighted_tuple_bound_iff_max.2 fun O hO i0 hmax => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans
    (weighted_tuple_bound_iff_max.1 h O hO i0 hmax)

theorem Dominated.mul (h : Dominated k ξ J w) (h' : Dominated k ξ J' w') :
    Dominated k ξ (J + J') (w * w') := by
  refine weighted_tuple_bound_iff_max.2 fun O hO i0 hmax => ?_
  rw [map_mul, pow_add]
  exact mul_le_mul' (weighted_tuple_bound_iff_max.1 h O hO i0 hmax) (weighted_tuple_bound_iff_max.1 h' O hO i0 hmax)

theorem Dominated.mono (hIndexJ : J ≤ J') (h : Dominated k ξ J w) : Dominated k ξ J' w := by
  refine weighted_tuple_bound_iff_max.2 fun O hO i0 hmax => ?_
  exact (weighted_tuple_bound_iff_max.1 h O hO i0 hmax).trans (pow_le_pow_right₀ (one_le_max_valuation_cons_one hmax) hIndexJ)

theorem Dominated.sum2 {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ a ∈ s, Dominated k ξ J (f a)) :
    Dominated k ξ J (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Dominated.zero24 : Dominated k ξ J 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem CoordinateDomination.linear_combination3 {N r E : ℕ} {x : Fin N → K} (c : Fin r → k) (s : Fin r → K)
    (h : ∀ a, CoordinateDomination k x ξ E J (s a)) :
    CoordinateDomination k x ξ E J (∑ a, algebraMap k K (c a) * s a) := by
  intro b
  rw [Finset.sum_mul]
  refine Dominated.sum2 _ _ fun a _ => ?_
  rw [mul_assoc]
  exact Dominated.smul (c a) (h a b : Dominated k ξ J _)

theorem CoordinateDomination.dominated {E : ℕ} (Y : ImportedModel k K) {s : K} (h : CoordinateDomination k Y.x ξ E J s) :
    Dominated k ξ J s := by
  simpa [Dominated, Y.x_zero] using h 0

end ArithmeticCore.Hyperbolic2.TraceSectionBounds
