/- Reading edition
Constructs rational restrictions from diagonal tensors, groups tensor powers of sums by
subset cardinality, and expresses edge diagonals as products of individual diagonals.
-/

module

public import P.Auxiliary.D.DominationOfRationalTensors

@[expose] public section

open Finset

namespace AuxiliaryTheory.RationalPoint2

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def one2 (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : one2 V ≠ 0 := fun h => by simpa [one2] using congrFun h fun _ => ()

theorem restricts_diagonal_of_sum_prod [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    RatRestricts S (diagonalIndicator (A := A) (univ : Finset V)) := by
  have hS : S = ∑ a, fun z : ∀ v, X v => ∏ v, α a v (z v) := funext fun z => by simp [h]
  rw [hS]
  refine (RatRestricts.sum2 fun a => RatRestricts.prod_coeff_dominated (α a) (one_ne_zero' (V := V))).trans ?_
  exact RatRestricts.sub' (fun _ x => x.1) fun x => by simp [tensor2, one2]

theorem push_bool_diagonal_restricts [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    RatRestricts (push h (diagonalIndicator (A := Bool) (univ : Finset V))) (diagonalIndicator (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty V' := ⟨h v₀⟩
  refine restricts_diagonal_of_sum_prod (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b : Bool, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v hvEq => hvEq ▸ H v⟩
  simp only [Fintype.prod_boole, key, push, diagonalIndicator, mem_univ, forall_const]
  rw [Fintype.sum_eq_single (z (h v₀) v₀)]
  · exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl
  · exact fun b hb => ite_eq_right fun H => hb (H v₀).symm

theorem subset_prod_restricts_tensorPow (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    RatRestricts (fun z : ∀ v, Fin n → X v => (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (tensor2 (scale2 k S) (scale2 (n - k) T)) := by
  have hc : sᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hs]
  refine RatRestricts.sub' (fun _ x => (fun j => x ((s.equivFinOfCardEq hs).symm j),
    fun j => x ((sᶜ.equivFinOfCardEq hc).symm j))) fun z => ?_
  simp only [tensor2, scale2]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ, ← (s.equivFinOfCardEq hs).symm.prod_comp,
    ← (sᶜ.equivFinOfCardEq hc).symm.prod_comp]

theorem exists_tensorPow_add_expansion [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, scale2 n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      RatRestricts (W k) (tensor2 (diagonalIndicator (A := powersetCard k (univ : Finset (Fin n))) univ)
          (tensor2 (scale2 k S) (scale2 (n - k) T))) := by
  refine ⟨fun k => ∑ s : powersetCard k (univ : Finset (Fin n)),
    fun z => (∏ i ∈ s.1, S fun v => z v i) * ∏ i ∈ s.1ᶜ, T fun v => z v i, funext fun z => ?_,
    fun k => RatRestricts.sum2 fun s => subset_prod_restricts_tensorPow S T s.1 (mem_powersetCard.1 s.2).2⟩
  simp only [scale2, Pi.add_apply, Finset.sum_apply]
  rw [prod_add, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_coe_sort]
  simp only [compl_eq_univ_sdiff]

omit [Fintype V] in
theorem diagonalIndicator_pair {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    diagonalIndicator {u, v} z = if z u = z v then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_and, and_true]
  exact ⟨fun H => H.1, fun H => ⟨H, H.symm⟩⟩

omit [Fintype V] in
theorem edgeDiagonal_eq_bigTensor {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    edgeDiagonal en A = bigTensor (X := fun e _ => A e) fun e => diagonalIndicator (A := A e) {en e false, en e true} := by
  funext z
  simp only [edgeDiagonal, bigTensor, diagonalIndicator_pair, Fintype.prod_boole]

theorem nonpos_of_forall_nat_mul_le {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact absurd (h n) (not_le.2 ((div_lt_iff₀ (not_le.1 ha)).1 hn))

end AuxiliaryTheory.RationalPoint2
