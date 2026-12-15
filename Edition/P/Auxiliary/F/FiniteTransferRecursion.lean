/- Reading edition
Expresses weighted sums over finite state paths by recursive transfer operations and
proves preservation of exponent support and an explicit weighted norm bound.
-/

module

public import P.Auxiliary.W.WeightedPushforwardsAndRankBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def transfer2 : {B : ℕ} → (Fin B → S → S → LaurentPoly) → (S → LaurentPoly) → S → LaurentPoly
  | 0, _, v => v
  | _ + 1, transitionWeights2, v => fun s => ∑ s', transitionWeights2 0 s s' * transfer2 (fun c => transitionWeights2 c.succ) v s'

lemma transfer_succ {B : ℕ} (transitionWeights2 : Fin (B + 1) → S → S → LaurentPoly) (v : S → LaurentPoly) (s : S) :
    transfer2 transitionWeights2 v s = ∑ s', transitionWeights2 0 s s' * transfer2 (fun c => transitionWeights2 c.succ) v s' := rfl

lemma sum_mul_transfer_succ {B : ℕ} (u : S → LaurentPoly) (transitionWeights2 : Fin (B + 1) → S → S → LaurentPoly) (v : S → LaurentPoly) :
    ∑ s, u s * transfer2 transitionWeights2 v s = ∑ s', (∑ s, u s * transitionWeights2 0 s s') * transfer2 (fun c =>
        transitionWeights2 c.succ) v s' := by
  simp only [transfer_succ transitionWeights2, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma sum_fin_succ_cons {n : ℕ} (G : (Fin (n + 1) → S) → LaurentPoly) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma path_sum_eq_transfer {B : ℕ} (u : S → LaurentPoly) (transitionWeights2 : Fin B → S → S → LaurentPoly) (v : S → LaurentPoly) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, transitionWeights2 c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * transfer2 transitionWeights2 v s := by
  induction B generalizing u with
  | zero => rw [sum_fin_succ_cons]; simp [transfer2]
  | succ B ih =>
    rw [sum_mul_transfer_succ, ← ih, sum_fin_succ_cons, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, ← Fin.succ_castSucc]
    ring

lemma transfer_support_bounds {B : ℕ} {transitionWeights2 : Fin B → S → S → LaurentPoly} {v : S →
    LaurentPoly} (h : ∀ c s s', VarsInRange lo hi (transitionWeights2 c s s'))
    (hWitness : ∀ s, VarsInRange lo hi (v s)) (s : S) : VarsInRange lo hi (transfer2 transitionWeights2 v s) := by
  induction B generalizing s with
  | zero => exact hWitness s
  | succ B ih => exact VarsInRange.sum2 fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma transfer_norm_bound {B g m : ℕ} {transitionWeights2 : Fin B → S → S → LaurentPoly} {v : S → LaurentPoly} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', norm2 D (transitionWeights2 c s s') ≤ 2 ^ m) (hWitness : ∀ s, norm2 D (v s) ≤ 2 ^ m) (s : S) :
    norm2 D (transfer2 transitionWeights2 v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [transfer2] using hWitness s
  | succ B ih =>
    refine (norm_sum_le2 _ _).trans ((sum_norm_le_of_card_bound hS fun s' =>
      norm_mul_le_pow_add (h 0 s s') (ih (fun c => h c.succ) s')).trans (le_of_eq ?_))
    congr 1
    ring

end
end AuxiliaryTheory.SignedSumProduct
