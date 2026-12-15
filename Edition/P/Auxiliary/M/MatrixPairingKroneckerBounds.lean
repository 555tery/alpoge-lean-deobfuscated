/- Reading edition
Bounds exponential matrix pairing values for Kronecker products from both sides and
derives a lower bound for finite tensor powers.
-/

module

public import P.Auxiliary.M.MatrixBlockProductLocalizations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ControlledTensorSubstitution
open Compatibility
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype ι] [Fintype κ]
  [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem pairing_comap_equiv (t : Compatibility B) (u : Compatibility A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (contract2 s (t.comap2 φ) (u.comap2 ψ) fun β α => k (φ β) (ψ α)) = contract2 s t u k :=
  kernel_pair_comap s t u φ ψ fun _ => Fintype.sum_equiv φ _ _ fun _ => Fintype.sum_equiv ψ _ _ fun _ => rfl

section mul
variable (b : κ → Compatibility A) (a : ι → Compatibility A) (m : Matrix κ ι ℚ) (b' : κ' → Compatibility B) (a' : ι' → Compatibility B)
  (m' : Matrix κ' ι' ℚ)

private theorem matrixPair_ex_mul_eq_kronecker [Nonempty A] [Nonempty B] : (matrixPair s b a m).ex F G * (matrixPair s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (contract2 s (blockProduct2 b b') (blockProduct2 a a')
      fun β α => ratIndicator (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [matrixPair_eq_pairing_up, matrixPair_eq_pairing_up, WeightedTensor.ex_up, WeightedTensor.ex_up,
      mul_mul_mul_comm, exp_neg_log_card_prod, ← pairing_mul_ex,
    ← pairing_comap_equiv _ _ (Equiv.prodProdProdComm κ κ' A B) (Equiv.prodProdProdComm ι ι' A B)]
  refine congrArg (fun k => _ * (contract2 s (blockProduct2 b b') (blockProduct2 a a') k).ex F G) (funext₂ fun β α => ?_)
  rw [Prod.ext_iff, rat_indicator_and]
  exact mul_mul_mul_comm ..

theorem mul_ex_le_kronecker_ex [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (matrixPair s b a m).ex F G * (matrixPair s b' a' m').ex F G ≤
      (matrixPair s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [matrixPair_ex_mul_eq_kronecker, matrixPair_eq_pairing_up, WeightedTensor.ex_up]
  exact mul_le_mul_of_nonneg_left ((kernel_pair_forward_of_loc (blockProduct_loc_matrixBlock b b')
      (blockProduct_loc_matrixBlock a a') _).commutant_bound_of_pow_sub.ex_le F hG)
    (Real.exp_pos _).le

private theorem pairing_blockProduct_upper_bound {C : Type} [Fintype C] (t : Compatibility C) (k : C → (ι × ι') × A × B → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (contract2 s t (matrixBlock fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (contract2 s t (blockProduct2 a a') k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  refine ((kernel_pair_forward_of_loc (Loc.refl2 t) (matrixBlock_loc_blockProduct_step a a')
      k).commutant_bound_of_pow_sub.ex_le F hG).trans
    ((ex_shifted_step_le_origin F s t _ _ _ (blockProduct2 a a').d (q₀ := .inl none) rfl k hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((kernel_pair_forward_of_loc (Loc.refl2 t) (zero_step_loc_blockProduct a a') k).commutant_bound_of_pow_sub.ex_le F hG)
          (Real.exp_pos _).le))
  rintro (l | l)
  exacts [matrix_block_norm_le hR ha l, matrix_block_norm_le hR ha' l]

theorem kronecker_ex_le_mul_ex_error [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (matrixPair s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (matrixPair s b a m).ex F G * (matrixPair s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [matrixPair_ex_mul_eq_kronecker, matrixPair_eq_pairing_up, WeightedTensor.ex_up, mul_assoc, mul_add,
      add_comm, add_div, Real.exp_add, ← mul_assoc (WeightedTensor.ex ..)]
  refine mul_le_mul_of_nonneg_left ((pairing_blockProduct_upper_bound F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [kernel_pair_ex_swap, kernel_pair_ex_swap F G s (blockProduct2 b b')]
  exact pairing_blockProduct_upper_bound F b b' _ _ hR hb hb' hG
end mul

theorem pow_ex_le_tensorPower_ex {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → Compatibility A)
    (a : ι → Compatibility A) (m : Matrix κ ι ℚ) : (matrixPair s b a m).ex F G ^ Fintype.card P ≤
      (matrixPair s (fun g : P → κ => Compatibility.stack fun p => b (g p)) (fun f : P → ι => Compatibility.stack fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ¬∀ _ : P, Nonempty A
  · obtain ⟨p, hp⟩ := not_forall.1 hA
    have := not_nonempty_iff.1 hp
    rw [WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun _ => Fintype.sum_empty _), zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
    exact WeightedTensor.ex_nonneg ..
  rw [← card_univ, ← prod_const, matrixPair_eq_pairing_up, matrixPair_eq_pairing_up, WeightedTensor.ex_up,
      WeightedTensor.ex_up, prod_mul_distrib,
    exp_neg_log_card_pi s G (not_not.1 hA), ← pairing_stack_ex,
    ← pairing_comap_equiv _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
      (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    ((kernel_pair_forward_of_loc (blockStack_loc_matrixBlock b)
        (blockStack_loc_matrixBlock a) _).commutant_bound_of_pow_sub.ex_le F hG)) (prod_nonneg fun _ _ =>
        (Real.exp_pos _).le)
  refine congrArg (fun k => (contract2 s (blockStack b P) (blockStack a P) k).ex F G) (funext₂ fun β α => ?_)
  rw [funext_iff, rat_indicator_forall]
  exact prod_mul_distrib

theorem matrix_pair_ex_pow_le_stack {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : Compatibility A) (a : ι → Compatibility A) :
    (matrixPair s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (matrixPair s (fun _ : Unit => Compatibility.stack fun _ : P => t) (fun f : P → ι => Compatibility.stack fun p => a (f p))
        fun _ _ => 1).ex F G := by
  refine (pow_ex_le_tensorPower_ex F hG _ a _).trans_eq ?_
  rw [← matrix_pair_ex_reindex F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
  exact congrArg (fun m => (matrixPair s _ _ m).ex F G) (Matrix.ext fun _ _ => prod_const_one)

end AuxiliaryTheory.PlanarValuation.ControlledTensorSubstitution
