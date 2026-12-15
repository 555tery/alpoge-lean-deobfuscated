/- Reading edition
Factors exponential values of weighted pairings over binary products and finite stacks by
separating tensor sums, weights, and cardinality normalization factors.
-/

module

public import P.Auxiliary.C.CompatibilityLimitsAndEigenMatrixRanks
public import P.Auxiliary.T.TaggedMatrixLimits
public import P.Auxiliary.G.GadgetSubstitutionValueSandwich

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ControlledTensorSubstitution
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F : Flat) (s G : ℝ)

private theorem pairing_mul_tensor_factor (t : Compatibility B) (u : Compatibility A) (t' : Compatibility B')
    (u' : Compatibility A') (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (contract2 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) * u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))

private theorem upperStack_pairing_mul (t : Compatibility B) (u : Compatibility A) (t' : Compatibility B') (u' :
    Compatibility A') (K) (z) :
    (contract2 s (t.mul t') (u.mul u') K).UpperStack z =
      (t.UpperStack (fun l => z (.inl (.inl l))) + u.UpperStack fun l => z (.inr (.inl l))) +
        (t'.UpperStack (fun l => z (.inl (.inr l))) + u'.UpperStack fun l => z (.inr (.inr l))) :=
  (kernel_pair_upper_stack ..).trans ((congrArg₂ (· + ·) (Compatibility.upper_stack_mul ..)
      (Compatibility.upper_stack_mul ..)).trans (add_add_add_comm ..))

private theorem upperStack_mul_pairings (t : Compatibility B) (u : Compatibility A) (t' : Compatibility B') (u' :
    Compatibility A') (k k') (z) :
    ((contract2 s t u k).mul (contract2 s t' u' k')).UpperStack z =
      (t.UpperStack (fun l => z (.inl (.inl l))) + u.UpperStack fun l => z (.inl (.inr l))) +
        (t'.UpperStack (fun l => z (.inr (.inl l))) + u'.UpperStack fun l => z (.inr (.inr l))) :=
  (StackedPowers.upper_stack_mul ..).trans (congrArg₂ (· + ·) (kernel_pair_upper_stack ..) (kernel_pair_upper_stack ..))

theorem pairing_mul_ex (t : Compatibility B) (u : Compatibility A) (t' : Compatibility B') (u' : Compatibility A')
    (k : B → A → ℚ) (k' : B' → A' → ℚ) :
    (contract2 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (contract2 s t u k).ex F G * (contract2 s t' u' k').ex F G := by
  rw [← WeightedTensor.ex_mul]
  refine WeightedTensor.ex_eq_of_mutual_reachability F G ?_ ?_
  · refine WeightedTensor.Reaches.of_local_factorization (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact pairing_mul_tensor_factor s t u t' u' k k' z
    · rw [upperStack_pairing_mul, upperStack_mul_pairings]
      rfl
  · refine WeightedTensor.Reaches.of_local_factorization (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((pairing_mul_tensor_factor ..).trans rfl)
    · rw [upperStack_pairing_mul, upperStack_mul_pairings]
      rfl

theorem exp_neg_log_card_prod [Nonempty A] [Nonempty B] : Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]

theorem pair_ex_eq_zero_of_isEmpty [IsEmpty A] (t u : Compatibility A) : (pair2 s t u).ex F G = 0 :=
  WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun _ => Fintype.sum_empty _)

theorem pair_eq_shifted_diagonal (t u : Compatibility A) :
    pair2 s t u = (contract2 s t u fun β α => ratIndicator (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem matrixPair_eq_pairing_up {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Compatibility A) (a : ι →
    Compatibility A) (m : Matrix κ ι ℚ) :
    matrixPair s b a m = (contract2 s (Compatibility.matrixBlock b) (Compatibility.matrixBlock a) fun β α =>
        ratIndicator (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (contract2 s (Compatibility.matrixBlock b) (Compatibility.matrixBlock a) k).up _) (funext₂ fun _ _ =>
      ite_eq_rat_indicator_mul _)

theorem pair_ex_mul (t u : Compatibility A) (t' u' : Compatibility B) :
    (pair2 s (t.mul t') (u.mul u')).ex F G = (pair2 s t u).ex F G * (pair2 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [pair_ex_eq_zero_of_isEmpty, pair_ex_eq_zero_of_isEmpty, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [pair_ex_eq_zero_of_isEmpty, pair_ex_eq_zero_of_isEmpty F s G t', mul_zero]
  simp only [pair_eq_shifted_diagonal, WeightedTensor.ex_up, exp_neg_log_card_prod, Prod.ext_iff, rat_indicator_and]
  rw [pairing_mul_ex F s G t u t' u' (fun β α => ratIndicator (β = α)) fun β α => ratIndicator (β = α), mul_mul_mul_comm]

theorem stack_ex_eq_prod (Y : P → WeightedTensor) : (StackedPowers.stack Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · simp only [WeightedTensor.ex_eq_exp_of_ne_zero F G (StackedPowers.stack_tensor_ne_zero h),
      WeightedTensor.ex_eq_exp_of_ne_zero F G (h _), StackedPowers.value_stack_eq_sum F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (not_not.1 hp))]
    exact WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, Compatibility (ℬ p)) (u : ∀ p, Compatibility (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem pairing_stack_tensor_factor (z) : (contract2 s (Compatibility.stack t) (Compatibility.stack u) fun β α =>
    ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) * (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)

private theorem upperStack_pairing_stack (K) (z) : (contract2 s (Compatibility.stack t) (Compatibility.stack u) K).UpperStack z =
    ∑ p, ((t p).UpperStack (fun l => z (.inl ⟨p, l⟩)) + (u p).UpperStack fun l => z (.inr ⟨p, l⟩)) :=
  (kernel_pair_upper_stack ..).trans ((congrArg₂ (· + ·) (Compatibility.upper_stack_stack ..)
      (Compatibility.upper_stack_stack ..)).trans sum_add_distrib.symm)

omit [DecidableEq P] in
private theorem upperStack_stack_pairings (z) : (StackedPowers.stack fun p => contract2 s (t p) (u p) (k p)).UpperStack z =
    ∑ p, ((t p).UpperStack (fun l => z ⟨p, .inl l⟩) + (u p).UpperStack fun l => z ⟨p, .inr l⟩) :=
  (StackedPowers.upper_stack_stack ..).trans (sum_congr rfl fun _ _ => kernel_pair_upper_stack ..)

theorem pairing_stack_ex : (contract2 s (Compatibility.stack t) (Compatibility.stack u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (contract2 s (t p) (u p) (k p)).ex F G := by
  rw [← stack_ex_eq_prod]
  refine WeightedTensor.ex_eq_of_mutual_reachability F G ?_ ?_
  · refine WeightedTensor.Reaches.of_local_factorization (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact pairing_stack_tensor_factor s t u k z
    · rw [upperStack_pairing_stack, upperStack_stack_pairings]
      rfl
  · refine WeightedTensor.Reaches.of_local_factorization (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((pairing_stack_tensor_factor ..).trans rfl)
    · rw [upperStack_pairing_stack, upperStack_stack_pairings]
      rfl

theorem exp_neg_log_card_pi (h : ∀ p, Nonempty (𝒜 p)) : Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]

theorem pair_ex_stack (t u : ∀ p, Compatibility (𝒜 p)) :
    (pair2 s (Compatibility.stack t) (Compatibility.stack u)).ex F G = ∏ p, (pair2 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [pair_eq_shifted_diagonal, WeightedTensor.ex_up, exp_neg_log_card_pi s G h, funext_iff,
      rat_indicator_forall, prod_mul_distrib]
    rw [pairing_stack_ex F s G t u fun _ β α => ratIndicator (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [pair_ex_eq_zero_of_isEmpty, prod_eq_zero (mem_univ p) (pair_ex_eq_zero_of_isEmpty ..)]

end AuxiliaryTheory.PlanarValuation.ControlledTensorSubstitution
