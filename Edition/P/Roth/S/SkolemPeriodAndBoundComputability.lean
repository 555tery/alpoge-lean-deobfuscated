/- Reading edition
Combines computability of factorials, torsion bounds and bounded sums to establish
computability of the Skolem period, zero-set bound and Skolem bound.
-/

module

public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

variable {α : Type*} [Primcodable α]

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrec_nat_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_nat_add2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow.to_comp.comp hf hg

private theorem computable_nat_factorial6 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_nat_factorial.to_comp.comp hf

private theorem computable_sum_range9 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => ∑ i ∈ Finset.range (N a), F a i := by
  refine (Computable.nat_rec (h := fun a p => F a p.1 + p.2) hN (.const 0)
    (Primrec.nat_add.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; exact Nat.add_comm _ _

private theorem computable_torsion_bound {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound2 (d a) := by
  unfold torsionBound2
  exact computable_nat_pow2 (computable_nat_mul2 (.const 2) hd) (computable_nat_add2 hd (.const 1))

private theorem computable_skolem_period {N : α → ℕ} (hN : Computable N) :
    Computable fun a => skolemResiduePeriod (N a) := by
  unfold skolemResiduePeriod
  exact computable_nat_factorial6 (computable_torsion_bound (computable_nat_factorial6 hN))

private theorem computable_skolem_aux_factor {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => polyCoeffBound (N a) (M a) := by
  unfold polyCoeffBound
  exact computable_nat_mul2 (computable_nat_factorial6 hN) (computable_nat_pow2 (computable_nat_mul2
    (computable_nat_pow2 hN hN) (computable_nat_pow2 (computable_nat_add2 hM (.const 1)) hN)) hN)

private theorem computable_skolem_four_param_aux {N M L R : α → ℕ} (hN : Computable N)
    (hM : Computable M) (hL : Computable L) (hR : Computable R) :
    Computable fun a => zeroSetConst (N a) (M a) (L a) (R a) := by
  unfold zeroSetConst
  exact computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2 (computable_nat_pow2 hN (.const 2))
    (computable_nat_pow2 (computable_nat_add2 hM (.const 1)) hL))
    (computable_nat_pow2 (computable_nat_mul2 (.const 2) hL) hN)) hR

private theorem computable_skolem_aux_bound {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => zeroThreshold (N a) (M a) := by
  unfold zeroThreshold
  exact computable_skolem_four_param_aux hN hM (computable_skolem_period hN)
    (computable_skolem_aux_factor hN hM)

private theorem computable_ternary_bound_of_order {A : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => sumConstA A (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), A p.2 (N p.1) d :=
    computable_sum_range9 (computable_nat_add2 (computable_nat_factorial6 hN') (.const 1))
      (hA.comp (Computable.pair (Computable.snd.comp .fst)
        (Computable.pair (hN'.comp .fst) .snd)))
  unfold sumConstA
  exact computable_sum_range9 (computable_nat_add2 hN (.const 1)) inner

private theorem computable_binary_bound_of_order {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => sumConstC C (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), C p.2 d :=
    computable_sum_range9 (computable_nat_add2 (computable_nat_factorial6 hN') (.const 1))
      (hC.comp (Computable.pair (Computable.snd.comp .fst) .snd))
  unfold sumConstC
  exact computable_sum_range9 (computable_nat_add2 hN (.const 1)) inner

private theorem computable_zero_set_aux {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => levelBound A C (N a) (M a) := by
  have hR := computable_skolem_aux_bound hN hM
  unfold levelBound
  exact computable_nat_add2 (computable_nat_add2 (computable_nat_mul2 (computable_ternary_bound_of_order hA hN)
    (computable_nat_add2 (computable_nat_add2 (computable_nat_add2 (.const 1)
      (computable_nat_mul2 (computable_skolem_period hN) (computable_nat_add2 hM (.const 1))))
      (computable_nat_mul2 hN hR))
      (computable_nat_mul2 (computable_binary_bound_of_order hC hN) (computable_nat_add2 hM (.const 2))))) hR)
    (.const 1)

private theorem computable_zero_set_bound {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => zeroPeriodicityCutoff A C (N a) (M a) := by
  have term : Computable fun p : α × ℕ =>
      skolemResiduePeriod p.2 * (levelBound A C p.2 (M p.1) + 1) :=
    computable_nat_mul2 (computable_skolem_period .snd)
      (computable_nat_add2 (computable_zero_set_aux hA hC .snd (hM.comp .fst)) (.const 1))
  unfold zeroPeriodicityCutoff
  exact computable_nat_add2 (computable_sum_range9 (computable_nat_add2 hN (.const 1)) term) hN

private theorem computable_skolem_bound_of {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => zeroSearchCutoff A C (N a) (M a) := by
  unfold zeroSearchCutoff
  exact computable_nat_add2 (computable_zero_set_bound hA hC hN hM) (computable_skolem_period hN)

theorem computable_skolem_period_and_bounds : SkolemBoundsComputableSpec := by
  intro A C hA hC
  exact ⟨computable_skolem_period Computable.id,
    computable_zero_set_bound hA hC .fst .snd,
    computable_skolem_bound_of hA hC .fst .snd⟩

end ArithmeticCore.Roth2.Subspace2
