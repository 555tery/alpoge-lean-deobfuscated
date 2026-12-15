/- Reading edition
Proves computability of the truncated auxiliary degree bound, the truncated count height
bound, and the bundled explicit height bounds.
-/

module
public import P.Roth.R.ReductionChainToMainBounds
public import P.Roth.C.ComputableStepBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2

theorem computable_truncated_aux_degree_bound {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => truncatedAuxDegreeBound (n a) (d a) (t a) := by
  have hr : Computable fun a => factorGroupingRadius (n a) (d a) (t a) :=
    computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hn) (computable_nat_add hd
        (computable_nat_const 1))) (computable_nat_add ht (computable_nat_const 1))
  have hν : Computable fun a => auxiliaryDegreeParameter (d a) (t a) :=
    computable_nat_mul (computable_nat_add (computable_nat_mul (computable_nat_const 3) hd) (computable_nat_const 4))
        (computable_nat_add ht (computable_nat_const 1))
  have hR5 : Computable fun a => factorGroupingRadius (n a) (d a) (t a) ^ 2 := computable_nat_pow hr (computable_nat_const 2)
  exact computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_add hR5 (computable_nat_const 1))
      (computable_nat_add (computable_nat_add (computable_auxDegreeBound hn hd ht)
        (computable_nat_pow (computable_nat_add (computable_nat_add hd (computable_nat_mul (computable_nat_const 2) hν))
            (computable_nat_const 2)) (computable_nat_const 8))) (computable_nat_const 1)))
    (computable_nat_mul (computable_nat_const 2) hR5)) (computable_nat_const 7)

theorem computable_truncated_height_bound {α : Type} [Primcodable α] {B : ℕ → ℕ} (modelInst : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => truncatedCountHeightBound B (n a) (d a) (t a) := by
  have hk := computable_truncated_aux_degree_bound hn hd ht
  have hB : Computable fun a => B (truncatedAuxDegreeBound (n a) (d a) (t a)) := modelInst.comp hk
  have hL : Computable fun a =>
      logHeightThresholdConstant (B (truncatedAuxDegreeBound (n a) (d a) (t a))) (B (truncatedAuxDegreeBound (n a) (d a) (t a)))
        (truncatedAuxDegreeBound (n a) (d a) (t a)) :=
    computable_nat_mul (computable_nat_add (computable_nat_add hB hB) (computable_nat_const 1))
        (computable_nat_pow (computable_nat_add hk (computable_nat_const 1)) (computable_nat_const 2))
  exact computable_nat_mul (computable_nat_add hL (computable_nat_const 1)) (computable_nat_pow (computable_nat_add hd
      (computable_nat_const 2)) (computable_nat_const 2))

theorem explicit_bounds_computable : ExplicitBoundsComputable := by
  intro B modelInst
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_truncated_height_bound modelInst h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hDistLe5 : Computable fun a : ℕ × ℕ => a.1 + 2 := computable_nat_add hd (computable_nat_const 2)
  have hN : Computable fun a : ℕ × ℕ => chernoffDimensionParameter (a.1 + 2) a.2 :=
    computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 12) (computable_nat_add
        (primrec_log_two2.to_comp.comp hDistLe5) (computable_nat_const 1)))
      (computable_nat_pow (computable_nat_add ht (computable_nat_const 1)) (computable_nat_const 2))) (computable_nat_const 2)
  have hT : Computable fun a : ℕ × ℕ => chernoffStepParameter a.2 := computable_nat_add (computable_nat_mul
      (computable_nat_const 12) ht) (computable_nat_const 11)
  exact computable_nat_add (computable_nat_mul (computable_nat_add hd (computable_nat_const 6))
      (computable_nat_add (computable_truncated_height_bound modelInst hN hDistLe5 hT)
      (computable_nat_mul (computable_nat_mul (computable_nat_const 8) (computable_nat_add hd (computable_nat_const 4)))
          (computable_nat_add ht (computable_nat_const 1)))))
    (computable_nat_mul (computable_nat_mul (computable_nat_const 6) (computable_nat_add ht (computable_nat_const 1))) hN)

end ArithmeticCore.Roth2
