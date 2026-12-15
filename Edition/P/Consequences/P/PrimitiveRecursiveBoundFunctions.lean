/- Reading edition
Shows functions defined by iterated step recursion are primitive recursive, and applies
this to prove two auxiliary bound functions on triples of naturals are primitive
recursive.
-/

module
public import P.Consequences.E.ExplicitNumberFieldPolynomialTransfer

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

private theorem primrec_iterate_recursion {σ : Type*} [Primcodable σ] {step : σ → σ} {a : σ → ℕ} {b : σ → ℕ → ℕ}
    {F : ℕ → σ → ℕ} (h0 : ∀ s, F 0 s = a s) (hs : ∀ k s, F (k + 1) s = b s (F k (step s)))
    (hStep17 : Primrec step) (ha : Primrec a) (hb : Primrec₂ b) : Primrec₂ F := by
  have CanMatch : Primrec fun p : ℕ × σ => step^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (hStep17.comp₂ Primrec₂.right)
  have hg : Primrec₂ fun (p : ℕ × σ) (q : ℕ × ℕ) => b (step^[p.1 - (q.1 + 1)] p.2) q.2 :=
    hb.comp₂ (CanMatch.comp₂ ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.fst)).to₂)
      (Primrec.snd.comp Primrec.snd).to₂
  have hG := Primrec.nat_rec (ha.comp CanMatch) hg
  have key : ∀ (k : ℕ) (s : σ) (i : ℕ), i ≤ k →
      i.rec (motive := fun _ => ℕ) (a (step^[k] s)) (fun j acc => b (step^[k - (j + 1)] s) acc) =
        F i (step^[k - i] s) := by
    intro k s i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      have hki : k - i = (k - (i + 1)) + 1 := by omega
      simp only [ih (by omega), hs, hki, Function.iterate_succ_apply']
  refine (hG.comp (Primrec.fst.pair Primrec.snd) Primrec.fst).of_eq fun p => ?_
  rw [key p.1 p.2 p.1 le_rfl, Nat.sub_self, Function.iterate_zero, id]

attribute [local irreducible] splitAbcPrecisionIndex splitGapErrorBound descentDegreeBound descentHeightBound
    gapTransferErrorBound degreeHeightBound

private theorem primrec_step : Primrec stepTriple :=
  (primrec_descent_degree_bound.comp Primrec.fst).pair ((primrec_descent_height_bound.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.nat_mul.comp Primrec.fst
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))

private theorem primrec_firstAux : Primrec₂ descentAbcPrecisionIndex :=
  primrec_iterate_recursion (fun _ => rfl) (fun _ _ => rfl) primrec_step primrec_split_abc_precision_index
    (Primrec.nat_max.comp₂ (primrec_split_abc_precision_index.comp₂ Primrec₂.left) Primrec₂.right)

private theorem primrec_secondAux : Primrec₂ descentGapErrorBound := by
  have hc : Primrec fun s : ℕ × ℕ × ℕ => gapTransferErrorBound (descentDegreeBound s.1) (descentHeightBound s.1 s.2.1) +
      degreeHeightBound (descentDegreeBound s.1) (descentHeightBound s.1 s.2.1 + s.2.1) := by
    have hd := primrec_descent_degree_bound.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
    have hC := primrec_descent_height_bound.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ)) (Primrec.fst.comp Primrec.snd)
    exact Primrec.nat_add.comp (primrec_gap_transfer_error_bound.comp hd hC)
      (divisor_gap_cost_primrec.comp hd (Primrec.nat_add.comp hC (Primrec.fst.comp Primrec.snd)))
  refine primrec_iterate_recursion (b := fun s x => max (splitGapErrorBound s.1 s.2.1 s.2.2) (x +
      (gapTransferErrorBound (descentDegreeBound s.1) (descentHeightBound s.1 s.2.1) +
        degreeHeightBound (descentDegreeBound s.1) (descentHeightBound s.1 s.2.1 + s.2.1))))
    (fun _ => rfl) (fun _ _ => by simp only [descentGapErrorBound, Nat.add_assoc]) primrec_step primrec_split_gap_error_bound
    (Primrec.nat_max.comp₂ (primrec_split_gap_error_bound.comp₂ Primrec₂.left)
      (Primrec.nat_add.comp₂ Primrec₂.right (hc.comp₂ Primrec₂.left)))

private theorem primrec_succ_middle : Primrec fun t : ℕ × ℕ × ℕ => (t.1, t.2.1 + 1, t.2.2) :=
  Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))

theorem primrec_degreeBound : Primrec (fun t : ℕ × ℕ × ℕ => polynomialTransferDenominator t.1 t.2.1 t.2.2) :=
  primrec_firstAux.comp Primrec.fst primrec_succ_middle

theorem primrec_exponentBound : Primrec (fun t : ℕ × ℕ × ℕ => polynomialTransferConstant t.1 t.2.1 t.2.2) :=
  primrec_secondAux.comp Primrec.fst primrec_succ_middle

end ArithmeticResults
