/- Reading edition
Proves that variable-count iteration of a computable natural-number function is computable
and deduces that the growth-amplification operator preserves computability.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

namespace ArithmeticCore.V.Vojta

private theorem computable_iterate5 {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun p : ℕ × ℕ => G^[p.1] p.2 := by
  have h : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) p.2 (fun _ y => G y) p.1 :=
    Computable.nat_rec Computable.fst Computable.snd
      (hG.comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨n, b⟩ := p
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

theorem computable_amplify_growth : GrowthAmplificationComputable := fun G hG => by
  have hI := computable_iterate5 hG
  have hIterate2 : Computable fun b : ℕ => G^[99] b :=
    hI.comp ((Computable.const 99).pair Computable.id)
  exact (hI.comp (hIterate2.pair Computable.id)).of_eq fun b => rfl

end ArithmeticCore.V.Vojta
