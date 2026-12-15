/- Reading edition
Constructs a ring of pairs with Witt-style addition twisted by ε via the carry polynomial
and Frobenius-twisted multiplication, verifying ring axioms from carry identities in
characteristic p.
-/

module
public import P.AbelianHeights.A.AlgebraicInputStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

@[ext]
private structure TwistedWittPair (p : ℕ) {K : Type} [CommRing K] (ε : K) where
  fst : K
  snd : K

namespace TwistedWittPair

variable {p : ℕ} {K : Type} [CommRing K] {ε : K}

private instance : Zero (TwistedWittPair p ε) := ⟨⟨0, 0⟩⟩

private instance : One (TwistedWittPair p ε) := ⟨⟨1, 0⟩⟩

private instance : Add (TwistedWittPair p ε) :=
  ⟨fun v w => ⟨v.fst + w.fst, v.snd + w.snd - ε * wittCarrySubtrahend p v.fst w.fst⟩⟩

private instance : Neg (TwistedWittPair p ε) :=
  ⟨fun v => ⟨-v.fst, -v.snd + ε * wittCarrySubtrahend p v.fst (-v.fst)⟩⟩

private instance : Mul (TwistedWittPair p ε) :=
  ⟨fun v w => ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩⟩

private theorem zero_def2 : (0 : TwistedWittPair p ε) = ⟨0, 0⟩ := rfl

private theorem one_eq_mk4 : (1 : TwistedWittPair p ε) = ⟨1, 0⟩ := rfl

private theorem add_def2 (v w : TwistedWittPair p ε) :
    v + w = ⟨v.fst + w.fst, v.snd + w.snd - ε * wittCarrySubtrahend p v.fst w.fst⟩ := rfl

private theorem neg_def2 (v : TwistedWittPair p ε) :
    -v = ⟨-v.fst, -v.snd + ε * wittCarrySubtrahend p v.fst (-v.fst)⟩ := rfl

private theorem mul_def2 (v w : TwistedWittPair p ε) :
    v * w = ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩ := rfl

private abbrev commRingOf [hp : Fact p.Prime] [CharP K p] (h : CarryCocycleIdentities) :
    CommRing (TwistedWittPair p ε) :=
  CommRing.ofMinimalAxioms
    (fun u v w => by
      ext
      · simp only [add_def2]; ring
      · simp only [add_def2]
        linear_combination (-ε) * (h p hp.out K u.fst v.fst w.fst).2.1)
    (fun v => by ext <;> simp [zero_def2, add_def2, carry_zero_left])
    (fun v => by
      ext
      · simp [neg_def2, add_def2, zero_def2]
      · simp only [neg_def2, add_def2, zero_def2]
        rw [(h p hp.out K (-v.fst) v.fst 0).1]; ring)
    (fun u v w => by ext <;> simp only [mul_def2] <;> ring)
    (fun v w => by ext <;> simp only [mul_def2] <;> ring)
    (fun v => by ext <;> simp [one_eq_mk4, mul_def2])
    (fun u v w => by
      ext
      · simp only [add_def2, mul_def2]; ring
      · simp only [add_def2, mul_def2]
        rw [add_pow_char, (h p hp.out K v.fst w.fst u.fst).2.2]; ring)

end TwistedWittPair

theorem exists_twisted_witt_ring : TruncatedWittReduction := by
  intro h p _ K _ _ ε
  let := TwistedWittPair.commRingOf (ε := ε) h
  refine ⟨TwistedWittPair p ε, inferInstance,
    { toFun := TwistedWittPair.fst, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }, TwistedWittPair.snd, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun v w hvw => TwistedWittPair.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw),
    fun x => ⟨⟨x.1, x.2⟩, rfl⟩⟩

end ArithmeticCore.AbelianHeights2.SlotRelation
