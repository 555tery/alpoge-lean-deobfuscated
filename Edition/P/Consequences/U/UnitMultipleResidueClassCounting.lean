/- Reading edition
Combines per-residue-class point counts to produce φ(M)·n integer pairs satisfying a
predicate, each congruent modulo M to a unit multiple of a fixed coprime pair.
-/

module
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace ArithmeticResults

theorem exists_large_finset_in_unit_multiple_classes {M n : ℕ} (hM : 1 ≤ M) {c₀ d₀ : ℤ} (hcd : IsCoprime c₀ d₀)
    (P : ℤ × ℤ → Prop)
    (h : ∀ c d : ℤ, ∃ s : Finset (ℤ × ℤ), n ≤ s.card ∧
      ∀ v ∈ s, P v ∧ v.1 ≡ c [ZMOD M] ∧ v.2 ≡ d [ZMOD M]) :
    ∃ T : Finset (ℤ × ℤ), M.totient * n ≤ T.card ∧ ∀ v ∈ T, P v ∧
      ∃ u : ℤ, IsCoprime u M ∧ v.1 ≡ u * c₀ [ZMOD M] ∧ v.2 ≡ u * d₀ [ZMOD M] := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨a, b, hab⟩ := hcd
  choose s hs using fun u : (ZMod M)ˣ =>
    h (((u : ZMod M).val : ℤ) * c₀) (((u : ZMod M).val : ℤ) * d₀)
  have hcast : ∀ u : (ZMod M)ˣ, ((((u : ZMod M).val : ℤ)) : ZMod M) = u := fun u => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · rw [Finset.card_biUnion]
    · calc M.totient * n = ∑ _u : (ZMod M)ˣ, n := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
        _ ≤ ∑ u, (s u).card := Finset.sum_le_sum fun u _ => (hs u).1
    · intro u _ u' _ huu'
      rw [Function.onFun, Finset.disjoint_left]
      intro v hWitness hv'
      apply huu'
      obtain ⟨-, h1, h2⟩ := (hs u).2 v hWitness
      obtain ⟨-, hFirst, h2'⟩ := (hs u').2 v hv'
      have e1 := (ZMod.intCast_eq_intCast_iff _ _ M).2 (h1.symm.trans hFirst)
      have e2 := (ZMod.intCast_eq_intCast_iff _ _ M).2 (h2.symm.trans h2')
      have e : ((a * c₀ + b * d₀ : ℤ) : ZMod M) = 1 := by rw [hab, Int.cast_one]
      simp only [Int.cast_mul, Int.cast_add, hcast] at e1 e2 e
      apply Units.ext
      calc (u : ZMod M) = u * (a * c₀ + b * d₀) := by rw [e, mul_one]
        _ = a * (u * c₀) + b * (u * d₀) := by ring
        _ = a * (u' * c₀) + b * (u' * d₀) := by rw [e1, e2]
        _ = u' * (a * c₀ + b * d₀) := by ring
        _ = u' := by rw [e, mul_one]
  · intro v hWitness
    obtain ⟨u, -, hWitness⟩ := Finset.mem_biUnion.1 hWitness
    obtain ⟨hP, h1, h2⟩ := (hs u).2 v hWitness
    refine ⟨hP, _, ?_, h1, h2⟩
    have hu : IsUnit (((u : ZMod M).val : ℕ) : ZMod M) := by
      rw [ZMod.natCast_zmod_val]; exact u.isUnit
    exact Nat.isCoprime_iff_coprime.2 ((ZMod.isUnit_iff_coprime _ _).1 hu)

end ArithmeticResults
