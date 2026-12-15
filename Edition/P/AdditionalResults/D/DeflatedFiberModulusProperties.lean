/- Reading edition
Shows the shifted fiber parameter lies between p and 2p, that its product with a large
prime has the prescribed residue, is coprime to p, and is injective in the prime.
-/

module
public import P.AdditionalResults.S.SL2LiftCounting

@[expose] public section

namespace SL2LiftCounting

theorem le_deflatedFiber (p : ℕ) (c₀ : ZMod p) (l : ℕ) : p ≤ liftedQuotient p c₀ l :=
  Nat.le_add_right _ _

theorem deflatedFiber_lt_two_mul {p : ℕ} [NeZero p] (c₀ : ZMod p) (l : ℕ) : liftedQuotient p c₀ l < 2 * p := by
  have := ZMod.val_lt (c₀ * (l : ZMod p)⁻¹)
  unfold liftedQuotient
  omega

theorem deflatedFiber_mul_cast_eq {p : ℕ} [Fact p.Prime] (c₀ : ZMod p) {l : ℕ} (hl : (l : ZMod p) ≠ 0) :
    ((liftedQuotient p c₀ l * l : ℕ) : ZMod p) = c₀ := by
  have hcop : l.Coprime p := by
    refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_))
    rwa [← ZMod.natCast_eq_zero_iff]
  unfold liftedQuotient
  push_cast
  rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (l : ZMod p),
    ZMod.coe_mul_inv_eq_one l hcop, mul_one]

theorem coprime_deflatedFiber_mul {p : ℕ} (hp : p.Prime) {c₀ : ZMod p} (hc₀ : c₀ ≠ 0) {l : ℕ}
    (hl : l.Prime) (hLabelBound : p < l) : p.Coprime (liftedQuotient p c₀ l * l) := by
  have := Fact.mk hp
  have hLowerBound : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hLabelBound.ne ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  rw [hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, deflatedFiber_mul_cast_eq c₀ hLowerBound]
  exact hc₀

theorem deflatedFiber_mul_injOn {p : ℕ} [NeZero p] (c₀ : ZMod p) :
    Set.InjOn (fun l => liftedQuotient p c₀ l * l) {l | l.Prime ∧ 2 * p ≤ l} := by
  intro l hl l' hl' h
  simp only at h
  have hdvd : l ∣ liftedQuotient p c₀ l' * l' := h ▸ dvd_mul_left l _
  rcases hl.1.dvd_mul.1 hdvd with hc | hc
  · have hpos : 0 < liftedQuotient p c₀ l' :=
      lt_of_lt_of_le (NeZero.pos p) (le_deflatedFiber p c₀ l')
    have := Nat.le_of_dvd hpos hc
    have := deflatedFiber_lt_two_mul c₀ l'
    have := hl.2
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hl.1 hl'.1).1 hc

end SL2LiftCounting
