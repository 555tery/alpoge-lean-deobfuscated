/- Reading edition
Defines appending one base digit to a residue modulo a prime power, proving its value
formula, injectivity, compatibility with natural casts and multiplication by the prime,
plus a clamped finite index helper.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates

def joinDigits (p n : ℕ) (x : ZMod (p ^ n)) (d : ZMod p) : ZMod (p ^ (n + 1)) :=
  ((x.val + p ^ n * d.val : ℕ) : ZMod (p ^ (n + 1)))

theorem add_mul_lt_pow_succ {p n x d : ℕ} (hx : x < p ^ n) (hd : d < p) : x + p ^ n * d < p ^ (n + 1) := by
  calc x + p ^ n * d < p ^ n + p ^ n * d := by omega
    _ = p ^ n * (d + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hd
    _ = p ^ (n + 1) := (pow_succ p n).symm

theorem val_joinDigits {p n : ℕ} [NeZero p] (x : ZMod (p ^ n)) (d : ZMod p) :
    (joinDigits p n x d).val = x.val + p ^ n * d.val := by
  unfold joinDigits
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (add_mul_lt_pow_succ (ZMod.val_lt x) (ZMod.val_lt d))]

theorem joinDigits_cast_down {p n : ℕ} [NeZero p] (x : ZMod (p ^ n)) (d : ZMod p) :
    (((joinDigits p n x d).val : ℕ) : ZMod (p ^ n)) = x := by
  rw [val_joinDigits, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem joinDigits_injective {p n : ℕ} [NeZero p] :
    Function.Injective fun residuePair : ZMod (p ^ n) × ZMod p => joinDigits p n residuePair.1 residuePair.2 := by
  rintro ⟨x, d⟩ ⟨x', d'⟩ h
  have hValEq := congrArg ZMod.val h
  simp only [val_joinDigits] at hValEq
  have hpn : 0 < p ^ n := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) n
  have h1 : x.val = x'.val := by
    have := congrArg (· % p ^ n) hValEq
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt x),
      Nat.mod_eq_of_lt (ZMod.val_lt x')] using this
  have h2 : d.val = d'.val := by
    have := congrArg (· / p ^ n) hValEq
    simpa [Nat.add_mul_div_left _ _ hpn, Nat.div_eq_of_lt (ZMod.val_lt x),
      Nat.div_eq_of_lt (ZMod.val_lt x')] using this
  rw [Prod.mk.injEq]
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem joinDigits_natCast {p n : ℕ} [NeZero p] (m : ℕ) :
    joinDigits p n (m : ZMod (p ^ n)) ((m / p ^ n : ℕ) : ZMod p) = (m : ZMod (p ^ (n + 1))) := by
  unfold joinDigits
  rw [ZMod.val_natCast, ZMod.val_natCast, ← Nat.mod_mul, ← pow_succ, ZMod.natCast_mod]

def toFinClamped (c : ℕ) [NeZero c] (m : ℕ) : Fin c := if h : m < c then ⟨m, h⟩ else 0

theorem val_toFinClamped {c : ℕ} [NeZero c] {m : ℕ} (h : m < c) : (toFinClamped c m).val = m := by
  simp [toFinClamped, h]

theorem emod_add_mul_toFinClamped_eq {Q c : ℕ} [NeZero c] (hQ : 0 < Q) {L : ℤ} (h0 : 0 ≤ L) (h1 : L < (c * Q : ℕ)) :
    L % Q + Q * ((toFinClamped c (L.toNat / Q)).val : ℤ) = L := by
  have hm : L.toNat / Q < c := by
    rw [Nat.div_lt_iff_lt_mul hQ]
    generalize c * Q = K at h1
    omega
  rw [val_toFinClamped hm, Int.natCast_div, Int.toNat_of_nonneg h0]
  rw [Int.emod_def]
  ring

theorem val_add_mul_toFinClamped_eq {Q c : ℕ} [NeZero c] [NeZero Q] {L : ℤ} (h0 : 0 ≤ L) (h1 : L < (c * Q : ℕ)) :
    (((L : ZMod Q).val : ℕ) : ℤ) + Q * ((toFinClamped c (L.toNat / Q)).val : ℤ) = L := by
  rw [ZMod.val_intCast]
  exact emod_add_mul_toFinClamped_eq (Nat.pos_of_ne_zero (NeZero.ne Q)) h0 h1

theorem prime_mul_val_cast_eq {p n : ℕ} [NeZero p] {y : ZMod (p ^ n)} {Y : ℤ} (hy : y = (Y : ZMod (p ^ n))) :
    ((p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) = (((p : ℤ) * Y : ℤ) : ZMod (p ^ (n + 1))) := by
  have h1 : ((y.val : ℤ) : ZMod (p ^ n)) = (Y : ZMod (p ^ n)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hy]
  rw [ZMod.intCast_eq_intCast_iff] at h1
  have h2 := Int.ModEq.mul_left' (c := (p : ℤ)) (Int.ModEq.symm (Int.ModEq.symm h1))
  have h3 : ((p : ℤ) * ((p ^ n : ℕ) : ℤ)) = ((p ^ (n + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [h3] at h2
  have h4 := (ZMod.intCast_eq_intCast_iff _ _ _).2 h2
  push_cast at h4 ⊢
  exact h4

theorem prime_mul_joinDigits_eq {p n : ℕ} [NeZero p] {y : ZMod (p ^ n)} {Y : ℤ} (hy : y = (Y : ZMod (p ^ n)))
    (d : ZMod p) : (p : ZMod (p ^ (n + 1))) * joinDigits p n y d = (((p : ℤ) * Y : ℤ) : ZMod (p ^ (n + 1))) := by
  rw [← prime_mul_val_cast_eq hy]
  unfold joinDigits
  have h : ((p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1)))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  push_cast at h ⊢
  linear_combination ((d.val : ZMod (p ^ (n + 1)))) * h

theorem card_filter_val_lt_or_le {N : ℕ} [NeZero N] (K M : ℕ) :
    (Finset.univ.filter fun x : ZMod N => x.val < K ∨ M ≤ x.val).card ≤ K + (N - M) := by
  calc (Finset.univ.filter fun x : ZMod N => x.val < K ∨ M ≤ x.val).card
      ≤ (Finset.range K ∪ Finset.Ico M N).card := by
        apply Finset.card_le_card_of_injOn ZMod.val
        · intro x hx
          have hx' : x.val < K ∨ M ≤ x.val := by simpa using hx
          simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
            Set.mem_Ico]
          have := ZMod.val_lt x
          omega
        · intro x _ y _ h
          exact ZMod.val_injective _ h
    _ ≤ (Finset.range K).card + (Finset.Ico M N).card := Finset.card_union_le _ _
    _ = K + (N - M) := by rw [Finset.card_range, Nat.card_Ico]

end ZeroEstimates
