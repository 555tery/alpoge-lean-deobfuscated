/- Reading edition
Shows every positive m ≤ F divides qⁿ(q^(t·F!) − 1) when F ≤ n, hence any nonzero M with
|M| ≤ F divides q^(n+t·F!) − qⁿ.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

private theorem dvd_pow_mul_factorial_period (q : ℤ) (F n t : ℕ) (hFn : F ≤ n) :
    ∀ m : ℕ, m ≠ 0 → m ≤ F → (m : ℤ) ∣ q ^ n * (q ^ (t * F.factorial) - 1) := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; exact_mod_cast one_dvd _
  | prime_pow p k hp hk =>
    intro _ hpk
    have hpPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_cases hpq : (p : ℤ) ∣ q
    · have hUpper13 : k ≤ n := ((Nat.lt_pow_self hp.one_lt).le.trans hpk).trans hFn
      apply Dvd.dvd.mul_right
      push_cast
      exact (pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hUpper13)
    · have hcop : IsCoprime q ((p ^ k : ℕ) : ℤ) := by
        push_cast
        exact ((hpPrimeInt.coprime_iff_not_dvd.mpr hpq).pow_left).symm
      have hDegree : (p ^ k).totient ∣ t * F.factorial :=
        (Nat.dvd_factorial (Nat.totient_pos.mpr (pow_pos hp.pos k))
          ((Nat.totient_le _).trans hpk)).mul_left t
      obtain ⟨c, hc⟩ := hDegree
      have hunit : IsUnit (q : ZMod (p ^ k)) := by
        obtain ⟨a, b, hab⟩ := hcop
        have h := congrArg (Int.cast : ℤ → ZMod (p ^ k)) hab
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
          add_zero, Int.cast_one] at h
        exact isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact h⟩
      have hPowBound8 : (q : ZMod (p ^ k)) ^ (p ^ k).totient = 1 := by
        have h := ZMod.pow_totient hunit.unit
        rw [Units.ext_iff, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h
        exact h
      have hCongr3 : ((p ^ k : ℕ) : ℤ) ∣ q ^ (t * F.factorial) - 1 := by
        rw [← CharP.intCast_eq_zero_iff (ZMod (p ^ k)) (p ^ k), hc, pow_mul]
        push_cast
        rw [hPowBound8, one_pow, sub_self]
      exact Dvd.dvd.mul_left hCongr3 _
  | coprime a b ha hb hab iha ihb =>
    intro _ hAux13
    have ha0 : a ≠ 0 := by omega
    have hNonneg6 : b ≠ 0 := by omega
    have haF : a ≤ F := (Nat.le_mul_of_pos_right a (by omega)).trans hAux13
    have hbF : b ≤ F := (Nat.le_mul_of_pos_left b (by omega)).trans hAux13
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd (iha ha0 haF) (ihb hNonneg6 hbF)

theorem pow_periodic_mod_bound : FactorialPeriodPowerCongruence := by
  intro q M F hM hMFBound n t hFn
  have hEstimate20 : M.natAbs ≤ F := by
    rw [Int.abs_eq_natAbs] at hMFBound
    exact_mod_cast hMFBound
  have key := dvd_pow_mul_factorial_period q F n t hFn M.natAbs (Int.natAbs_ne_zero.mpr hM)
    hEstimate20
  rw [Int.natCast_dvd] at key
  have heq : q ^ (n + t * F.factorial) - q ^ n = q ^ n * (q ^ (t * F.factorial) - 1) := by
    ring
  rw [heq]
  exact Int.natAbs_dvd_natAbs.mp key

end ArithmeticCore.Roth2.Subspace2
