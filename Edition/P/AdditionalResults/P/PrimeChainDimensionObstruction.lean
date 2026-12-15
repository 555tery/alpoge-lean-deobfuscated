/- Reading edition
Uses Krull dimension eight to find an intermediate prime in a nine-step ideal chain whose
power lies in the preceding ideal after multiplication by an element outside the prime.
-/

import Mathlib
import P.AdditionalResults.M.MultiplicityEstimateReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z

theorem coordinate_ring_krull_dim : ringKrullDim ArithmeticCompatibleForms = 8 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem minimal_prime_power_mul_le_ideal {R : Type} [CommRing R] [IsNoetherianRing R] (I p : Ideal R)
    (hp : p ∈ I.minimalPrimes) : ∃ e : R, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I := by
  classical
  have hpP : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  let S := hfin.toFinset.erase p
  let A : Ideal R := S.inf id
  have hA : ¬ A ≤ p := by
    intro h
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' hpP).1 h
    have hq' := Finset.mem_erase.1 hq
    have hqm : q ∈ I.minimalPrimes := hfin.mem_toFinset.1 hq'.2
    exact hq'.1 (le_antisymm hqp (hp.2 hqm.1 hqp))
  obtain ⟨e, hEMemA, hep⟩ := SetLike.not_le_iff_exists.1 hA
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_refl I.radical)
    (IsNoetherian.noetherian I.radical)
  refine ⟨e ^ c, fun h => hep (hpP.mem_of_pow_mem _ h), c, ?_⟩
  rw [← Ideal.span_singleton_pow, ← mul_pow]
  refine le_trans (Ideal.pow_right_mono ?_ c) hc
  rw [← Ideal.sInf_minimalPrimes]
  refine le_sInf fun q hq => ?_
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_le_right
  · have hQMemS : q ∈ S := Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩
    refine le_trans (Ideal.mul_le_left (I := Ideal.span {e}) (J := p)) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Finset.inf_le hQMemS : A ≤ id q) hEMemA

theorem chain_of_normal (I : ℕ → Ideal ArithmeticCompatibleForms) (q : Ideal ArithmeticCompatibleForms) (hmono : ∀ r < 9, I r ≤ I (r + 1))
    (hNoPrime : ∀ r < 9, ¬ ∃ p : Ideal ArithmeticCompatibleForms, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q) :
    ∀ n ≤ 9, ∀ P ∈ (I n).minimalPrimes, P ≤ q →
      ∃ s : LTSeries (PrimeSpectrum ArithmeticCompatibleForms), s.length = n ∧ s.last.asIdeal = P := by
  intro n
  induction n with
  | zero =>
    intro _ P hP _
    exact ⟨RelSeries.singleton _ ⟨P, hP.1.1⟩, rfl, rfl⟩
  | succ n ih =>
    intro hn P hP hPLe8
    have : P.IsPrime := hP.1.1
    obtain ⟨P', hP', hPPrimeLeP⟩ :=
      Ideal.exists_minimalPrimes_le ((hmono n (by omega)).trans hP.1.2)
    by_cases heq : P' = P
    · exact absurd ⟨P', hP', heq ▸ hP.1.2, hPPrimeLeP.trans hPLe8⟩ (hNoPrime n (by omega))
    · obtain ⟨s, hs, hInductionResult⟩ := ih (by omega) P' hP' (hPPrimeLeP.trans hPLe8)
      have hlt : s.last < ⟨P, hP.1.1⟩ := by
        change s.last.asIdeal < P
        rw [hInductionResult]
        exact lt_of_le_of_ne hPPrimeLeP heq
      exact ⟨s.snoc ⟨P, hP.1.1⟩ hlt, by simp [hs], by simp⟩

end CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

theorem exists_intermediate_prime_power : CyclicIsogenyBounds.PeriodMethod.Z.AlgebraicFunctionBasics := by
  intro I q hq hmono hChainCondition
  by_contra hno
  have hNoPrime : ∀ r < 9, ¬ ∃ p : Ideal ArithmeticCompatibleForms, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q := by
    rintro r hr ⟨p, hp, h1, h2⟩
    obtain ⟨e, he, c, hc⟩ := minimal_prime_power_mul_le_ideal (I r) p hp
    exact hno ⟨r, hr, p, hp.1.1, h1, h2, e, he, c, hc⟩
  obtain ⟨P, hP, hPLe8⟩ := Ideal.exists_minimalPrimes_le hChainCondition
  obtain ⟨s, hs, -⟩ := chain_of_normal I q hmono hNoPrime 9 le_rfl P hP hPLe8
  have h := Order.LTSeries.length_le_krullDim s
  rw [hs] at h
  have hKrullDimEqEight : Order.krullDim (PrimeSpectrum ArithmeticCompatibleForms) = 8 := coordinate_ring_krull_dim
  rw [hKrullDimEqEight] at h
  exact absurd h (by decide)

end CyclicIsogenyBounds.PeriodMethod
