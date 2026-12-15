/- Reading edition
Uses eventual invariance of prime-to-residue-characteristic torsion to establish good
reduction above sufficiently large primes and outside a finite set of places.
-/

import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.E.EventualTorsionInvariance

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField

def GoodReductionAlmostEverywhere : Prop := ∀ (K : ComplexSubfield) [NumberField K] (X : AbelianVariety3 K),
  (∃ n, ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 X w) ∧ ∃ S : Finset (FinitePlace6 K), ∀ w ∉ S, GoodReduction3 X w

theorem place_divides_iff_prime_dvd {K : ComplexSubfield} {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) (n : ℕ) : placeDividesInt w n ↔ E.p ∣ n := by
  rw [placeDividesInt, E.above, show ((((n : ℤ) : 𝓞 K) : K) : AlgNumbers) = (n : ℤ) from map_intCast (algebraMap (𝓞 K) AlgNumbers) n,
    map_intCast, AbelianVarietyArithmetic.ArithmeticAuxiliaries.norm_int_cast_eq_padic, Padic.norm_intCast_lt_one_iff, Int.natCast_dvd_natCast]

theorem goodReduction_almost_everywhere : GoodReductionAlmostEverywhere := by
  intro K _ X
  obtain ⟨m, hm⟩ := AbelianVarietyArithmetic.eventual_prime_to_p_invariance K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : FinitePlace6 K, ¬ placeDividesInt w m.factorial → GoodReduction3 X w := fun w hw g ⟨E, hg⟩ n P hn hP =>
    CoordinateFamily.ext (hm E.p E.e (not_le.1 fun le => hw ((place_divides_iff_prime_dvd E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (place_divides_iff_prime_dvd E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.hom hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((place_divides_iff_prime_dvd E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end PeriodLatticeRealization
