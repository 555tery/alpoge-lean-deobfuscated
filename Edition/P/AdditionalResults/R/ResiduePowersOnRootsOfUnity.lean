/- Reading edition
Shows that an automorphism inducing the qth power map on residues raises Nth roots of
unity to the qth power when the place does not divide N.
-/

import P.AdditionalResults.P.PadicNormDescentViaRootsOfUnity
import P.AdditionalResults.F.FinitePlaceEmbeddingsAndNormProducts

namespace Hypotheses.Inertia3

open NumberField AbelianVarietyArithmetic
variable {K : ComplexSubfield}
variable [NumberField K] {w : FinitePlace6 K}

theorem map_root_of_unity_eq_pow (E : CoordinateRankEmbedding w) {N q : ℕ} (hw : ¬ placeDividesInt w N) {g : RingAut AlgNumbers} (hg : ActsByResiduePower E.e q g)
    {z : AlgNumbers} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.place_divides_iff_prime_dvd, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (ArithmeticAuxiliaries.norm_eq_one_of_pow_eq_one2 hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (ArithmeticAuxiliaries.one_le_norm_sub_of_distinct_roots hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R (absoluteGaloisGroup K) M}
end Hypotheses.Inertia3
