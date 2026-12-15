/- Reading edition
Shows that a surjective algebra map sends iterated logarithmic derivative ideals along its
kernel into ordinary iterated derivative ideals of the image.
-/

import Mathlib
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.L.LogarithmicDerivativeIdeals
import R.AdditionalResults.D.DerivationDescentAlongSurjections

namespace SchemeGeometry

variable (k : Type*) [CommRing k] {S T : Type*} [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

theorem map_logDerivIdeal_ker_le (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (J : Ideal S) :
    Ideal.map f.toRingHom (logDerivIdeal k (RingHom.ker f.toRingHom) J)
      ≤ derivIdeal k (Ideal.map f.toRingHom J) := by
  rw [Ideal.map_le_iff_le_comap, logDerivIdeal_le_iff]
  constructor
  · intro x hx
    rw [Ideal.mem_comap]
    exact le_derivIdeal k (Ideal.map f.toRingHom J) (Ideal.mem_map_of_mem f.toRingHom hx)
  · intro D hD x hx
    have hD' : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom :=
      (mem_preservingDerivations k (RingHom.ker f.toRingHom) D).mp hD
    have hmem : f x ∈ Ideal.map f.toRingHom J := Ideal.mem_map_of_mem f.toRingHom hx
    have h2 := deriv_mem_derivIdeal k (Ideal.map f.toRingHom J)
      (descendedDerivation f hf D hD') hmem
    rw [descended_derivation_apply_map] at h2
    rw [Ideal.mem_comap]
    exact h2

theorem map_iterated_logDerivIdeal_ker_le (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (iteratedLogDerivIdeal k (RingHom.ker f.toRingHom) r J)
      ≤ iteratedDerivIdeal k r (Ideal.map f.toRingHom J) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [iteratedLogDerivIdeal_succ, iteratedDerivIdeal_succ]
      exact (map_logDerivIdeal_ker_le k f hf _).trans (derivIdeal_monotone k ih)

theorem map_logDerivIdeal_le_of_eq_ker (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (J : Ideal S) :
    Ideal.map f.toRingHom (logDerivIdeal k P J) ≤ derivIdeal k (Ideal.map f.toRingHom J) := by
  subst hP
  exact map_logDerivIdeal_ker_le k f hf J

theorem map_iterated_log_deriv_le_of_eq_ker (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (iteratedLogDerivIdeal k P r J)
      ≤ iteratedDerivIdeal k r (Ideal.map f.toRingHom J) := by
  subst hP
  exact map_iterated_logDerivIdeal_ker_le k f hf r J

end SchemeGeometry
