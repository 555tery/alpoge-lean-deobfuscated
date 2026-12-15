/- Reading edition
Bounds the nilpotence exponent by the rank of a finite free algebra and derives
divisibility of a polynomial power from vanishing at every field-valued root.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.MonicRootVanishing
open Polynomial

variable {A : Type} [CommRing A] [IsDomain A]

theorem nilpotent_pow_basis_card_eq_zero {B : Type} [CommRing B] [Algebra A B] {d : ℕ}
    (b : Module.Basis (Fin d) A B) {x : B} (hx : IsNilpotent x) : x ^ d = 0 := by
  classical
  set M := Algebra.leftMulMatrix b x
  have hM : IsNilpotent M := hx.map (Algebra.leftMulMatrix b)
  have hc : M.charpoly = X ^ d := by
    have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM
    rw [Fintype.card_fin] at h
    exact sub_eq_zero.mp (h.eq_zero)
  have hCayley := Matrix.aeval_self_charpoly M
  rw [hc, map_pow, aeval_X] at hCayley
  apply Algebra.leftMulMatrix_injective b
  rw [map_pow, map_zero]
  exact hCayley

theorem pow_mod_monic_eq_zero_of_vanishing {W f : A[X]} (hW : W.Monic)
    (hf : ∀ (K : Type) [Field K] [Algebra A K] (θ : K), aeval θ W = 0 → aeval θ f = 0) :
    f ^ W.natDegree %ₘ W = 0 := by
  classical
  rw [modByMonic_eq_zero_iff_dvd hW, ← AdjoinRoot.mk_eq_zero, map_pow]
  apply nilpotent_pow_basis_card_eq_zero (AdjoinRoot.powerBasisAux' hW)
  rw [nilpotent_iff_mem_prime]
  intro P hP
  rw [← Ideal.algebraMap_residueField_eq_zero]
  have key := hf P.ResidueField (algebraMap (AdjoinRoot W) P.ResidueField (AdjoinRoot.root W)) (by
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero])
  rwa [aeval_algebraMap_apply, AdjoinRoot.aeval_eq] at key

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.MonicRootVanishing
