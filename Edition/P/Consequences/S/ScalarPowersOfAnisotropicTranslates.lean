/- Reading edition
Bounds by k − 1 the number of scalars t for which (tI + J)ᵏ is scalar when J is
anisotropic traceless and 0 < k < p.
-/

module
public import P.Consequences.P.PowersOfShiftedTracelessMatrices

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem IsAnisotropicTraceless.card_scalar_pow_translates_le (hIndexJ : IsAnisotropicTraceless J) (hp :
    p ≠ 2) {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    (Finset.univ.filter fun t : ZMod p => IsScalarMatrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)).card ≤ k - 1 := by
  obtain ⟨P, Q, hdeg, hcoeff, hPowBound8⟩ := IsAnisotropicTraceless.exists_polynomials_add_scalar_pow hIndexJ k
  have hkReal : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hkReal (by simpa using hcoeff.symm)
  have hsub : (Finset.univ.filter fun t : ZMod p =>
      IsScalarMatrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)) ⊆ Q.roots.toFinset := by
    intro t ht
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp ht).2
    rw [hPowBound8] at hc
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    by_contra hNonzero
    have hQJLe := eq_sub_of_add_eq' hc
    refine IsAnisotropicTraceless.not_scalar hIndexJ hp ⟨(Q.eval t)⁻¹ * (c - P.eval t), ?_⟩
    rw [mul_smul, sub_smul, ← hQJLe, smul_smul, inv_mul_cancel₀ hNonzero, one_smul]
  calc _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ k - 1 := hdeg

end ArithmeticResults.DegreeTheory
