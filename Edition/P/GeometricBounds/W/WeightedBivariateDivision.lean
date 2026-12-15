/- Reading edition
Proves a weighted division algorithm for bivariate polynomials, writing any polynomial G
as F * Q + H with X0-degree of H strictly less than b when F has leading weighted terms
X1ᵃ - X0ᵇ.
-/

import Mathlib

noncomputable section

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.WeightedBivariateDivision
open MvPolynomial

variable {R : Type} [CommRing R]

theorem exists_weighted_div_mod {a b : ℕ} (hb : 0 < b) {F : MvPolynomial (Fin 2) R}
    (hF : ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b) (G : MvPolynomial (Fin 2) R) :
    ∃ Q H : MvPolynomial (Fin 2) R, G = F * Q + H ∧ ∀ m ∈ H.support, m 0 < b := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, 0, Subsingleton.elim _ _, by simp⟩
  set L := F - X 1 ^ a + X 0 ^ b with hL
  have hLBound : ∀ m ∈ L.support, m 0 < b := fun m hm => by
    have h1 := hF m hm
    by_contra h
    have h2 : b * a ≤ m 0 * a := Nat.mul_le_mul_right a (not_lt.mp h)
    nlinarith
  set e := finSuccEquiv R 1
  set p : Polynomial (MvPolynomial (Fin 1) R) := Polynomial.C (X 0) ^ a + e L with hPEq9
  have hp : p.degree < b := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [← Polynomial.C_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hb)
    · refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      have : (e L).natDegree < b := by
        rw [natDegree_finSuccEquiv]
        exact (degreeOf_lt_iff hb).2 hLBound
      exact_mod_cast this
  have hF' : e (-F) = Polynomial.X ^ b - p := by
    have h1 : -F = X 0 ^ b - (X 1 ^ a + L) := by rw [hL]; ring
    have h2 : (X 1 : MvPolynomial (Fin 2) R) = X (Fin.succ (0 : Fin 1)) := rfl
    rw [h1, map_sub, map_pow, map_add, map_pow, finSuccEquiv_X_zero, h2, finSuccEquiv_X_succ]
  have hMon : (e (-F)).Monic := hF' ▸ Polynomial.monic_X_pow_sub hp
  have hdeg : (e (-F)).degree = b := by
    rw [hF', Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  refine ⟨-(e.symm (e G /ₘ e (-F))), e.symm (e G %ₘ e (-F)), ?_, ?_⟩
  · apply e.injective
    have h := Polynomial.modByMonic_add_div (e G) (e (-F))
    rw [map_add, map_mul, map_neg, e.apply_symm_apply, e.apply_symm_apply]
    rw [map_neg] at h ⊢
    linear_combination -h
  · intro m hm
    have h1 := monomial_le_degreeOf 0 hm
    rw [← natDegree_finSuccEquiv, e.apply_symm_apply] at h1
    have hNonzero : e G %ₘ e (-F) ≠ 0 := by
      rintro h
      rw [h, map_zero] at hm
      simp at hm
    have h2 := Polynomial.degree_modByMonic_lt (e G) hMon
    rw [hdeg] at h2
    exact lt_of_le_of_lt h1 ((Polynomial.natDegree_lt_iff_degree_lt hNonzero).2 h2)

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.WeightedBivariateDivision
