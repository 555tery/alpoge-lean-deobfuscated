/- Reading edition
Decomposes a finite family of complex polynomials over a common linearly independent
family of scalars while preserving vanishing of each outer coefficient.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2.WeightedBoundDescent

variable {k : Type} [Field k] [Algebra k ℂ] {n : ℕ}

open Classical in
def coord2 {W : Submodule k ℂ} {m : ℕ} (b : Module.Basis (Fin m) k W) (a : Fin m) (z : ℂ) : k :=
  if h : z ∈ W then b.repr ⟨z, h⟩ a else 0

theorem coord_zero {W : Submodule k ℂ} {m : ℕ} (b : Module.Basis (Fin m) k W) (a : Fin m) :
    coord2 b a 0 = 0 := by
  simp only [coord2, W.zero_mem, dite_true]
  rw [show (⟨0, W.zero_mem⟩ : W) = 0 from rfl, map_zero, Finsupp.zero_apply]

theorem sum_basis_mul_coord_eq {W : Submodule k ℂ} {m : ℕ} (b : Module.Basis (Fin m) k W) {z : ℂ} (hz : z ∈ W) :
    ∑ a, (b a : ℂ) * algebraMap k ℂ (coord2 b a z) = z := by
  have h := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
  simp only [coord2, hz, dite_true]
  rw [Submodule.coe_sum] at h
  simpa [Algebra.smul_def, mul_comm] using h

section LocalPairing

omit [Algebra k ℂ]

def mapMvCoeffs (f : ℂ → k) (q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) k :=
  ∑ α ∈ q.support, monomial α (f (q.coeff α))

theorem coeff_mapMvCoeffs (f : ℂ → k) (hf : f 0 = 0) (q : MvPolynomial (Fin n) ℂ) (α : Fin n →₀ ℕ) :
    (mapMvCoeffs f q).coeff α = f (q.coeff α) := by
  rw [mapMvCoeffs, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, hf]

def mapNestedCoeffs (f : ℂ → k) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial (MvPolynomial (Fin n) k) :=
  ∑ i ∈ Q.support, Polynomial.monomial i (mapMvCoeffs f (Q.coeff i))

theorem coeff_mapNestedCoeffs (f : ℂ → k) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) (i : ℕ) :
    (mapNestedCoeffs f Q).coeff i = mapMvCoeffs f (Q.coeff i) := by
  rw [mapNestedCoeffs, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h]
    simp [mapMvCoeffs]

end LocalPairing

variable (k) in
theorem exists_indep_scalar_decomposition {r : ℕ} (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (F : Fin r → Fin m → Polynomial (MvPolynomial (Fin n) k)),
      LinearIndependent k c ∧
        (∀ i, S i = ∑ a, Polynomial.C (MvPolynomial.C (c a)) * complexifyPolynomial (F i a)) ∧
          ∀ i a q, (S i).coeff q = 0 → (F i a).coeff q = 0 := by
  classical
  let T : Finset ℂ :=
    Finset.univ.biUnion fun i => (S i).support.biUnion fun q => ((S i).coeff q).coeffs
  let W : Submodule k ℂ := Submodule.span k (T : Set ℂ)
  have hW : ∀ i q α, ((S i).coeff q).coeff α ∈ W := by
    intro i q α
    by_cases h : ((S i).coeff q).coeff α = 0
    · rw [h]; exact W.zero_mem
    refine Submodule.subset_span ?_
    have hq : q ∈ (S i).support := by
      rw [Polynomial.mem_support_iff]
      intro h0
      rw [h0] at h
      exact h (by simp)
    simp only [T, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe]
    exact ⟨i, q, hq, coeff_mem_coeffs α h⟩
  let b := Module.finBasis k W
  refine ⟨Module.finrank k W, fun a => (b a : ℂ), fun i a => mapNestedCoeffs (coord2 b a) (S i), ?_, ?_,
    ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · intro i
    ext q α
    rw [Polynomial.finsetSum_coeff, coeff_sum]
    simp only [Polynomial.coeff_C_mul, complexifyPolynomial, Polynomial.coeff_map, coeff_C_mul, coeff_map,
      coeff_mapNestedCoeffs, coeff_mapMvCoeffs _ (coord_zero b _)]
    exact (sum_basis_mul_coord_eq b (hW i q α)).symm
  · intro i a q h
    rw [coeff_mapNestedCoeffs, h]
    simp [mapMvCoeffs]

end ArithmeticCore.Hyperbolic2.WeightedBoundDescent
