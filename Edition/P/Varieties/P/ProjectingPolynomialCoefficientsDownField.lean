/- Reading edition
Uses a K-linear map L → K on coefficients to push polynomials over L down to K, and shows
an extended ideal meets the K-polynomials exactly in the original ideal.
-/

import Mathlib
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties2.Ideals3
open MvPolynomial
variable {σ K L : Type} [Field K] [Field L] [Algebra K L] (p : L →ₗ[K] K)
def coeffProj (g : MvPolynomial σ L) : MvPolynomial σ K := ∑ α ∈ g.support, monomial α (p (g.coeff α))
theorem co (g : MvPolynomial σ L) (α : σ →₀ ℕ) : (coeffProj p g).coeff α = p (g.coeff α) := by
  classical
  simp only [coeffProj, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
theorem coeffProj_map_mul (M : MvPolynomial σ K) (g : MvPolynomial σ L) : coeffProj p (map (algebraMap K L) M * g) = M * coeffProj p g := by
  classical
  ext α
  simp only [co, coeff_mul, map_sum, coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem coeffProj_sum {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ L) : coeffProj p (∑ i ∈ s, g i) = ∑ i ∈ s, coeffProj p (g i) := by
  ext α
  simp only [co, coeff_sum, map_sum]
variable {I : Ideal (MvPolynomial σ K)} {g : MvPolynomial σ L}
theorem coeffProj_mem_of_mem_map (h : g ∈ I.map (map (algebraMap K L))) : coeffProj p g ∈ I := by
  obtain ⟨n, c, x, rfl⟩ := Submodule.mem_span_set'.1 h
  rw [coeffProj_sum]
  refine I.sum_mem fun i _ => ?_
  obtain ⟨f, m, e⟩ := (x i).2
  rw [smul_eq_mul, mul_comm, ← e, coeffProj_map_mul]
  exact I.mul_mem_right _ m
theorem mem_map_algebraMap_of_coeffProj_mem (h : ∀ p : L →ₗ[K] K, coeffProj p g ∈ I) : g ∈ I.map (map (algebraMap K L)) := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  have e : g = ∑ i ∈ g.support.biUnion fun α => (b.repr (g.coeff α)).support, C (b i) * map (algebraMap K L) (coeffProj (b.coord i) g) := by
    ext α
    simp only [coeff_sum, coeff_C_mul, coeff_map, co, mul_comm (b _), ← Algebra.smul_def, Module.Basis.coord_apply]
    refine (b.linearCombination_repr _).symm.trans ((Finsupp.linearCombination_apply K _).trans
      (Finsupp.sum_of_support_subset (b.repr (g.coeff α)) ?_ (fun i a => a • b i) fun _ _ => zero_smul _ _))
    refine fun i m => Finset.mem_biUnion.2 ⟨α, mem_support_iff.2 fun z => ?_, m⟩
    simp [z] at m
  rw [e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h _))
theorem mem_of_map_algebraMap_mem_map {f : MvPolynomial σ K} (h : map (algebraMap K L) f ∈ I.map (map (algebraMap K L))) : f ∈ I := by
  obtain ⟨p, e⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero' L)
  refine Set.mem_of_eq_of_mem (MvPolynomial.ext _ _ fun α => ?_) (coeffProj_mem_of_mem_map p h)
  rw [co, coeff_map, Algebra.algebraMap_eq_smul_one, map_smul, e, smul_eq_mul, mul_one]
theorem scale2 (l : σ) (e : ℕ) : map (algebraMap K L) (X l ^ e) = X l ^ e := by rw [map_pow, map_X]
end ProjectiveVarieties2.Ideals3
