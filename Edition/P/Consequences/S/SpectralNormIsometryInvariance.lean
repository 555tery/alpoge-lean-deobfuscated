/- Reading edition
For a complete ultrametric field, any ring automorphism of the algebraic closure lifting a
norm-preserving automorphism of the base field preserves the spectral norm.
-/

module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace ArithmeticResults


theorem spectralNorm_map_of_isometric_lift {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {restrictHom2 : K ≃+* K} (hiso : ∀ x, ‖restrictHom2 x‖ = ‖x‖)
    (σ' : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hσ' : ∀ x, σ' (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (restrictHom2 x))
    (z : AlgebraicClosure K) :
    spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z := by
  have hcomp : (algebraMap K (AlgebraicClosure K)).comp (restrictHom2 : K →+* K) =
      (σ' : AlgebraicClosure K →+* AlgebraicClosure K).comp (algebraMap K (AlgebraicClosure K)) := by
    ext x
    exact (hσ' x).symm
  have hMin2 := minpoly.map_eq_of_equiv_equiv hcomp z
  unfold spectralNorm
  rw [← hMin2]
  unfold spectralValue
  congr 1
  funext n
  have hdeg : (Polynomial.map (restrictHom2 : K →+* K) (minpoly K z)).natDegree = (minpoly K z).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := (restrictHom2 : K →+* K)) restrictHom2.injective _
  simp only [spectralValueTerms, hdeg, Polynomial.coeff_map, RingEquiv.coe_toRingHom, hiso]

end ArithmeticResults
