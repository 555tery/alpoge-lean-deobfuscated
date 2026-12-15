/- Reading edition
Establishes a nonzero polynomial relation over ℚ(f) between the reciprocal first
coordinate and a polynomial divided by that coordinate when f is monic of positive degree.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.RationalValues2

open Polynomial IntermediateField

namespace AlgebraicResidueAtInfinity

namespace MinimalVectorConjugates

theorem aevalAeval_eq_eval2 {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (t w : A)
    (R : K[X][X]) : aevalAeval t w R = R.eval₂ (aeval t).toRingHom w := by
  change (aevalAeval t w).toRingHom R = eval₂RingHom (aeval t).toRingHom w R
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

end MinimalVectorConjugates

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_relation_inv_x_phi_div_x (f φ : BivariateRatPolynomial) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    ∃ R : (ℚ⟮ι f⟯)[X][X], R ≠ 0 ∧ aevalAeval (ι (C X))⁻¹ (ι φ / ι (C X)) R = 0 := by
  classical
  set L : IntermediateField ℚ E := ℚ⟮ι f⟯
  set t : E := (ι (C X))⁻¹ with ht
  set w : E := ι φ / ι (C X) with hw
  set K1 : IntermediateField L E := IntermediateField.adjoin L {t}
  have weightedDegreeBudget : t ∈ K1 := IntermediateField.mem_adjoin_simple_self L t
  have hxK : ι (C X) ∈ K1 := by
    have := K1.inv_mem weightedDegreeBudget
    rwa [ht, inv_inv] at this
  have hfK : ι f ∈ K1 :=
    K1.algebraMap_mem ⟨ι f, IntermediateField.mem_adjoin_simple_self ℚ (ι f)⟩
  let ψ : ℚ[X] →+* K1 := Polynomial.eval₂RingHom (algebraMap ℚ K1) ⟨ι (C X), hxK⟩
  have hψ : (algebraMap K1 E).comp ψ = (algebraMap BivariateRatPolynomial E).comp C := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · have h := RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* E)
        (((algebraMap K1 E).comp ψ).comp C) (((algebraMap BivariateRatPolynomial E).comp C).comp C)) a
      exact h
    · simp [ψ, ι]
  have heval : ∀ g : BivariateRatPolynomial, aeval (ι (X : BivariateRatPolynomial)) (g.map ψ) = ι g := by
    intro g
    rw [aeval_def, eval₂_map, hψ, ι, ι, ← Polynomial.hom_eval₂, eval₂_C_X]
  have hY : IsIntegral K1 (ι (X : BivariateRatPolynomial)) := by
    refine IsIntegral.of_aeval_monic (p := f.map ψ) (hm.map ψ) ?_ ?_
    · rw [hm.natDegree_map]
      omega
    · rw [heval]
      exact isIntegral_algebraMap (x := (⟨ι f, hfK⟩ : K1))
  have hφ : IsIntegral K1 (ι φ) := by
    rw [← heval]
    exact adjoin_le_integralClosure hY (Polynomial.aeval_mem_adjoin_singleton K1 (ι (X : BivariateRatPolynomial)))
  have hwIntegral : IsIntegral K1 w := by
    rw [hw, div_eq_mul_inv]
    exact hφ.mul (isIntegral_algebraMap (x := (⟨t, weightedDegreeBudget⟩ : K1)))
  set A : Subalgebra L E := Algebra.adjoin L {t} with hA
  have hwAux5 : IsAlgebraic A w := hwIntegral.isAlgebraic.restrictScalars A
  obtain ⟨p, hp0, hp⟩ := hwAux5
  let ev : L[X] →ₐ[L] A := (aeval t).codRestrict A fun q => by
    rw [hA, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  have hRealization : Function.Surjective ev := by
    rintro ⟨a, ha⟩
    rw [hA, Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, rfl⟩ := ha
    exact ⟨q, rfl⟩
  obtain ⟨R, rfl⟩ := Polynomial.map_surjective (ev : L[X] →+* A) hRealization p
  refine ⟨R, fun h => hp0 (by simp [h]), ?_⟩
  rw [MinimalVectorConjugates.aevalAeval_eq_eval2]
  rw [aeval_def, eval₂_map] at hp
  exact hp

end AlgebraicResidueAtInfinity

end ArithmeticCore.Deduction2.RationalValues2
