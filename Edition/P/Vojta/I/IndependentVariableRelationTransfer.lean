/- Reading edition
Rewrites polynomials in parameters and variables as polynomials with parameter
coefficients to transfer vanishing relations when the original variables are algebraically
independent.
-/

module
public import P.Vojta.D.DifferentialModelAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Derivations2
open MvPolynomial

theorem int_mv_polynomial_ring_hom_ext3 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def splitVariables3 (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem eval_pair_eq_eval_two_split_variables {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 c x f = (splitVariables3 γ ι f).eval₂ (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : evaluationHom2 c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (splitVariables3 γ ι).toRingHom := by
    apply int_mv_polynomial_ring_hom_ext3
    intro i
    cases i <;> simp [evaluationHom2, splitVariables3]
  exact RingHom.congr_fun h f

theorem independent_relations_specialize : IndependentRelationsSpecialize := by
  unfold IndependentRelationsSpecialize
  intro K _ _ κ γ ι c x hc hx S _ c' x' hSpecialization f hf
  set F := splitVariables3 γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply int_mv_polynomial_ring_hom_ext3
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← eval_pair_eq_eval_two_split_variables]
    exact hf
  have hMapZero : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) hMapZero
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [eval_pair_eq_eval_two_split_variables, eval₂_eq_eval_map, ← hF]
  have hMapAevalZero : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using hSpecialization _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [hMapAevalZero, map_zero]

end ArithmeticCore.V.Derivations2
