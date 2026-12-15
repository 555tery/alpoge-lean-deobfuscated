/- Reading edition
Characterizes vanishing at every specialized root of a monic polynomial by the vanishing
of a specialized remainder after raising the test polynomial to the defining degree.
-/

module
public import P.Vojta.P.PeriodRepresentationReductionChain
public import P.Arithmetic.M.MonicRootVanishingAndNilpotence

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniversalRootVanishing
open Polynomial ArithmeticCore.V

variable {π S : Type} [Field S] {s : ℕ}

def spec (p : π → S) : MvPolynomial (π ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) S :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => MvPolynomial.C (p k)) MvPolynomial.X)

theorem eval_coeff_poly_eq_eval_map_spec (p : π → S) {K : Type} [Field K] (ψ : MvPolynomial (Fin s) S →+* K) (θ : K)
    (a : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) :
    evalCoeffPoly (fun k => ψ (MvPolynomial.C (p k))) (fun i => ψ (MvPolynomial.X i)) θ a = (a.map (spec p)).eval₂ ψ θ := by
  rw [eval₂_map]
  unfold evalCoeffPoly
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [evaluationHom2]
  · cases i <;> simp [evaluationHom2, spec]

theorem vanishing_iff_spec_mod_by_monic_zero (p : π → S) {W f : (MvPolynomial (π ⊕ Fin s) ℤ)[X]} (hW : W.Monic) :
    (∀ (K : Type) [Field K] [Algebra S K] (t : Fin s → K) (θ : K),
      evalCoeffPoly (algebraMap S K ∘ p) t θ W = 0 → evalCoeffPoly (algebraMap S K ∘ p) t θ f = 0) ↔
    (f ^ W.natDegree %ₘ W).map (spec p) = 0 := by
  have hMapMonic : (W.map (spec p)).Monic := hW.map _
  have hMapNatDegree : (W.map (spec (s := s) p)).natDegree = W.natDegree := hW.natDegree_map _
  constructor
  · intro hf
    rw [map_modByMonic _ hW, Polynomial.map_pow, ← hMapNatDegree]
    refine MonicRootVanishing.pow_mod_monic_eq_zero_of_vanishing hMapMonic fun K _ _ θ hθ => ?_
    let _ : Algebra S K := ((algebraMap (MvPolynomial (Fin s) S) K).comp MvPolynomial.C).toAlgebra
    have h := hf K (fun i => algebraMap (MvPolynomial (Fin s) S) K (MvPolynomial.X i)) θ
    have e := eval_coeff_poly_eq_eval_map_spec p (algebraMap (MvPolynomial (Fin s) S) K) θ
    simp only [Function.comp_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply] at h
    rw [e, e] at h
    exact h hθ
  · intro hF K _ _ t θ hθ
    set ψ : MvPolynomial (Fin s) S →+* K := MvPolynomial.eval₂Hom (algebraMap S K) t
    have e := eval_coeff_poly_eq_eval_map_spec p ψ θ
    have hc : (fun k => ψ (MvPolynomial.C (p k))) = algebraMap S K ∘ p := by
      funext k; simp [ψ]
    have ht : (fun i => ψ (MvPolynomial.X i)) = t := by
      funext i; simp [ψ]
    rw [hc, ht] at e
    rw [e] at hθ ⊢
    have hsplit := modByMonic_add_div (f ^ W.natDegree) W
    have h2 := congrArg (fun q => (q.map (spec p)).eval₂ ψ θ) hsplit
    simp only [Polynomial.map_add, hF, Polynomial.map_mul, Polynomial.map_pow, eval₂_mul, eval₂_pow,
      hθ, zero_mul, zero_add] at h2
    exact pow_eq_zero_iff'.mp h2.symm |>.1

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniversalRootVanishing
