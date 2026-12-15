/- Reading edition
Combines compatibility of parameter substitution and Jacobians with coefficient maps,
Jacobian nonvanishing and prime quotient lifting to establish regular system lifting.
-/

module
public import P.Arithmetic.R.RegularSystemPrimeLiftingCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

namespace RegularSystemLiftReduction

theorem eval2_aeval_sumElim_C {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A) (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem map_aeval_sumElim_C {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem complementJacobianDet_map {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    complementJacobianDet T (fun i => map ψ (ρ i)) = map ψ (complementJacobianDet T ρ) := by
  unfold complementJacobianDet
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end RegularSystemLiftReduction

open RegularSystemLiftReduction in
theorem regular_system_lift_reduction : RegularSystemLiftReduction := by
  intro hAux hCompare hlift K F π ι _ _ _ _ _ z p T ρ x hp hRangeAux het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let quotientMap : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have hMapConstants : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, RationalPoint2.val, hp k]
  have hMapSubst : (fun i => map z.φ (quotientMap i)) = fun i => SubstMap.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [quotientMap, map_aeval_sumElim_C, hMapConstants, SubstMap.subst]
  have hAevalMap : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (quotientMap i) = aeval x (SubstMap.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun hMapSubst i, hAevalMap]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, quotientMap i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have hJacNotMem : complementJacobianDet T quotientMap ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← hAevalMap, ← complementJacobianDet_map, hMapSubst] at h
    exact hAux ι F F T _ x het h
  obtain ⟨q, hq, hqAux, hqRho, hqLeT⟩ := hCompare ι z.A T quotientMap P hPprime hmem hJacNotMem
  obtain ⟨K', _, _, x', z', hloc, hA, hx, hzLift, hind, hadj⟩ := hlift K F ι z T x q hq hRangeAux hqAux hqLeT
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := hzLift (quotientMap i) (hqRho i hi)
  rwa [eval2_aeval_sumElim_C] at h

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
