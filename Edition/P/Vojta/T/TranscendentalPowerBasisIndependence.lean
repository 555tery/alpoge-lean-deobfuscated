/- Reading edition
Proves powers of a transcendental element are linearly independent and that monomials xⁱyʲ
with j below the field degree over k(x) form a linearly independent family.
-/

import P.Vojta.C.CurveFunctionFieldDefinabilityInterface

noncomputable section
namespace ArithmeticCore.Vojta.DivisorWeightGenus
open ValuedFunctionFields IntermediateField
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : FunctionFieldInputs)

omit [IsCurveFunctionField k K] in
theorem linearIndependent_pow_of_transcendental2 {x : K} (hx : Transcendental k x) : LinearIndependent k (fun i : ℕ => x ^ i) := by
  have hinj : Function.Injective (Polynomial.aeval x : Polynomial k →ₐ[k] K) :=
    (transcendental_iff_injective).mp hx
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x : Polynomial k →ₐ[k] K).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  convert h using 1
  funext i
  simp [Polynomial.coe_basisMonomials]

theorem transcendental_of_nonconstant {x : K} (hx : ∀ c : k, x ≠ algebraMap k K c) : Transcendental k x := by
  intro halg
  haveI : IsAlgClosed k := (inferInstance : IsCurveFunctionField k K).isAlgClosed2
  have hi : IsIntegral k x := halg.isIntegral
  have h1 : (minpoly k x).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi))
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact hx c hc.symm

include L in
theorem linearIndependent_monomial_basis {x y : K} (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) :
    LinearIndependent k
      (fun p : ℕ × Fin (Module.finrank k⟮x⟯ K) => x ^ p.1 * y ^ (p.2 : ℕ)) := by
  haveI hfin : FiniteDimensional k⟮x⟯ K := (L.poleDegree k K x hxc).1
  have hy : IsIntegral k⟮x⟯ y := IsIntegral.of_finite k⟮x⟯ y
  have hWeightSpan : (k⟮x⟯)⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact htop
  have hN : Module.finrank k⟮x⟯ K = (minpoly k⟮x⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hy, hWeightSpan, IntermediateField.finrank_top']
  have hc : LinearIndependent k⟮x⟯
      (fun b : Fin (Module.finrank k⟮x⟯ K) => y ^ (b : ℕ)) := by
    have := linearIndependent_pow (K := k⟮x⟯) y
    rw [← hN] at this
    exact this
  have hb : LinearIndependent k (fun i : ℕ => (AdjoinSimple.gen k x) ^ i) := by
    apply LinearIndependent.of_comp (IntermediateField.val k⟮x⟯).toLinearMap
    convert linearIndependent_pow_of_transcendental2 (transcendental_of_nonconstant hxc) using 1
    funext i; simp
  have := linearIndependent_smul hb hc
  convert this using 1
  funext p
  simp [Algebra.smul_def]

end ArithmeticCore.Vojta.DivisorWeightGenus
