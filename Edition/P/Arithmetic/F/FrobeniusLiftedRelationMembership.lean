/- Reading edition
Identifies each lifted relation with a power of the zeroth Witt evaluation coefficient and
uses its unit index weight to establish relation space membership.
-/

module
public import P.Arithmetic.A.AuxiliaryIdealAndEmbeddingStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

namespace frobeniusRelationsMembership

theorem frobenius_lift_map_eq_coeff_zero_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (Constraint r) (WittVector p K)) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (map (frobeniusRootMatrix p K m) f) =
      (eval₂ (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (wittVariables p (auxVarDepth r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (CoordPolynomial K (auxVarDepth r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (CoordPolynomial K (auxVarDepth r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (wittFrobeniusSubstitution p (auxVarDepth r m) K).toRingHom.comp (map (frobeniusRootMatrix p K m)) =
      (iterateFrobenius (CoordPolynomial K (auxVarDepth r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (wittVariables p (auxVarDepth r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [frobeniusRootMatrix, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [wittFrobeniusSubstitution, iterateFrobenius_def, WittVector.constantCoeff_apply, auxVarDepth]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem index_weight_single_pow_eq_one3 (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : CoordIndex (fun _ : ι => m + 1))
    (hWitness : v.1.2 = 0) : indexWeight p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [coordWeight, nsmul_eq_mul, Nat.cast_pow, hWitness, zero_add]
  field_simp
  ring

end frobeniusRelationsMembership

open frobeniusRelationsMembership in
theorem frobenius_relations_mem_relation_space : frobeniusRelationsMembership := by
  intro p _ K _ _ r m k ρ j hk
  let v : CoordIndex (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoordPolynomial K (fun _ : Fin 5 => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hFrobeniusPow := index_weight_single_pow_eq_one3 p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightedDegGeOne (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hFrobeniusPow.ge
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hFrobeniusPow]
    exact_mod_cast hk
  · rw [frobenius_lift_map_eq_coeff_zero_pow]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

end ArithmeticCore.Gadget.MonicPolynomialData
