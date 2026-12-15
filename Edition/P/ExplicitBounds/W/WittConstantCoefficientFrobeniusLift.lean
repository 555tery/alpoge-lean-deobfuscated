/- Reading edition
Relates Frobenius lifts of renamed polynomials to powers of Witt constant coefficients and
computes the weight of a power of a zeroth coordinate.
-/

import P.ExplicitBounds.W.WittRelationCertificateFramework
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem witt_constant_coeff_map {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f
    : S →+* S')
    (w : WittVector p S) : WittVector.constantCoeff (WittVector.map f
        w) = f (WittVector.constantCoeff w) :=
  WittVector.map_coeff f w 0

def zerothWittCoord {κ : Type} (m : ℕ) (l : κ) : CoordIndex fun _ : κ => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem index_weight_zeroth_coord_pow (p : ℕ) [Fact p.Prime] {κ : Type} (m : ℕ) (l : κ) :
    indexWeight p (1 : κ → ℝ) (Finsupp.single (zerothWittCoord m l) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [coordWeight, zerothWittCoord, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem frobenius_lift_eq_constant_coeff_pow (p : ℕ) [Fact p.Prime] (m : ℕ) (R : Type) [CommRing R]
    (σ : R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)) {ι κ : Type} (i : κ) (f : MvPolynomial ι R) :
    wittFrobeniusSubstitution p (fun _ : ι × κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (map ((iterateFrobenius (PrimeCoordinates.PrimeFieldClosure p) p m).comp ((WittVector.constantCoeff).comp σ))
              (rename (fun l => (l, i)) f)) =
      (WittVector.constantCoeff (eval₂ ((WittVector.map C).comp σ)
        (fun l => wittVariables p (fun _ : ι × κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (l, i)) f)) ^ p ^ m := by
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  haveI : CharP (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι × κ => m + 1) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι × κ => m + 1) p := ExpChar.prime (Fact.out :
      p.Prime)
  have h : (wittFrobeniusSubstitution p (fun _ : ι × κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p)).toRingHom.comp
      ((map ((iterateFrobenius (PrimeCoordinates.PrimeFieldClosure p) p m).comp ((WittVector.constantCoeff).comp σ))).comp
        (rename (fun l => (l, i))).toRingHom) =
      (iterateFrobenius (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι × κ => m + 1) p m).comp
        ((WittVector.constantCoeff).comp (eval₂Hom ((WittVector.map C).comp σ)
          (fun l => wittVariables p (fun _ : ι × κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (l, i)))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom,
        rename_C, map_C, eval₂Hom_C, witt_constant_coeff_map, iterateFrobenius_def, wittFrobeniusSubstitution, aeval_C,
        MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom,
        rename_X, map_X, eval₂Hom_X', iterateFrobenius_def, wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def, coe_eval₂Hom] using this

theorem frobenius_lift_substitution_property : LiftedRelationsMembership := by
  intro N q d t u p _ R _ σ B rho M M₀ hModuleData j₁ j₂ x i hk
  let v := zerothWittCoord (importedKappa10 N q t) (x, i)
  have hsupp : (X v ^ p ^ importedKappa10 N q t :
      CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexRelationIndex N q d
          (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1).support =
      {Finsupp.single v (p ^ importedKappa10 N q t)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hVariablePow := index_weight_zeroth_coord_pow p (importedKappa10 N q t) (x, i)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ importedKappa10 N q t, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightedDegGeOne (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hVariablePow.ge
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hVariablePow]
    exact_mod_cast hk
  · rw [frobenius_lift_eq_constant_coeff_pow]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

end ArithBounds.SubspaceTheorem2
