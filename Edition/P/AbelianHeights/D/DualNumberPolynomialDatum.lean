/- Reading edition
Defines the datum on B[X] reducing to dual numbers via X ↦ ε, with its derivation, lifted
morphisms, monomial grading, form data and Jacobian coordinates, and checks splitting.
-/

module
public import P.AbelianHeights.D.DifferentialDatumMorphismsAndMinors

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation.AffineLineExample

open Polynomial TrivSqZeroExt

variable {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B'] [CommRing R']
  [CharP R' 2]

noncomputable def dualNumberDerivation (R : Type) [CommRing R] [CharP R 2] :
    Derivation R (DualNumber R) (DualNumber R) :=
  Derivation.mk' ((Algebra.linearMap R (DualNumber R)).comp (sndHom R R)) fun a b => by
    ext
    · simp [algebraMap_eq_inl, add_comm, mul_comm]
    · have h : (2 : R) = 0 := CharTwo.two_eq_zero
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, sndHom_apply, algebraMap_eq_inl,
        snd_inl, smul_eq_mul, snd_add, DualNumber.snd_mul, fst_inl, mul_zero, zero_add]
      linear_combination (-(a.snd * b.snd)) * h

theorem dual_derivation_apply2 (z : DualNumber R) : dualNumberDerivation R z = inl z.snd := rfl

noncomputable def evalAtEps (π : B →+* R) : B[X] →+* DualNumber R :=
  eval₂RingHom ((algebraMap R (DualNumber R)).comp π) DualNumber.eps

theorem kaehler_D_polynomial_eq (v : B[X]) :
    KaehlerDifferential.D B B[X] v = derivative' v • KaehlerDifferential.D B B[X] X := by
  simpa using (KaehlerDifferential.D B B[X]).map_aeval v X

noncomputable def dualNumberDatum (π : B →+* R) : DifferentialReductionData 1 0 1 Unit B B[X] R (DualNumber R) where
  base := π
  red := evalAtEps π
  hCompat37 b := by simp [evalAtEps]
  injective := inl_injective
  adjoinEqTop := by
    refine top_unique fun z _ => ?_
    have hz : z = algebraMap R _ z.fst + z.snd • evalAtEps π X := by
      ext <;> simp [evalAtEps, algebraMap_eq_inl]
    rw [hz]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self X)) _)
  lt := one_pos
  baseAlg _ := ⊤
  chart2 _ := ⊤
  overlap _ _ := ⊤
  pole _ := 1
  origin := ()
  hPoleMem _ := trivial
  origin_eq := rfl
  good_of_mem _ _ _ := trivial
  chart_le_overlap_left _ _ := le_rfl
  chart_le_overlap_right _ _ := le_rfl
  exists_unit _ _ := ⟨1, trivial, isUnit_one, trivial⟩
  exists_overlap_multiplier _ _ _ _ := ⟨1, trivial, trivial, 1, trivial, by simp⟩
  smooth _ := .of_equiv Subalgebra.topEquiv.symm
  baseDeriv _ := derivative'
  field _ := dualNumberDerivation R
  field_red _ v := by
    induction v using Polynomial.induction_on with
    | C a => simp [evalAtEps, dual_derivation_apply2, algebraMap_eq_inl]
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial m a h =>
      have hX : dualNumberDerivation R (evalAtEps π X) = evalAtEps π (derivative' X) := by
        simp [evalAtEps, dual_derivation_apply2]
      rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, Derivation.leibniz, h, hX]
      simp
  field_mem_chart _ _ _ _ := trivial
  coframe _ := KaehlerDifferential.D B B[X] X
  expand v := by simpa using kaehler_D_polynomial_eq v
  dual _ a := ⟨1, fun _ => 1, fun _ => X, fun _ => ⟨trivial, trivial⟩, fun b => by
    simp [Subsingleton.elim a b]⟩
  cech h _ := ⟨0, fun _ => trivial⟩

def dualNumberMap {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') :
    DualNumber A →+* DualNumber A' where
  toFun z := inl (φ z.fst) + inr (φ z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

noncomputable def liftedDualMorphism (π : B →+* R) (π' : B' →+* R') (ψ : B →+* B') (φ : R →+* R')
    (h : ∀ b, π' (ψ b) = φ (π b)) : (dualNumberDatum π).LiftedMorphism (dualNumberDatum π') where
  onBase := ψ
  onRing := mapRingHom ψ
  onBase2 := φ
  onFun := dualNumberMap φ
  matrix := 1
  onRingAlgebraMap b := by simp
  mapAlgebraMap r := by ext <;> simp [algebraMap_eq_inl, dualNumberMap]
  redOnRing v := by
    have : (evalAtEps π').comp (mapRingHom ψ) = (dualNumberMap φ).comp (evalAtEps π) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;>
        ext <;> simp [evalAtEps, dualNumberMap, algebraMap_eq_inl, h]
    exact DFunLike.congr_fun this v
  onRingMem _ _ _ := trivial
  mapMem2 _ _ _ := trivial
  mapInv _ := map_one _
  mapScalar b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [dualNumberDatum, dual_derivation_apply2, dualNumberMap]

theorem polynomial_mem_monomial_closure (v : B[X]) :
    v ∈ AddSubgroup.closure
      (⋃ d : ℤ, {w : B[X] | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial m b => exact AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨m, m, b, rfl, rfl⟩)

noncomputable def dualNumberGrading (π : B →+* R) : (dualNumberDatum π).Grading3 where
  baseDegree d := {_b | d = 0}
  degree d := {w | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}
  algebraMap_mem _ b hb := ⟨0, b, hb, rfl⟩
  closure_eq_top := top_unique fun _ _ => AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨0, rfl⟩)
  span_eq_top2 := top_unique fun v _ => polynomial_mem_monomial_closure v
  chartGenerated _ v _ := by simpa [dualNumberDatum] using polynomial_mem_monomial_closure v
  twist V _ ξ τ := ⟨eval₂RingHom (ξ.comp C) (τ * ξ X), by
    rintro _ _ ⟨m, b, rfl, rfl⟩
    rw [coe_eval₂RingHom, eval₂_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [RingHom.comp_apply, map_mul, map_pow, zpow_natCast, Units.val_pow_eq_pow_val]
    ring⟩

noncomputable def dualFormData (π : B →+* R) : (dualNumberDatum π).FormData Unit Bool where
  func _ := ⟨DualNumber.eps, fun _ => trivial⟩
  form l := (cond l (fstHom R R R).toLinearMap (sndHom R R)) ∘ₗ
    (LinearMap.proj 0) ∘ₗ (dualNumberDatum π).forms2.subtype

theorem dual_form_data_split (π : B →+* R) : (dualFormData π).HasDualBasis := by
  refine ⟨fun l => ⟨fun _ => cond l 1 DualNumber.eps, fun _ _ _ => trivial⟩, fun η => ?_⟩
  ext a <;> simp [dualFormData, Subsingleton.elim a 0]

noncomputable def polynomialJacobianCoords (O : Type) [CommRing O] :
    JacobianCoordinates O (fun _ : Unit => (X : O[X])) 1 where
  part _ := derivative'
  formCompDer _ _ := by simp
  expand b := by simpa using kaehler_D_polynomial_eq b

end ArithmeticCore.AbelianHeights2.SlotRelation.AffineLineExample
