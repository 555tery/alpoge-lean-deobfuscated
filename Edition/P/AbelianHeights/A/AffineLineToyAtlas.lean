/- Reading edition
Builds an explicit one-variable example structure, model and atlas over MvPolynomial Unit,
with dual-number morphisms, homogeneous gradings and unit scalings, and verifies
regularity and padded refinement.
-/

module
public import P.AbelianHeights.A.AtlasModelsAndWittBoundStatements
public import P.AbelianHeights.D.DualNumberPolynomialDatum

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation.AffineLineExample

open MvPolynomial TrivSqZeroExt

variable (k : Type) [Field k] [CharP k 2]

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev affineLineSetup : ProductCompatibility k where
  Base := MvPolynomial Unit ℤ
  Red := MvPolynomial Unit k
  GaussianRayAgreement := Unit
  Func := Unit
  CoordDual := Bool
  Frame := Unit
  Coord := Unit
  dim := 1
  order := 0
  depth10 := 1
  rank := 1
  red := map (Int.castRingHom k)
  grade := homogeneousSubmodule Unit k
  frame _ := X
  jacobian _ := 1
  degree6 := 0
  jacobian_mem_grade _ := by rw [map_one]; exact isHomogeneous_one Unit k
  offset6 := 0
  orderBound4 := 0
  rank2 := 0

noncomputable def unitJacobianCoords : JacobianCoordinates ℤ (X : Unit → MvPolynomial Unit ℤ) 1 where
  part := pderiv
  formCompDer _ _ := by simp
  expand b := by
    induction b using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp_all [add_smul]
    | mul_X a i ha => simp_all [add_smul, smul_smul, mul_comm]

theorem dual_form_orthonormal {B R : Type} [CommRing B] [CommRing R] [CharP R 2] (π : B →+* R) :
    (dualFormData π).FormRankAtMost 1 := fun z γ => by
  have h : ∀ l j, (dualFormData π).form l ((dualNumberDatum π).derivVector (z j)) =
      cond l 1 0 * (z j : DualNumber R).snd := fun l j => by
    cases l
    exacts [(zero_mul _).symm, (one_mul _).symm]
  refine (Matrix.det_fin_two _).trans ?_
  simp only [Matrix.of_apply, h]
  ring

noncomputable abbrev affineLineModel : ImportedModel (affineLineSetup k) (MvPolynomial Unit k) where
  Red2 := MvPolynomial Unit ℤ
  Lift := Polynomial (MvPolynomial Unit ℤ)
  Total := DualNumber (MvPolynomial Unit k)
  dualNumberDatum := dualNumberDatum (map (Int.castRingHom k))
  coord := AlgHom.id _ _
  hBaseCoord _ := rfl
  smooth := by
    convert Algebra.instFormallySmoothMvPolynomial (R := ℤ) Unit
    exact Subsingleton.elim _ _
  smoothOverBase := inferInstance
  polynomialJacobianCoords _ := unitJacobianCoords
  dualFormData := dualFormData _
  dual_form_orthonormal := dual_form_orthonormal _

noncomputable def dualNumberMorphism {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (dualNumberDatum π).Morphism2 (dualNumberDatum π') where
  onBase2 := φ
  onFun := dualNumberMap φ
  matrix := 1
  mapAlgebraMap r := by ext <;> simp [algebraMap_eq_inl, dualNumberMap]
  mapMem2 _ _ _ := trivial
  mapInv _ := map_one _
  mapScalar b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [dualNumberDatum, dual_derivation_apply2, dualNumberMap]

theorem dual_morphism_compatible {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (dualFormData π).FormsCompatible (dualFormData π') (dualNumberMorphism π π' φ) 1 1 :=
  ⟨fun _ => by ext <;> simp [dualFormData, dualNumberMorphism, dualNumberMap], fun l ω => by
    cases l <;> simp [dualFormData, dualNumberMorphism, dualNumberMap, DifferentialReductionData.Morphism2.push]⟩

noncomputable def scaledEvalHom {A : Type} [CommRing A] (V : Type) [CommRing V] (ξ : A →+* V) (τ x : V) :
    MvPolynomial Unit A →+* V := eval₂Hom ξ fun _ => τ * x

theorem twist_eval_homogeneous {A V : Type} [CommRing A] [CommRing V] (ξ : MvPolynomial Unit A →+* V)
    (τ : V) {d : ℕ} {a : MvPolynomial Unit A} (ha : a.IsHomogeneous d) :
    scaledEvalHom V (ξ.comp C) τ (ξ (X ())) a = τ ^ d * ξ a := by
  induction ha using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, map_add, mul_add]
  | monomial e r he =>
    obtain rfl : e () = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using he
    simp [scaledEvalHom, monomial_eq, Finsupp.prod_fintype, mul_pow, mul_left_comm]

def homogeneousMonomialSet (d : ℤ) : Set (Polynomial (MvPolynomial Unit ℤ)) :=
  {w | ∃ (m j : ℕ) (b : MvPolynomial Unit ℤ),
    d = m ∧ b.IsHomogeneous m ∧ w = Polynomial.monomial j b}

theorem mem_closure_homogeneous_monomials (v : Polynomial (MvPolynomial Unit ℤ)) :
    v ∈ AddSubgroup.closure (⋃ d, homogeneousMonomialSet d) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial j b =>
    rw [← sum_homogeneousComponent b, map_sum]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, j, _, rfl, homogeneousComponent_isHomogeneous m b, rfl⟩)

noncomputable def polynomialGrading : (affineLineModel k).dualNumberDatum.Grading3 where
  baseDegree d := {b : MvPolynomial Unit ℤ | ∃ m : ℕ, d = m ∧ b.IsHomogeneous m}
  degree := homogeneousMonomialSet
  algebraMap_mem _ b := fun ⟨m, hm, hb⟩ => ⟨m, 0, b, hm, hb, rfl⟩
  closure_eq_top := top_unique fun (b : MvPolynomial Unit ℤ) _ => by
    rw [← sum_homogeneousComponent b]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, rfl, homogeneousComponent_isHomogeneous m b⟩)
  span_eq_top2 := top_unique fun v _ => mem_closure_homogeneous_monomials v
  chartGenerated _ v _ :=
    AddSubgroup.closure_mono (Set.subset_inter le_rfl fun _ _ => trivial) (mem_closure_homogeneous_monomials v)
  twist V _ ξ τ := by
    let pZero : Polynomial (MvPolynomial Unit ℤ) →+* V := ξ
    refine ⟨Polynomial.eval₂RingHom (scaledEvalHom V ((pZero.comp Polynomial.C).comp C) τ
      (pZero.comp Polynomial.C (X ()))) (pZero Polynomial.X), ?_⟩
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change Polynomial.eval₂ _ _ _ = _ * pZero _
    rw [Polynomial.eval₂_monomial, twist_eval_homogeneous _ _ hb, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mul_assoc]

noncomputable def unitScalingAlgHom (t : kˣ) : MvPolynomial Unit k →ₐ[k] MvPolynomial Unit k :=
  aeval fun _ => C (t : k) * X ()

omit [CharP k 2] in
theorem unit_scaling_homogeneous (t : kˣ) {d : ℕ} {a : MvPolynomial Unit k} (ha : a.IsHomogeneous d) :
    unitScalingAlgHom k t a = C ((t : k) ^ d) * a := by
  rw [map_pow]
  exact twist_eval_homogeneous (RingHom.id (MvPolynomial Unit k)) (C (t : k)) ha

noncomputable def unitScalingDatum (t : kˣ) : (affineLineModel k).GradedTorusAction (polynomialGrading k) t where
  toMorphism2 := dualNumberMorphism (map (Int.castRingHom k)) (map (Int.castRingHom k))
    (unitScalingAlgHom k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  act3 := unitScalingAlgHom k t
  act_grade _ _ ha := by rw [unit_scaling_homogeneous k t ha, smul_eq_C_mul]
  coord_act _ := rfl
  onFun_degree := by
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change dualNumberMap _ (Polynomial.eval₂ _ _ _) = C _ • Polynomial.eval₂ _ _ _
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    have h : dualNumberMap (unitScalingAlgHom k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
        DualNumber.eps = DualNumber.eps := by ext1 <;> simp [dualNumberMap]
    rw [h, ← smul_mul_assoc]
    congr 1
    ext1 <;> simp [dualNumberMap, algebraMap_eq_inl, unit_scaling_homogeneous k t (hb.map _)]
  compatible := by
    simpa only [zpow_zero, map_one] using dual_morphism_compatible (map (Int.castRingHom k))
      (map (Int.castRingHom k)) (unitScalingAlgHom k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  det_eq2 := by
    rw [zpow_zero, map_one]
    exact Matrix.det_one

noncomputable abbrev affineLineAtlas : LiftingAtlas (affineLineSetup k) where
  Gen := MvPolynomial Unit k
  Index := Unit
  Loc _ := MvPolynomial Unit k
  gen := affineLineModel k
  loc _ := affineLineModel k
  res _ :=
    { toMorphism2 := dualNumberMorphism (map (Int.castRingHom k)) (map (Int.castRingHom k)) (RingHom.id _)
      onBase := RingHom.id _
      onRing := RingHom.id _
      onRingAlgebraMap _ := rfl
      redOnRing _ := by ext1 <;> simp [dualNumberMorphism, dualNumberMap]
      onRingMem _ _ _ := trivial
      onBase_algebraMap _ := rfl
      coord_act _ := rfl
      injective4 := Function.injective_id
      compatible := dual_morphism_compatible _ _ _
      det_eq2 := Matrix.det_one }
  inj_map := Function.injective_id
  exists_lp_coordinate_of_cells z _ := ⟨z, rfl⟩
  hJacobianUnit _ := by rw [map_one, map_one]; exact isUnit_one
  split _ := dual_form_data_split _
  dualNumberGrading := polynomialGrading k
  grading _ i := ⟨1, rfl, isHomogeneous_X ℤ i⟩
  pick4 := unitScalingDatum k

theorem example_atlas_regular {A : Type} [Field A] (x : MvPolynomial Unit k →+* A) :
    (affineLineAtlas k).Regular2 x := by
  refine ⟨(), x, fun _ => rfl, ⟨x.comp ((fstHom k _ _).toRingHom.comp
    (Subalgebra.val ⊤).toRingHom), fun _ => rfl⟩, fun _ => (), ?_⟩
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h₁ : x 1 = 0 := congrFun h true
  simp at h₁

theorem example_atlas_padded_refines {A : Type} [CommRing A] (x : MvPolynomial Unit k →+* A) :
    (affineLineAtlas k).AdmissibleCondition x :=
  ⟨Set.univ, Ideal.span_univ, fun _ _ => ⟨(), (algebraMap A _).comp x, fun _ => rfl⟩⟩

end ArithmeticCore.AbelianHeights2.SlotRelation.AffineLineExample
