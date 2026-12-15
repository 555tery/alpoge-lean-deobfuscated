/- Reading edition
Defines product compatibility data, imported models with restriction and torus scaling
maps, atlases, and the regularity notions used to state Witt norm bounds and finite-family
nonvanishing.
-/

module
public import P.AbelianHeights.D.DeterminantMinorAndFrameStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

structure ProductCompatibility (k : Type) [Field k] where
  Base : Type
  Red : Type
  GaussianRayAgreement : Type
  Func : Type
  CoordDual : Type
  Frame : Type
  Coord : Type
  [instBaseCommRing : CommRing Base]
  [instSourceRing : CommRing Red]
  [instTargetRing : Algebra k Red]
  [instAlgebra5 : Fintype CoordDual]
  [instFintypeFunc : Fintype Func]
  [instFintypeCoord : Fintype Coord]
  [instDecEqCoord : DecidableEq Coord]
  dim : ℕ
  order : ℕ
  depth10 : ℕ
  rank : ℕ
  red : Base →+* Red
  grade : ℕ → Submodule k Red
  [blockOfSubmodules : GradedAlgebra grade]
  frame : Frame → Coord → Base
  jacobian : Frame → Base
  degree6 : ℕ
  jacobian_mem_grade : ∀ f, red (jacobian f) ∈ grade degree6
  offset6 : ℤ
  orderBound4 : ℤ
  rank2 : ℤ

attribute [instance] ProductCompatibility.instBaseCommRing ProductCompatibility.instSourceRing ProductCompatibility.instTargetRing ProductCompatibility.instAlgebra5
  ProductCompatibility.instFintypeFunc ProductCompatibility.instFintypeCoord ProductCompatibility.instDecEqCoord ProductCompatibility.blockOfSubmodules

variable {k : Type} [Field k]

abbrev ProductCompatibility.FunctionDualIndex (𝒮 : ProductCompatibility k) : Type :=
  (Fin 𝒮.rank → 𝒮.Func) × (Fin 𝒮.dim ⊕ Fin 𝒮.rank → 𝒮.CoordDual)

def ProductCompatibility.lossWeight (𝒮 : ProductCompatibility k) (p : ℕ) : ℤ :=
  𝒮.rank * 𝒮.offset6 + (𝒮.dim + 𝒮.rank) * 𝒮.orderBound4 +
    p * (𝒮.rank2 + 𝒮.dim * 𝒮.degree6)

structure ImportedModel (𝒮 : ProductCompatibility k) (R : Type) [CommRing R] [Algebra k R] where
  Red2 : Type
  Lift : Type
  Total : Type
  [instField4 : CommRing Red2]
  [instAlgebraBase : CommRing Lift]
  [instScalarTower : CommRing Total]
  [integersAlgebraOnCompositum : Algebra 𝒮.Base Red2]
  [liftAlgebra : Algebra Red2 Lift]
  [liftScalarTower : Algebra R Total]
  dualNumberDatum : DifferentialReductionData 𝒮.dim 𝒮.order 𝒮.depth10 𝒮.GaussianRayAgreement Red2 Lift R Total
  coord : 𝒮.Red →ₐ[k] R
  hBaseCoord : ∀ t, dualNumberDatum.base (algebraMap 𝒮.Base Red2 t) = coord (𝒮.red t)
  smooth : Algebra.FormallySmooth ℤ Red2
  smoothOverBase : Algebra.FormallySmooth 𝒮.Base Red2
  polynomialJacobianCoords : ∀ f, JacobianCoordinates ℤ (fun i => algebraMap 𝒮.Base Red2 (𝒮.frame f i))
    (algebraMap 𝒮.Base Red2 (𝒮.jacobian f))
  dualFormData : dualNumberDatum.FormData 𝒮.Func 𝒮.CoordDual
  dual_form_orthonormal : dualFormData.FormRankAtMost 𝒮.rank

attribute [instance] ImportedModel.instField4 ImportedModel.instAlgebraBase ImportedModel.instScalarTower ImportedModel.integersAlgebraOnCompositum
  ImportedModel.liftAlgebra ImportedModel.liftScalarTower

structure ImportedModel.Restriction2 {𝒮 : ProductCompatibility k} {R R' : Type} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (M : ImportedModel 𝒮 R) (M' : ImportedModel 𝒮 R')
    extends M.dualNumberDatum.LiftedMorphism M'.dualNumberDatum where
  onBase_algebraMap : ∀ t, onBase (algebraMap _ _ t) = algebraMap 𝒮.Base M'.Red2 t
  coord_act : ∀ a, onBase2 (M.coord a) = M'.coord a
  injective4 : Function.Injective onBase2
  compatible : M.dualFormData.FormsCompatible M'.dualFormData toMorphism2 1 1
  det_eq2 : matrix.det = 1

structure ImportedModel.GradedTorusAction {𝒮 : ProductCompatibility k} {R : Type} [CommRing R] [Algebra k R] (M : ImportedModel 𝒮 R)
    (Γ : M.dualNumberDatum.Grading3) (t : kˣ) extends M.dualNumberDatum.Morphism2 M.dualNumberDatum where
  act3 : 𝒮.Red →ₐ[k] 𝒮.Red
  act_grade : ∀ d, ∀ a ∈ 𝒮.grade d, act3 a = (t : k) ^ d • a
  coord_act : ∀ a, onBase2 (M.coord a) = M.coord (act3 a)
  onFun_degree : ∀ d, ∀ v ∈ Γ.degree d,
    onFun (M.dualNumberDatum.red v) = algebraMap k R ((t : k) ^ d) • M.dualNumberDatum.red v
  compatible : M.dualFormData.FormsCompatible M.dualFormData toMorphism2 (algebraMap k R (t ^ 𝒮.offset6))
    (algebraMap k R (t ^ 𝒮.orderBound4))
  det_eq2 : matrix.det = algebraMap k R (t ^ 𝒮.rank2)

structure LiftingAtlas (𝒮 : ProductCompatibility k) where
  Gen : Type
  Index : Type
  Loc : Index → Type
  [instChartRing : CommRing Gen]
  [instChartField : Nontrivial Gen]
  [instChartAlgebra : Algebra k Gen]
  [instCommRing : ∀ a, CommRing (Loc a)]
  [chartTower : ∀ a, Algebra k (Loc a)]
  gen : ImportedModel 𝒮 Gen
  loc : ∀ a, ImportedModel 𝒮 (Loc a)
  res : ∀ a, (loc a).Restriction2 gen
  inj_map : Function.Injective gen.coord
  exists_lp_coordinate_of_cells : ∀ z : Gen, (∀ a, ∃ w, (res a).onBase2 w = z) → ∃ w, gen.coord w = z
  hJacobianUnit : ∀ f, IsUnit (gen.coord (𝒮.red (𝒮.jacobian f)))
  split : ∀ a, (loc a).dualFormData.HasDualBasis
  dualNumberGrading : gen.dualNumberDatum.Grading3
  grading : ∀ f i, algebraMap _ gen.Red2 (𝒮.frame f i) ∈ dualNumberGrading.baseDegree 1
  pick4 : ∀ t, gen.GradedTorusAction dualNumberGrading t

attribute [instance] LiftingAtlas.instChartRing LiftingAtlas.instChartField LiftingAtlas.instChartAlgebra LiftingAtlas.instCommRing
  LiftingAtlas.chartTower

namespace LiftingAtlas

variable {𝒮 : ProductCompatibility k} (𝒜 : LiftingAtlas 𝒮) {A : Type} [CommRing A]

def AdmissibleCondition (x : 𝒮.Red →+* A) : Prop :=
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ c ∈ s, ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* Localization.Away c),
    ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)

def Regular2 (x : 𝒮.Red →+* A) : Prop :=
  ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* A), (∀ w, y ((𝒜.loc a).coord w) = x w) ∧
    (∃ e : (𝒜.loc a).dualNumberDatum.chart2 (𝒜.loc a).dualNumberDatum.origin →+* A,
      ∀ w, e (algebraMap _ _ w) = y w) ∧
    ∃ β : Fin 𝒮.rank → 𝒮.Func, LinearIndependent A fun b => (𝒜.loc a).dualFormData.evalForm2 y
      ((𝒜.loc a).dualNumberDatum.derivVector ((𝒜.loc a).dualFormData.func (β b)))

end LiftingAtlas

noncomputable def ProductCompatibility.value2 (𝒮 : ProductCompatibility k) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (f : 𝒮.Frame) (P : MvPolynomial 𝒮.Coord 𝒮.Red) : A :=
  eval₂ x (fun i => δ (𝒮.frame f i)) P

structure LiftingAtlas.IsWeightedAutomorphic {𝒮 : ProductCompatibility k} (𝒜 : LiftingAtlas 𝒮) (p : ℕ)
    (P : 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop where
  totalDegree_le : ∀ f, (P f).totalDegree ≤ 𝒮.dim
  coeff_mem : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
    ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.lossWeight p ∧ (P f).coeff I ∈ 𝒮.grade d
  translate : ∀ f (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
    eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P f) = eval₂ x t (P f)
  cross : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.AdmissibleCondition x →
    IsPDerivation p (x.comp 𝒮.red) 1 δ → ∀ f f',
      x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.value2 x δ f (P f) =
        x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.value2 x δ f' (P f')

def NonvanishingSectionsExist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : ProductCompatibility k)
    (𝒜 : LiftingAtlas 𝒮), ∃ P : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red,
      (∀ l, 𝒜.IsWeightedAutomorphic p (P l)) ∧
      ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.Regular2 x →
        x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def FiniteFamilyNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : ProductCompatibility k)
    (𝒜 : LiftingAtlas 𝒮) (D : Type) [Finite D] (A : D → Type) [∀ j, Field (A j)]
    [∀ j, Algebra k (A j)] (x : ∀ j, 𝒮.Red →ₐ[k] A j) (t : ∀ j, 𝒮.Coord → A j)
    (f : D → 𝒮.Frame), (∀ j, 𝒜.Regular2 (x j : 𝒮.Red →+* A j)) →
    (∀ j, x j (𝒮.red (𝒮.jacobian (f j))) ≠ 0) →
      ∃ P, 𝒜.IsWeightedAutomorphic p P ∧ ∀ j, eval₂ (x j : 𝒮.Red →+* A j) (t j) (P (f j)) ≠ 0

end ArithmeticCore.AbelianHeights2.SlotRelation
