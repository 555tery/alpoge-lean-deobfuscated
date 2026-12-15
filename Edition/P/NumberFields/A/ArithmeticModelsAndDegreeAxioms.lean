/- Reading edition
Defines arithmetic extensions of equivariant models with local lattices, Witt vector
reductions, weighted defects, filtration maps, and compatible degree axioms.
-/

import P.Arithmetic.S.SegmentBoundsAndBusemannDiscrepancy
import P.NumberFields.N.NumberFieldWittVanishingReductions
import P.NumberFields.L.LatticeBoundsAndMultilinearInterpolation

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory MetricCone NumberField Module HeightElimination

abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* ResidueClosureWittVectors P

def Pair.upper_companion {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* algClosureZMod π.1 := WittVector.constantCoeff.comp π.2

def WittHomCountBounds : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* ResidueClosureWittVectors P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* ResidueClosureWittVectors P), finrank ℚ F ≤ s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* ResidueClosureWittVectors P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) →
    s.card ≤ padicValInt P (Algebra.norm ℤ a)

def FrobeniusInvariantImageDimension (A : ArithmeticModel) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (algClosureZMod P)) (S : A.M.Sub ι),
    FiniteRankModel.size2 (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      FiniteRankModel.size2 (M := (A.res P).M) ((A.red P S).map t)

def FrobeniusInvariantConeExistence : Prop := Nonempty ArithmeticModel → ∃ A : ArithmeticModel, FrobeniusInvariantImageDimension A

abbrev toFieldMatrix {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F := t.map (algebraMap (𝓞 F) F)

structure ArithmeticModel2 (A : ArithmeticModel) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends EquivariantModel 𝔽 where
  pl : Nat.Primes → IndexSet (M.Sub Unit)
  shiftEq : ∀ ℓ, (pl ℓ).B = Set.univ
  shiftOverlap : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    SubmoduleModel.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.scale2 (padicValInt ℓ q) S
  placeImage : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toSubmoduleModel.Sub ι
  embeddingEq : ∀ ℓ S, placeImage ℓ S = (pl ℓ).placeImage S
  pure2 : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.isIntegralSaturated (placeImage ℓ S) ∧ (pl ℓ).T.growthRate (placeImage ℓ S) = FiniteRankModel.size2 S
  blockSum3 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    placeImage ℓ (S.blockSum S' : M.Sub (ι ⊕ κ)) = (placeImage ℓ S).blockSum (placeImage ℓ S')
  frobeniusLift_comap : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    placeImage ℓ (S ⊓ S'.comap2 (intMatrixCast 𝔽 t)) = placeImage ℓ S ⊓ (placeImage ℓ S').comap2 t
  localAction : ∀ ℓ, (pl ℓ).T.GroupAction2 (finiteRenamingGroup CoordSlot)
  actionCompat : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (localAction ℓ).app g (placeImage ℓ S) = placeImage ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.toSubmoduleModel.Sub ι → (pl ℓ).T.toSubmoduleModel.Sub κ
  op_intMatrix : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (intMatrixCast (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) S,
    op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') = op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤ op ℓ t S ⊔ op ℓ t' S
  op_sub : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    op ℓ t (placeImage ℓ S) ≤ placeImage ℓ (S.map (toFieldMatrix t))
  rel_scalar : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 →
    (pl ℓ).T.rel (placeImage ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FiniteRankModel.size2 S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  dim_red : ∀ π {ι} [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := (A.res π.1).M) (red π S) = FiniteRankModel.size2 S
  map_renaming_eq_action : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (red π S)
  red_add : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red π (S.blockSum S' : M.Sub (ι ⊕ κ)) = (red π S).blockSum (red π S')
  red_sub2 : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.upper_companion) ≤ red π (S.map (toFieldMatrix t))
  red_shift_bounds : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* ResidueClosureWittVectors P)) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (intMatrixCast 𝔽 t))) ((red ⟨P, τ⟩ S).map (intMatrixCast _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (placeImage P (S.map (intMatrixCast 𝔽 t))) ((placeImage P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  dim_ext2 : ∀ U, FiniteRankModel.size2 (ext U) = FiniteRankModel.size2 U
  ext_top : ext ⊤ = ⊤
  ext_pred : ∀ U, A.Generated U → toEquivariantModel.Generated (ext U)
  red_ext : ∀ π U, red π (ext U) = A.red π.1 U

namespace ArithmeticModel2
variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] (B : ArithmeticModel2 A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def localMapDefect (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.placeImage ℓ (S.map (intMatrixCast F t))) ((B.placeImage ℓ S).map t)
def globalMapDefect (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.localMapDefect ℓ t S
def tau2 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * (B.localMapDefect ℓ t S).toReal
theorem reduction_top (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  CompleteValuedLattice.eq_top_of_total_le (L := (A.res π.1).M.Sub Unit) (((B.dim_red π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
def restrictValue (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  Filtration2.map2 (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.dim_red π) (B.reduction_top π) y
def extendFiltration (y : A.M.F) : B.M.F := Filtration2.map2 (L' := B.M.Sub Unit) B.ext B.dim_ext2 B.ext_top y
def isFiniteBasic (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.toEquivariantModel.Generated (y.step a)
abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.toMeasuredLattice.X
instance (ℓ : Nat.Primes) : MulAction (finiteRenamingGroup CoordSlot) (B.X ℓ) := (B.localAction ℓ).toMulAction2
instance (ℓ : Nat.Primes) : IsIsometricSMul (finiteRenamingGroup CoordSlot) (B.X ℓ) := ⟨(B.localAction ℓ).isometry_actOnChains⟩
abbrev actOnSub (g : finiteRenamingGroup CoordSlot) (T : B.M.Sub Unit) : B.M.Sub Unit := (B.act.hom g).app Unit T
def localJoinDefect (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ := ((B.pl ℓ).T.rel (B.placeImage ℓ (S ⊔ S')) (B.placeImage ℓ S ⊔ B.placeImage ℓ S')).toReal
def joinDefect (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.localJoinDefect ℓ S S'
def joinDefectAwayFrom (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.joinDefect S S' - Real.log q * B.localJoinDefect q S S'
def mapVector (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.placeImage ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => B.placeImage ℓ (y.step a ⊓ z.step (c - a)))).toReal
def localHeight (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.heightAt (B.placeImage ℓ S) n.pt.1
def frobeniusRelativeValue (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.placeImage ℓ U) (B.placeImage ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o)).toReal
open Classical in
def relativeHeightAwayFrom (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.frobeniusRelativeValue ℓ a U U'
def localPairingDefect (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).nu2 x) - pairing2 x.center2 z.center2
structure IntegralSupportData (k : ℕ) extends LocalModels.Data2 B.M k where
  mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = intMatrixCast F (mappedLift v)
  one : ∀ v, (mappedLift v).det = 1
  fin : ∀ v, B.isFiniteBasic (z v)
  H : ℕ
  bound : ∀ v, matrixHeight (mappedLift v) ≤ H
def IntegralSupportData.IsReduction {B : ArithmeticModel2 A F} {k} (E : B.IntegralSupportData k) (π : Pair F) (E' : LocalModels.Data2 (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = intMatrixCast _ (E.mappedLift v)) ∧ (∀ v, E'.z v = B.restrictValue π (E.z v)) ∧ E'.R = E.R
end ArithmeticModel2

def logNormAwayFrom {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  logNorm2 a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q

def degreeErrorConstant (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F

structure ArithmeticDegreeTheory {A : ArithmeticModel} (d : DegreeTheory A) {F : Type} [Field F] [NumberField F] (B : ArithmeticModel2 A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.Generated S → B.globalMapDefect t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.Generated S → deg S ≤ 0
  blockSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.Generated S → B.Generated S' →
    deg (S.blockSum S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.Generated S →
    deg (S.map (equivMatrix F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.Generated S → deg ((B.act.hom g).app ι S) = deg S
  commutant_bound_of_pow_sub : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.Generated S → Function.Injective g.mulVec →
    deg S + B.tau2 g S - FiniteRankModel.size2 S * Real.log (matrixHeight g) - logRowSupport g ≤ deg (S.map (intMatrixCast F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.Generated S →
    deg S + B.tau2 (projLeft ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.comap2 (intMatrixCast F (inclRight ι κ)) : B.M.Sub κ) + deg (S.map (intMatrixCast F (projLeft ι κ)) : B.M.Sub ι)
  injBound : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.Generated S → Function.Injective g.mulVec →
    (∀ k i, logHouse (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + degreeErrorConstant F + Real.log (1 + Fintype.card ι)) ≤ deg (S.map (toFieldMatrix g) : B.M.Sub ι)
  deg_ext : ∀ U, A.Generated U → deg (B.ext U) = d.deg U

def ArithmeticModelWithDegreeExistence : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (F : Type) [Field F] [NumberField F], FrobeniusInvariantImageDimension A →
  ∃ B : ArithmeticModel2 A F, Nonempty (ArithmeticDegreeTheory d B)

end ArithmeticCore.NumberFields
