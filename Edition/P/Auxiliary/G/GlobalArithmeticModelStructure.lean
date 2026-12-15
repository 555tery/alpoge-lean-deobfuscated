/- Reading edition
Packages an equivariant rational model with places at every prime, Frobenius-type maps and
reductions, and proves equivariance and basic compatibilities of the reduction and place
maps.
-/

module

public import P.Auxiliary.P.PlacesAndBusemannFunctions
public import P.Auxiliary.P.PlaceEmbeddingFromRankData
public import P.AdditionalResults.S.SingleModuleReexportJ
import P.Auxiliary.C.ConvexClosureOfBoundedSublattices

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

abbrev algClosureZMod (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Field (algClosureZMod P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Infinite (algClosureZMod P) := IsAlgClosed.instInfinite
instance (P : Nat.Primes) : CharP (algClosureZMod P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

structure ArithmeticModel extends EquivariantModel ℚ where
  prod : DisjointDimensionProduct PartitionPath.IsAdapted2 F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toEquivariantModel.Generated S' ∧ ValuedLattice.dist2 S S' < ε
  pl : Nat.Primes → IndexSet (M.Sub Unit)
  shiftEq : ∀ ℓ, (pl ℓ).B = Set.univ
  shiftOverlap : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    SubmoduleModel.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.scale2 (padicValInt ℓ q) S
  placeImage : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toSubmoduleModel.Sub ι
  embeddingEq : ∀ ℓ S, placeImage ℓ S = (pl ℓ).placeImage S
  pure2 : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.isIntegralSaturated (placeImage ℓ S) ∧
      (pl ℓ).T.growthRate (placeImage ℓ S) = FiniteRankModel.size2 S
  blockSum3 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    placeImage ℓ (S.blockSum S' : M.Sub (ι ⊕ κ)) = (placeImage ℓ S).blockSum (placeImage ℓ S')
  frobeniusLift_comap : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    placeImage ℓ (S ⊓ S'.comap2 (intMatrixCast ℚ t)) = placeImage ℓ S ⊓ (placeImage ℓ S').comap2 t
  map_frobenius_lift2 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (placeImage ℓ S).map t ≤ placeImage ℓ (S.map (intMatrixCast ℚ t))
  localAction : ∀ ℓ, (pl ℓ).T.GroupAction2 (finiteRenamingGroup CoordSlot)
  actionCompat : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (localAction ℓ).app g (placeImage ℓ S) = placeImage ℓ ((act.hom g).app ι S)
  matrixCondition : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toEquivariantModel.basicSubs) → S 0 = LocalModels.productSub U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ SubmoduleModel.Sub.mapVector (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, IsTransport (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FiniteRankModel.size2 (U j)) fun i : Fin n => FiniteRankModel.size2 (S (i + 1)) -
            FiniteRankModel.size2 (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (placeImage ℓ (S (i + 1)))
        (placeImage ℓ (S i) ⊔ SubmoduleModel.Sub.mapVector (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (transportEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, EquivariantModel (algClosureZMod P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  dim_red : ∀ P {ι} [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := (res P).M) (red P S) = FiniteRankModel.size2 S
  redStep : ∀ P (x : PartitionPath CoordSlot) a, x.IsAdapted2 → red P ((F x).step a) = ((res P).F x).step a
  map_renaming_eq_action : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  red_add : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.blockSum S' : M.Sub (ι ⊕ κ)) = (red P S).blockSum (red P S')
  red_shift_bounds : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (intMatrixCast _ t) ≤ red P (S.map (intMatrixCast ℚ t)) ∧
    (res P).M.rel (red P (S.map (intMatrixCast ℚ t))) ((red P S).map (intMatrixCast _ t)) ≤
      (pl P).T.rel (placeImage P (S.map (intMatrixCast ℚ t))) ((placeImage P S).map t)

namespace ArithmeticModel
variable (A : ArithmeticModel) {ι κ : Type} [Fintype ι] [Fintype κ]
def localDefect (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.placeImage ℓ (S.map (intMatrixCast ℚ t))) ((A.placeImage ℓ S).map t)).toReal
def tau2 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.localDefect ℓ t S
theorem reduction_top (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  CompleteValuedLattice.eq_top_of_total_le (L := (A.res P).M.Sub Unit) (((A.dim_red P ⊤).trans A.mass).trans (A.res P).mass.symm).ge
def restrictValue (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  Filtration2.map2 (L' := (A.res P).M.Sub Unit) (A.red P) (A.dim_red P) (A.reduction_top P) y
def isFiniteBasic (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.toEquivariantModel.Generated (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.toMeasuredLattice.X
instance (ℓ : Nat.Primes) : MulAction (finiteRenamingGroup CoordSlot) (A.X ℓ) := (A.localAction ℓ).toMulAction2
instance (ℓ : Nat.Primes) : IsIsometricSMul (finiteRenamingGroup CoordSlot) (A.X ℓ) := ⟨(A.localAction ℓ).isometry_actOnChains⟩
theorem height_smul_origin_fixed (ℓ) (g : finiteRenamingGroup CoordSlot) (n : A.X ℓ) :
    (A.pl ℓ).volume3 (g • n) = (A.pl ℓ).volume3 n ∧ g • (ImportedChain.o : A.X ℓ) = ImportedChain.o :=
  ⟨(A.localAction ℓ).volume3 g n.pt.2, (A.localAction ℓ).actOnChains_origin g⟩
theorem place_tree_compatible (ℓ : Nat.Primes) : (A.pl ℓ).T.isPadicScaling ℓ := A.shiftOverlap ℓ
theorem truncation_eq_zero_of_invariant (y : A.M.F) (h : ∀ g : finiteRenamingGroup CoordSlot,
    A.toEquivariantModel.modularAction g y = y) : y.center2 = 0 :=
  A.toEquivariantModel.truncation_eq_zero_of_invariant A.prod (A.dense Unit) y h
def placeEmbedding (ℓ : Nat.Primes) : PlaceEmbedding A.M (A.pl ℓ).T :=
  ⟨A.placeImage ℓ, A.pure2 ℓ, A.blockSum3 ℓ, A.frobeniusLift_comap ℓ, A.map_frobenius_lift2 ℓ⟩
theorem reduce_embed (P : Nat.Primes) {x : PartitionPath CoordSlot} (h : x.IsAdapted2) : A.restrictValue P (A.F x) = (A.res P).F x :=
  Filtration2.ext (funext fun a => A.redStep P x a h)
private theorem placeMap_actOn (ℓ) (g : finiteRenamingGroup CoordSlot) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).lubMap (A.toEquivariantModel.modularAction g y) = (A.localAction ℓ).actOnChains g ((A.pl ℓ).lubMap y) := by
  have hy' : (Set.range (A.toEquivariantModel.modularAction g y).step).Finite :=
    (hy.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.pl ℓ).placeImage S ∈ (A.pl ℓ).T.C Unit := fun S => ((A.pl ℓ).pure S).1
  refine ImportedChain.ext (Subtype.ext ((A.localAction ℓ).app_isLUB_eq g (fun β => (A.pl ℓ).T.tensorPow_mem _ _ (hC _))
    ((A.pl ℓ).T.closure3 _ ((A.pl ℓ).lubMap y).pt.2) ((A.pl ℓ).T.closure3 _ ((A.pl ℓ).lubMap _).pt.2) ((A.pl ℓ).lubMapSpec y hy) ?_))
  simp only [(A.localAction ℓ).scale2 g _ _ (hC _)]
  simpa only [← A.embeddingEq, A.actionCompat, EquivariantModel.actOn_step] using (A.pl ℓ).lubMapSpec _ hy'
theorem placeData_actOn (ℓ) (g : finiteRenamingGroup CoordSlot) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).nu2 (A.toEquivariantModel.modularAction g y) = g • (A.pl ℓ).nu2 y ∧
    (A.pl ℓ).b (A.toEquivariantModel.modularAction g z) (g • n) = (A.pl ℓ).b z n := by
  have key := (A.pl ℓ).center_equivariant _ ((A.localAction ℓ).isometry_actOnChains g) (A.toEquivariantModel.modularAction g)
    (A.toEquivariantModel.isometry_actOn g).continuous (A.toEquivariantModel.actOn_smul g)
    (fun y => by rw [Filtration2.center2, Filtration2.center2, A.toEquivariantModel.degree_actOn, A.toEquivariantModel.actOn_shift])
    fun _ hy => A.placeMap_actOn ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩
end ArithmeticModel

end AuxiliaryTheory
