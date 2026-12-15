/- Reading edition
Defines closed sublattices with real shifts, distinguished bounds, saturation and relative
values, together with conditions describing how nonzero integer scalars act.
-/

module

public import P.Auxiliary.S.SubmoduleExpressionNormalForms

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

structure Closed2 extends MeasuredLattice.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toSubmoduleModel.Sub ι)
  closure3 : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  mapMem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  inf_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.comap2 t ∈ C ι
  sumMem : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.blockSum T ∈ C (ι ⊕ κ)
  scale2 : ℝ → ∀ {ι : Type} [Fintype ι], toSubmoduleModel.Sub ι → toSubmoduleModel.Sub ι
  tensorPow_mem : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, scale2 t S ∈ C ι
  tensorPowEqShift : ∀ t {ι} [Fintype ι] (A : L ι), scale2 t A.1 = (shift (-t) ι A).1
  pow_le_pow_of_le : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, scale2 t S ≤ S
  tensorPow_limit_sup_shiftedBase : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, scale2 t S ⊔ scale2 φ (o.pow ι) =
      scale2 t (S ⊔ scale2 (φ - t) (o.pow ι))
  supShiftedOriginMem : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ scale2 φ (o.pow ι) ∈ L ι
  rel_span_sup_level_pow : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ scale2 φ (o.pow ι)) (T ⊔ scale2 φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toSubmoduleModel.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ scale2 n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ scale2 n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (scale2 (-φ) (o.pow ι)) + rel (scale2 φ (o.pow ι)) A) atTop (𝓝 0)

namespace Closed2
variable (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub (ι : Type) := T.toSubmoduleModel.Sub ι
abbrev X := T.toMeasuredLattice.X
def isIntegralSaturated (S : T.toSubmoduleModel.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.scale2 t (T.o.pow ι) = T.scale2 t S
def growthRate (S : T.toSubmoduleModel.Sub ι) : ℝ := (T.rel S (T.scale2 1 (T.o.pow ι))).toReal
def stepIndex (S S' : T.toSubmoduleModel.Sub ι) : ℝ := (T.rel S S').toReal - (T.rel S' S).toReal
def joinShiftedUnit (φ : ℝ) (S : T.Sub ι) : T.Sub ι := S ⊔ T.scale2 φ (T.o.pow ι)
def shiftOverlap (S : T.Sub ι) (φ : ℝ) : ℝ := (T.rel S (T.scale2 φ (T.o.pow ι))).toReal
def isClosedGLB (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
def isClosedLUB (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
def closedInf (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.isClosedGLB s S then h.choose else ⊥
open Classical in
def closedSup (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.isClosedLUB s S then h.choose else ⊥
def hom_isSaturated (S : T.Sub ι) : T.Sub ι := T.closedSup (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.scale2 (-t) S)
def isPadicScaling (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  SubmoduleModel.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.scale2 (padicValInt ℓ q) S
def isTrivialScaling : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  SubmoduleModel.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end Closed2

end AuxiliaryTheory
