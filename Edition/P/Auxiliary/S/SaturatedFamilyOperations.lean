/- Reading edition
Bundles saturated families into a partially ordered type and defines generated joins,
intersections, transformations, evaluation, growth rates, degree bounds, and coordinate
truncations.
-/

module

public import P.Auxiliary.G.GradedSubspaceFamiliesSaturation
import P.Auxiliary.R.ResiduePullbackAndFrobeniusSaturation
import P.Auxiliary.G.GradedSaturationAndSymmetricPowers

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem StructuralData.IsShiftStable.saturation_isSaturated {a : StructuralData M} (h : a.IsShiftStable) :
    a.saturation2.IsSaturated2 := GradedSaturation.saturation_isSaturated h
theorem StructuralData.IsSaturated2.mul {a : StructuralData M} (h : a.IsSaturated2) : a.IsShiftStable :=
    PolynomialTruncation.stable_of_isSaturated h
theorem StructuralData.IsShiftStable.sup2 {a a' : StructuralData M} (h : a.IsShiftStable) (h' : a'.IsShiftStable) :
    StructuralData.IsShiftStable fun e => a e ⊔ a' e :=
  fun α β e => (SubmoduleModel.Sub.map_sup2 ..).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem StructuralData.IsSaturated2.inf2 {a a' : StructuralData M} (h : a.IsSaturated2) (h' : a'.IsSaturated2) :
    StructuralData.IsSaturated2 fun e => a e ⊓ a' e :=
  fun α β e h₀ => by rw [SubmoduleModel.Sub.comap_inf2, h α β e h₀, h' α β e h₀]
theorem StructuralData.isSaturated_const (S : M.Sub Unit) : StructuralData.IsSaturated2 fun e =>
    productSub fun _ : Fin e => S := GradedSaturation.isSaturated_const S
theorem StructuralData.IsShiftStable.pushforward2 {N : FiniteRankModel.{0} K} (d :
    FiniteRankModel.DimensionPreservingMap M N) {a : StructuralData M} (h : a.IsShiftStable) :
    StructuralData.IsShiftStable fun e => d.inducedMap (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.inducedMap _).monotone (h α β e))
theorem StructuralData.IsSaturated2.hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    {a : StructuralData M} (h : a.IsSaturated2) :
    StructuralData.IsSaturated2 (M := N) fun e => φ.app (Fin e) (a e) :=
  fun α β e h₀ => by rw [← φ.comapComm, h α β e h₀]
theorem StructuralData.IsSaturated2.changeCoordinates (γ : GL (Fin 2) K) {a : StructuralData M} (h : a.IsSaturated2) :
    StructuralData.IsSaturated2 fun e => (a e).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) :=
        GradedSaturation.is_saturated_map_symPow γ h
theorem StructuralData.IsSaturated2.pull (Λ : FrobeniusData K) {a : StructuralData M} (h : a.IsSaturated2) :
    (a.pull Λ.q).IsSaturated2 := PolynomialTruncation.is_saturated_pull Λ h

@[ext] structure SaturatedFamily (M : FiniteRankModel.{0} K) where
  b : StructuralData M
  sat : b.IsSaturated2

namespace SaturatedFamily
instance : PartialOrder (SaturatedFamily M) := PartialOrder.lift SaturatedFamily.b fun _ _ => SaturatedFamily.ext
theorem le_iff_pointwise {𝔟 otherFamily2 : SaturatedFamily M} : 𝔟 ≤ otherFamily2 ↔ ∀ e, 𝔟.b e ≤ otherFamily2.b e := Iff.rfl
def const (S : M.Sub Unit) : SaturatedFamily M := ⟨_, StructuralData.isSaturated_const S⟩
def inf2 (𝔟 otherFamily2 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.inf2 otherFamily2.sat⟩
def gen (a : StructuralData M) (h : a.IsShiftStable) : SaturatedFamily M := ⟨_, h.saturation_isSaturated⟩
def join2 (𝔟 otherFamily2 : SaturatedFamily M) : SaturatedFamily M := gen _ (𝔟.sat.mul.sup2 otherFamily2.sat.mul)
def pull (Λ : FrobeniusData K) (𝔟 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (𝔟 : SaturatedFamily M) :
    SaturatedFamily N := ⟨_, 𝔟.sat.hom φ⟩
def changeCoordinates (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.changeCoordinates γ⟩
def pushforward2 {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (𝔟 :
    SaturatedFamily M) : SaturatedFamily N := gen _ (𝔟.sat.mul.pushforward2 d)

variable (𝔟 otherFamily2 : SaturatedFamily M)
def eval2 (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (evalRow p e)
def growthRate : ℝ := ⨆ e, (FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2 (𝔟.b e))
def HasFiniteDegree : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e))
def degree4 : ℝ := ⨆ e : ℕ, (e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e))
def jets (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).comap2 (symPowMatrix g e)).map (trunc K q e)

end SaturatedFamily
end LocalModels
end AuxiliaryTheory
