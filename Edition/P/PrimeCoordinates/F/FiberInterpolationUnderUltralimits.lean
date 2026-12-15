/- Reading edition
Shows that ultralimit maps preserve fiber interpolation under eventual compatibility or
suitable descending flag and Gram pairing conditions.
-/

module

public import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms
public import P.PrimeCoordinates.S.SupportFiberLimitsAndUltraproducts
public import P.Auxiliary.E.EquivariantAsymptoticFiltrationLimits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AsymptoticFiltrationGeometry
open MetricCone CompleteCATZeroSpace

section GroupAction2
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {Γ : Type} [Group Γ]
def toF (a : GroupAction2 Γ M) : FiniteRankModel.GroupAction2 Γ M := ⟨a.toGroupAction2, a.size2⟩
def ofF (a : FiniteRankModel.GroupAction2 Γ M) : GroupAction2 Γ M := ⟨a.toGroupAction2, a.size2⟩
end GroupAction2

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}
variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem sum_projective_image (f : M.F → ℝ) :
    ∑ v ∈ C.map (embed2 (K := PrimeFieldClosure p) p), f (z (Function.invFun (embed2 p) v)) = ∑ v ∈ C, f (z v) := by
  simp only [Finset.sum_map, Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective _]

theorem fiberInterp_ultralimit_of_flags {I : Type} {𝒰 : Ultrafilter I} (D : I → M.DescendingFlag) {N :
    FiniteRankModel.{0} (PrimeFieldClosure p)}
    (U : FiniteRankModel.UltraLimit 𝒰 (fun i => (D i).inducedMap) N) {V : M.F}
    (hD : ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h : pairing2 V (fibreInterp p C z s) ≤ ∑ v ∈ C, pairing2 V (z v)) :
    (U.pushforward2 fun i => (D i).pushforward2).toFiltration3 (fibreInterp p C z s) =
      fibreInterp p C (fun v => (U.pushforward2 fun i => (D i).pushforward2).toFiltration3 (z v)) s :=
  flag_pushforward_support_fiber_limit p _ _ _ D U hD (h.trans_eq (sum_projective_image C z (pairing2 V)).symm)

theorem fiberInterp_ultralimit_of_eventually {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteRankModel.{0}
    (PrimeFieldClosure p)} {N : FiniteRankModel.{0} (PrimeFieldClosure p)}
    (U : FiniteRankModel.UltraLimit 𝒰 P N) (d : ∀ i, FiniteRankModel.DimensionPreservingMap M (P i))
    (h : ∀ᶠ i in (𝒰 : Filter I), (d i).toFiltration3 (fibreInterp p C z s) = fibreInterp p C (fun v => (d i).toFiltration3 (z v)) s) :
    (U.pushforward2 d).toFiltration3 (fibreInterp p C z s) = fibreInterp p C (fun v => (U.pushforward2 d).toFiltration3 (z v)) s := by
  simp only [U.induced_eq_graded_filtration]
  refine ((U.latticeUltraproduct Unit).ultraproduct_congr h).trans (support_fiber_limit_ultralimit p _ _ U (fun i => (d i).mass2.le)
    (fun v i => (d i).toFiltration3 (z (Function.invFun (embed2 p) v))) fun v _ =>
        FiniteRankModel.UltraLimit.uniformlyApproximable_mapFiltration _ _).symm

end AuxiliaryTheory.PrimeCoordinates.AsymptoticFiltrationGeometry
