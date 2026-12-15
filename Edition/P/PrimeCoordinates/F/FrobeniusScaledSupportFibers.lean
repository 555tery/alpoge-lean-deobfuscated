/- Reading edition
Constructs support data from projective charts and rounded truncations, defines a limit of
rescaled fibers, and embeds the prime field’s projective line into the extension.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportJ

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
section LocalModels
variable {K : Type} [Field K] (M : FiniteRankModel.{0} K)
abbrev UnitSubobject := M.Sub Unit
abbrev TriBits := Filtration2 (UnitSubobject M)
variable {M}
theorem chart_first_row_cross_products_ne2 (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    chartMatrix (N.equivFin.symm v).1 0 0 * chartMatrix (N.equivFin.symm w).1 0 1 ≠
      chartMatrix (N.equivFin.symm v).1 0 1 * chartMatrix (N.equivFin.symm w).1 0 0 := by
  have key : ∀ a b : OnePoint K, a ≠ b → chartMatrix a 0 0 * chartMatrix b 0 1 ≠ chartMatrix a 0 1 * chartMatrix b 0 0 := by
    intro a b h
    cases a <;> cases b <;> simp_all [chartMatrix, eq_comm]
  exact fun v w hvw => key _ _ fun h => hvw (N.equivFin.symm.injective (Subtype.ext h))
def chartSupportData (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (R : ℕ) : Data2 M N.card where
  g v := chartMatrix (N.equivFin.symm v).1
  det v := by rw [det_chartMatrix]; exact one_ne_zero
  pairwise_first_rows_independent := chart_first_row_cross_products_ne2 N
  z v := normalizeTrunc R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := boundedBy_rounded_truncation R _
variable [Infinite K]
def truncatedSupportFiber (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (R : ℕ) (s : OnePoint K) : TriBits M :=
  (chartSupportData N z R).supportFiltration.eval2 (point2 s)
open Classical in
def scaledSupportData (Λ : FrobeniusData K) (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (f : ℕ) :
    Data2 M (N.image (Λ.exists_root_of_pow_eq f)).card :=
  chartSupportData (N.image (Λ.exists_root_of_pow_eq f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def rescaledSupportFiber (Λ : FrobeniusData K) (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (s :
    OnePoint K) (f : ℕ) : TriBits M :=
  (Λ.Q f)⁻¹ • (scaledSupportData Λ N z f).supportFiltration.eval2 (point2 (Λ.exists_root_of_pow_eq f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev exists_root_of_pow_eq (e : ℕ) : OnePoint K → OnePoint K := (FrobeniusData.iterateFrobenius2 K p).exists_root_of_pow_eq e
def supportFiberLimit (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (s : OnePoint K) : TriBits M :=
  haveI : Nonempty (TriBits M) := ⟨0⟩
  limUnder atTop (rescaledSupportFiber (FrobeniusData.iterateFrobenius2 K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem one_point_algebra_map_injective [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) :=
  Option.map_injective (algebraMap (ZMod p) K).injective
def embed2 [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), one_point_algebra_map_injective p⟩

end LocalModels
end AuxiliaryTheory.PrimeCoordinates
