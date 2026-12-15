/- Reading edition
Shows that controlled approximation bounds interpolated norms and propagates through
interpolation when the norms agree and the evaluation point lies outside at least three
nodes.
-/

module

public import P.PrimeCoordinates.A.AsymptoticFiberInterpolationTransfer
public import P.PrimeCoordinates.P.PrimeFieldFibreInterpolation
import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimit

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {p : ℕ} [Fact p.Prime]

theorem fibre_interp_norm_le_and_control {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Ξ targetFiltration :
    M.F} (hFiltrationRelation : Filtration2.IsOpposite Ξ targetFiltration) (C : Finset (OnePoint (ZMod p)))
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, Filtration2.CancelsOnSteps Ξ targetFiltration (y v)) (h :
        ∀ v ∈ C, ControlledApprox Ξ (x v) (y v)) (s) :
    norm2 (fibreInterp p C x s) ≤ norm2 (fibreInterp p C y s) ∧
      (norm2 (fibreInterp p C y s) ≤ norm2 (fibreInterp p C x s) → 3 ≤ C.card → s ∉ C →
          ControlledApprox Ξ (fibreInterp p C x s) (fibreInterp p C y s)) := by
  obtain ⟨N, d, V', inducedMap, bot⟩ := exists_asymptotic_fibre_transfer Ξ
  have hFibreInterpEq : fibreInterp p C (fun v => d.toFiltration3 (x v)) s = d.toFiltration3 (fibreInterp p C y s) := by
    rw [bot C y s (gram_fibre_interp_eq_sum hFiltrationRelation hy s).le]
    exact projective_op_congr (fun v hVMem => dist_eq_zero.1 ((asymptotic_dist_eq_map_dist inducedMap _ _).symm.trans (h v hVMem))) s
  have norm_graph_map : norm2 (fibreInterp p C (fun v => d.toFiltration3 (x v)) s) = norm2 (fibreInterp p C y s) := by
    rw [hFibreInterpEq]
    exact (Filtration2.inner_le_map_and_norm_map (d.inducedMap Unit) (d.rank_split_eq Unit) (d.split_top Unit) (fibreInterp p C y s) 0).2
  let x' : OnePoint (PrimeFieldClosure p) → M.F := fun v => x (Function.invFun (embed2 p) v)
  refine ⟨(norm_support_fiber_le_of_map p (C.map (embed2 p)) x' (embed2 p s) d (embed2 p s)).trans norm_graph_map.le, fun le h3 hs => ?_⟩
  rw [ControlledApprox, asymptotic_dist_eq_map_dist inducedMap, ← hFibreInterpEq, dist_eq_zero]
  exact map_fiber_eq_of_norm_le p (C.map (embed2 p)) x' d (s := embed2 p s) (by simpa using h3) (by simpa using hs)
      (norm_graph_map.trans_le le)

end AuxiliaryTheory.PrimeCoordinates
