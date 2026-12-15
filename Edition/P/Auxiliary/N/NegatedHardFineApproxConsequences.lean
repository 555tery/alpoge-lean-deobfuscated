/- Reading edition
Assuming fine approximation is not hard, rules out a four-point violation for cubic growth
and derives both the diagonal and permutation approximation hypotheses.
-/

module

public import P.Auxiliary.T.TensorWordExpansionAndGridRestriction
public import P.Auxiliary.W.WeightedEdgeDiagonalTensorBounds
public import P.Auxiliary.E.ExpanderGeneratorsFromNoViolation
public import P.Auxiliary.F.FourPointFlatApproximation
import P.Auxiliary.G.GridExpansionToAsymptoticRestriction

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace FourPointObstruction
open SignedSumProduct TensorWordExpansion

private theorem log_card_mul_le_val {P : Type} (F : TensorValuation P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y : Compatibility κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (mkLabeled (line_estimates κ Q) y) := by
  have h : IntRestricts (edgeDiagonal (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2) : Compatibility κ)) fun _ => Q) (line_estimates κ Q) :=
    IntRestricts.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [edgeDiagonal, line_estimates]
  refine le_trans (le_of_eq ?_) (F.upper_companion h.upper_companion y)
  simp [F.edgeDiagonal, hy]

theorem not_realizableByFlat (h : ¬ hardFineApprox) : ¬ RealizableByFlat cubicGrowth := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  have hκ' : (κ : ℝ) = 100 := by exact_mod_cast hκ
  have hβ' : (β : ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, hLambdaAux⟩ := exists_weighted_grid_edge_placement κ
  have hnt : Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.toTensorValuation.comap2 pos
  have hG : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [TensorValuation.comap_d, F.distEq]
  set c : ℝ := 4 * κ + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, hJNonneg, hBound, hLatticeNorm, hL⟩, hu, huc⟩ := ((eventually_split_of_not_hardFineApprox h (δ := 1 / 100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  replace huc : 10 * c ≤ u := Nat.ceil_le.1 huc
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, hHNonneg, hH⟩ := fixedMultiplicityTensor_expansion hJNonneg L hLatticeNorm
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoUpper := Real.log_two_lt_d9
  have hle := GridExpansion.grid_asymp_restricts_cubic (β := β) hpos (by omega) hLambdaAux hu hJNonneg hBound hHNonneg hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have hBetaLe := TensorValuation.AsympMonotone.le' (F := G) (TensorValuation.AsympMonotone.comap2 hF pos) (integral_weighted_edge_tensor.scale2 β)
    (tensorPow_ne_zero (weighted_edge_tensor_ne_zero ⟨(p, q), by simp [hpq]⟩) β) hle id
  have hS := log_card_mul_le_val G (Q := Fin (2 ^ u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.weighted_edge_tensor_val_le (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4 * κ + 8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [G.push', G.pow, Function.id_comp] at hBetaLe
  rw [add_assoc, ← hc] at hT
  have hcard : Real.log (Fintype.card (Fin (2 ^ u))) = u * Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at hBetaLe
  nlinarith

theorem not_fourPointViolation (h : ¬ hardFineApprox) : ¬ FourPointViolation cubicGrowth := fun h' => not_realizableByFlat h h'.importedPlaneHeightTheorem

theorem obstruction_of_not_hardFineApprox (h : ¬ hardFineApprox) : DiagonalApproximationHypothesis := main_of_not_violation_cubic (not_fourPointViolation h)

theorem cubeCover_of_not_hardFineApprox (h : ¬ hardFineApprox) : PermutationApproximationHypothesis := of_not_fourPointViolation (not_fourPointViolation h)

end FourPointObstruction

end AuxiliaryTheory
