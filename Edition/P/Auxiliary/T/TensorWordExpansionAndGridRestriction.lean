/- Reading edition
Derives small split decompositions from failure of fine approximation, expands fixed
multiplicity tensors with quantitative bounds, and propagates height restrictions through
grid contraction.
-/

module

public import P.Auxiliary.S.SignTensorApproximationHardness
public import P.Auxiliary.G.GridContractionTensorEstimates
public import P.Auxiliary.W.WeightedGridEdgePlacementInThePlane
public import P.Auxiliary.A.AsymptoticRestrictionClosureProperties
import P.Auxiliary.S.SignTableFourfoldSums
import P.Auxiliary.R.RefinedTensorExpansionAndFactorBounds
import P.Auxiliary.G.GridContractionEdgeFactorization

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion

def HasSplitDecomposition (u J : ℕ) (D : (CellSide → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (CellSide → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    RatRestricts (R j) (edgeDiagonal pairedCellSide fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem eventually_split_of_not_hardFineApprox (h : ¬ hardFineApprox) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (CellSide → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧ (J : ℝ) ≤ 2 ^ (δ * u) ∧
      HasSplitDecomposition u J (L 0) ∧ Split2 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  have hEventuallyExistsJ : ∀ᶠ u : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * u) ∧ approxBySignTables u J (1 / 2)
      (1 / 2 ^ ((C₀ + 5) * u)) := by
    by_contra hc
    refine h (hardHalfApprox.implies_hardFineApprox ⟨δ, C₀ + 5, hδ.1, (not_eventually.1 hc).mono fun u hu J hIndexJ hI => ?_⟩)
    exact hu ⟨J, hIndexJ, hI⟩
  filter_upwards [hEventuallyExistsJ, eventually_ge_atTop 2]
  rintro u ⟨J, hIndexJ, hI⟩ hu
  have hJ' : (J : ℝ) ≤ 2 ^ u := by
    rw [← Real.rpow_natCast]
    exact hIndexJ.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2))
  obtain ⟨L, t, hL, hsplit⟩ := exists_split_of_approxBySignTables hu hJ' hI
  rcases J.eq_zero_or_pos with rfl | hJNonneg
  ·
    refine ⟨L, 1, one_pos, ?_, ⟨fun _ => 0, by simpa using hL, fun _ => ⟨0, u.zero_le,
        EdgeDimensionBound.topPath.upper_companion⟩⟩, hsplit⟩
    exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg)
  · exact ⟨L, J, hJNonneg, hIndexJ, ⟨_, hL, fun j => ⟨_, (t j).hp, (RatRestricts.smul _ _).trans
      (intRestricts_signTableSum (t j)).upper_companion⟩⟩, hsplit⟩

private theorem intRestricts_smul_of_dvd {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (CellSide → Q) → ℚ) :
    IntRestricts ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using IntRestricts.intSmul_self c ((a : ℚ) • T)

theorem fixedMultiplicityTensor_expansion {u J : ℕ} (hIndexJ : 0 < J) (L : Fin 3 → (CellSide → Fin (2 ^ u)) →
    ℚ) (hL : HasSplitDecomposition u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (CellSide → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        fixedMultiplicityTensor L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ HeightRestricts (H ^ k) (R P)
            (edgeDiagonal pairedCellSide fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R, hR, hres⟩ := hL
  choose p hp hres using hres
  choose a ha hres using fun j => (hres j).exists_height.choose_spec.imp fun _ h => And.intro h.1 h.2.2
  choose b hb hint using fun c => exists_integral_scaling (L c)
  set q := (∏ j, a j) * ∏ c, b c with hq
  have hqPos : 0 < q := Nat.mul_pos (prod_pos fun j _ => ha j) (prod_pos fun c _ => hb c)
  have hOneLeQ : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hqPos
  have hL' : ∀ c, Integral (((q : ℚ) • L) c) := fun c =>
    (intRestricts_smul_of_dvd ((dvd_prod_of_mem b (mem_univ c)).mul_left _) _).curve_coordinates_integral_over_x (hint c)
  have hR' : ∀ j, EdgeDimensionBound pairedCellSide (((q : ℚ) • R) j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e := fun j =>
    (intRestricts_smul_of_dvd ((dvd_prod_of_mem a (mem_univ j)).mul_right _) _).trans (hres j)
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(coordinateSubmodule L R c o z : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, by linarith, fun k τ hτ => ⟨fun P => ∑ ν, if ∑ i, (ν i).elim 0 p = P.1 then explicit_inequalities_hold L R τ ν else 0,
    fun P e => _, ?_, fun P => ⟨fun _ => ?_, ⟨q ^ k, pow_pos hqPos k, ?_, ?_⟩, ?_, sum_log_le hIndexJ hτ P⟩⟩⟩
  · rw [tensor_sum_eq_sum_refinements hR, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    have : ∑ i, (ν i).elim 0 p ≤ u * k := by
      refine (sum_le_card_nsmul _ _ u fun i _ => ?_).trans_eq (by simp [mul_comm])
      cases ν i <;> simp [hp]
    rw [Fintype.sum_eq_single (⟨_, Nat.lt_succ_of_le this⟩ : Fin (u * k + 1)), ite_eq_left rfl]
    exact fun P hP => ite_eq_right fun h => hP (Fin.ext h.symm)
  · positivity
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  · simpa [refinement_smul, smul_sum] using grouped_refinement_factor_bounds (k := k) (Fintype.card_fin _) hL' hp hR' τ P
  · refine le_trans ?_ ((sum_abs_refinements_le τ).trans (pow_le_pow_left₀ hB0 (by linarith) k))
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    simp only [Finset.sum_apply, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
    split_ifs <;> simp

theorem heightRestricts_push_gridContraction {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ] [DecidableEq Λ]
    (R : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) (sz : ImportedHeightTransferSite g → Fin 4 →
        ℕ) (hAtomCount2 : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, HeightRestricts H (R s) (edgeDiagonal pairedCellSide fun i => Fin (sz s i))) (π : GridEdge g →
        Λ) (hm : Compatibility g → Λ) :
    HeightRestricts (H ^ g ^ 2) (push hm (gridContraction2 R))
      (edgeDiagonal (E := ImportedHeightTransferSite g × Fin 4 ⊕ Compatibility g)
        (Sum.elim (fun w b => π (cellEdge w.1 (pairedCellSide w.2 b))) fun e b => cond b (hm e) (π (boundaryEdge e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hq hQBound25 hR using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => hq s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    exact (prod_le_prod₀ (fun s _ => (q s).cast_nonneg) fun s _ => hQBound25 s).trans_eq (by simp)
  · have := intRestricts_push_gridContraction pairedCellSide _ sz hAtomCount2 hR π hm
    rw [gridContraction_smul_prod] at this
    rw [Nat.cast_prod]
    exact this

end TensorWordExpansion

end AuxiliaryTheory
