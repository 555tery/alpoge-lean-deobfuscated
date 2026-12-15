/- Reading edition
Uses finiteness of bounded integral vectors for a positive definite form to minimize a
prescribed diagonal entry over all unimodular changes of basis.
-/

import P.Periods.S.SiegelReductionDefinitions
import P.AdditionalResults.T.ThetaSeriesBasicIdentities

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Y : Matrix ν ν ℝ}

theorem integral_congruence_mul (U W : GL ν ℤ) (Y : Matrix ν ν ℝ) : unimodularConj (U * W) Y = unimodularConj W (unimodularConj U Y) := by
  have h : ((U * W : GL ν ℤ) : Matrix ν ν ℤ).map ((↑) : ℤ → ℝ) =
      (U : Matrix ν ν ℤ).map (↑) * (W : Matrix ν ν ℤ).map (↑) := by
    rw [Units.val_mul]
    exact Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [unimodularConj, h, transpose_mul, Matrix.mul_assoc]

theorem posDef_integral_congruence (h : Y.PosDef) (U : GL ν ℤ) : (unimodularConj U Y).PosDef := by
  have hU : IsUnit ((U : Matrix ν ν ℤ).map ((↑) : ℤ → ℝ)) :=
    U.isUnit.map (Int.castRingHom ℝ).mapMatrix
  simpa [unimodularConj, conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hU)

private theorem congruence_diag_eq_column_form (U : GL ν ℤ) (Y : Matrix ν ν ℝ) (i : ν) :
    unimodularConj U Y i i = (fun a => (U a i : ℝ)) ⬝ᵥ Y *ᵥ fun a => (U a i : ℝ) := by
  rw [unimodularConj, Matrix.mul_assoc, Matrix.mul_apply]
  simp [dotProduct, mulVec, Matrix.mul_apply]

omit [DecidableEq ν] in
private theorem finite_integral_quadratic_sublevel (h : Y.PosDef) (R : ℝ) :
    {c : ν → ℤ | ((fun a => (c a : ℝ)) ⬝ᵥ Y *ᵥ fun a => (c a : ℝ)) ≤ R}.Finite := by
  obtain ⟨e, he, hY⟩ := exists_posDef_l1_lower_bound h
  obtain ⟨N, hN⟩ := exists_nat_ge (R / e + 1)
  refine (Set.Finite.pi' fun _ : ν => Set.finite_Icc (-(N : ℤ)) N).subset fun c hc a => ?_
  have h1 : |(c a : ℝ)| ≤ ∑ i, |(c i : ℝ)| :=
    Finset.single_le_sum (f := fun i => |(c i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 : (∑ i, |(c i : ℝ)|) ^ 2 ≤ R / e := by
    rw [le_div_iff₀' he]
    exact (hY _).trans hc
  have h3 : |(c a : ℝ)| ≤ N := by nlinarith [sq_nonneg (∑ i, |(c i : ℝ)| - 1), sq_nonneg (∑ i, |(c i : ℝ)|)]
  exact abs_le.1 (by exact_mod_cast h3)

theorem exists_minimal_congruence_diagonal (h : Y.PosDef) (k : ν) :
    ∃ U : GL ν ℤ, ∀ (W : GL ν ℤ) i, unimodularConj U Y k k ≤ unimodularConj W Y i i := by
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : GL ν ℤ, U₀ = 1 := ⟨1, rfl⟩
  set q : (ν → ℤ) → ℝ := fun c => (fun a => (c a : ℝ)) ⬝ᵥ Y *ᵥ fun a => (c a : ℝ) with hq
  have hfin : {c | (∃ W : GL ν ℤ, c = fun a => W a k) ∧ q c ≤ q fun a => U₀ a k}.Finite :=
    (finite_integral_quadratic_sublevel h _).subset fun c hc => hc.2
  obtain ⟨c, ⟨⟨U, rfl⟩, hU⟩, hMin⟩ := Set.exists_min_image _ q hfin ⟨_, ⟨U₀, rfl⟩, le_rfl⟩
  refine ⟨U, fun W i => ?_⟩
  rw [congruence_diag_eq_column_form, congruence_diag_eq_column_form]
  change q (fun a => U a k) ≤ q fun a => W a i
  by_cases hW : q (fun a => W a i) ≤ q fun a => U₀ a k
  · refine hMin _ ⟨⟨W * GeneralLinearGroup.swap ℤ k i, funext fun a => ?_⟩, hW⟩
    exact (mul_swap_apply_left k i a (W : Matrix ν ν ℤ)).symm
  · exact hU.trans (not_le.1 hW).le

end PeriodLatticeRealization
