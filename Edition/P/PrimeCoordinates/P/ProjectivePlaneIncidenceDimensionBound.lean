/- Reading edition
Counts projective plane incidences and constructs invertible chart matrices to establish
an eventual lower bound for the dimension of an intersection indexed by lines.
-/

module

public import P.PrimeCoordinates.P.ProjectivePlaneJetInterpolation
public import P.PrimeCoordinates.P.ProjectiveChartCodimensionDefect

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ProjectivePlane
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev ProjectiveLineIndex : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev RationalPoint2 : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def incidentLine : RationalPoint2 p → OnePoint (ZMod p) → ProjectiveLineIndex p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem incident_line_injective (x : RationalPoint2 p) : Function.Injective (incidentLine x) := by
  intro t t' h
  rcases x with j | x <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [incidentLine]

theorem sum_incident_lines (f : ProjectiveLineIndex p → ℝ) : ∑ x, ∑ t, f (incidentLine x t) = (p + 1) * ∑ l, f l := by
  have one : ∀ g : OnePoint (ZMod p) → ℝ, ∑ t, g t = g OnePoint.infty + ∑ s : ZMod p, g s :=
    fun g => Fintype.sum_option g
  have shift : ∀ s b : ZMod p, ∑ a, f (some (s, a + s * b)) = ∑ a, f (some (s, a)) := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) fun a => f (some (s, a))
  have off : ∑ a, ∑ b, ∑ s : ZMod p, f (some (s, a + s * b)) = p * ∑ s : ZMod p, ∑ a, f (some (s, a)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := ZMod p) (f := fun (a s : ZMod p) => f (some (s, a + s * _))), shift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one, incidentLine, OnePoint.elim_infty,
    OnePoint.elim_some, Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def lineChartMatrix (l : ProjectiveLineIndex p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => lineChartMatrix2 p x.1 x.2

theorem line_chart_det_ne_zero (l : ProjectiveLineIndex p) : (lineChartMatrix K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [lineChartMatrix]
  · induction j using OnePoint.rec <;> simp [lineChartMatrix, lineChartMatrix2, Matrix.det_fin_three]

variable (K) in
def eventual_base_mem : RationalPoint2 p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem point_chart_det_ne_zero (x : RationalPoint2 p) : (eventual_base_mem K x).det ≠ 0 := by
  rcases x with j | x
  · induction j using OnePoint.rec <;> simp [eventual_base_mem, Matrix.det_fin_three]
  · simp [eventual_base_mem, Matrix.det_fin_three]

theorem incident_line_chart_row (x : RationalPoint2 p) (t : OnePoint (ZMod p)) : ∃ c : K,
    Matrix.vecMul (lineChartMatrix K (incidentLine x t) 0) (eventual_base_mem K x) =
    ![c * chartMatrix (embed2 p t) 0 0, c * chartMatrix (embed2 p t) 0 1, 0] := by
  induction t using OnePoint.rec with
  | infty =>
    refine ⟨-1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [lineChartMatrix, incidentLine, eventual_base_mem, embed2, chartMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [lineChartMatrix, lineChartMatrix2, incidentLine, eventual_base_mem, embed2,
        chartMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  | coe s =>
    refine ⟨1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [lineChartMatrix, lineChartMatrix2, incidentLine, eventual_base_mem, embed2, chartMatrix,
            Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [lineChartMatrix, lineChartMatrix2, incidentLine, eventual_base_mem, embed2,
        chartMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem exists_separator_of_minor_ne_zero {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, h⟩ := h
  have h' := sub_ne_zero.2 h
  refine ⟨(H i 2 * H' j 2 - H j 2 * H' i 2)⁻¹ • (H' j 2 • Pi.single i 1 - H' i 2 • Pi.single j 1), ?_, ?_⟩ <;>
    simp only [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.single_one_vecMul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.row_apply]
  · field_simp
  · ring

theorem exists_point_chart_separator (x y : RationalPoint2 p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (eventual_base_mem K x) 2 = 1 ∧ Matrix.vecMul l (eventual_base_mem K y) 2 = 0 := by
  refine exists_separator_of_minor_ne_zero ?_
  by_contra hc
  push Not at hc
  have h₁ := hc 0 1
  have h₂ := hc 0 2
  have h₃ := hc 1 2
  have inj : ∀ a b : ZMod p, algebraMap _ K a = algebraMap _ K b ↔ a = b := fun _ _ =>
    (algebraMap (ZMod p) K).injective.eq_iff
  apply h
  rcases x with j | x <;> rcases y with j' | y
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec <;> simp_all [eventual_base_mem]
  · induction j using OnePoint.rec <;> simp [eventual_base_mem] at h₁ h₂
  · induction j' using OnePoint.rec <;> simp [eventual_base_mem] at h₁ h₂
  · simp_all [eventual_base_mem, Prod.ext_iff]

theorem model_integral_pos [Infinite K] {z : ProjectiveLineIndex p → M.F} {R : ℕ} (hz : ∀ l,
    IsIntegerStep (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.mass2 - (n + 1) * ∑ l, linearMomentDeficit (z l) R - p * ∑ l, quadraticMomentDeficit (z l) R +
      ∑ x, quadraticMomentDeficit (truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun t =>
          z (incidentLine x t)) R OnePoint.infty) ((p + 1) * R) ≤
    size2 (⨅ l, transformedStepSubmodule (lineChartMatrix K l) (z l) R n : M.Sub (WittMultiIndex n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (RationalPoint2 p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn'
  obtain ⟨S, hS⟩ := exists_dual_jet_matrices (point_chart_det_ne_zero (K := K)) exists_point_chart_separator q hn
  have key := sum_intersection_defects_le (fun l => transformedStepSubmodule (lineChartMatrix K l)
      (z l) R n) incidentLine incident_line_injective
    (fun x => monomialJetMatrix (eventual_base_mem K x) q n) S hS (fun x t =>
        transformedChartSubmodule (chartMatrix (embed2 p t)) (z (incidentLine x t)) R q)
    fun x t => map_monomialJetMatrix_le_jet_blocks (by rw [det_chartMatrix]; exact one_ne_zero)
        (incident_line_chart_row x t).choose_spec _ R q n
  have line : ∀ l, codim2 (transformedStepSubmodule (lineChartMatrix K l) (z l) R n) =
      (n + 1) * linearMomentDeficit (z l) R - quadraticMomentDeficit (z l) R := fun l =>
    codim_symPow_integer_steps (line_chart_det_ne_zero l) (hz l) (by omega)
  rw [Finset.sum_congr rfl fun x _ => prime_field_chart_codim_defect (fun t => hz (incidentLine x t)) le_rfl, Finset.sum_sub_distrib,
    sum_incident_lines fun l => quadraticMomentDeficit (z l) R, Finset.sum_congr rfl fun l _ => line l, Finset.sum_sub_distrib,
    ← Finset.mul_sum, codim2, dim_top, card_multiIndex_eq_choose] at key
  linarith

end ProjectivePlane
end AuxiliaryTheory.PrimeCoordinates
