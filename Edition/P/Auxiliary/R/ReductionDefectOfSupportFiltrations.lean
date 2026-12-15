/- Reading edition
Defines a primewise defect from section mass increases, bounds it by local defects, and
relates it to squared norms and distances between reduced evaluation filtrations.
-/

module

public import P.Auxiliary.S.SectionReductionAndDegreeEstimates
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SupportReduction
open MetricCone ArithmeticModel LocalModels SubmoduleModel.Sub
variable {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) {P : Nat.Primes} {E' E'' : Data2 (A.res P).M k}

theorem reduction_unique (h : E.IsReduction P E') (h' : E.IsReduction P E'') : E' = E'' := by
  obtain ⟨g, _, _, z, R, _⟩ := E'
  obtain ⟨g', _, _, z', R', _⟩ := E''
  obtain rfl : g = g' := funext fun v => (h.1 v).trans (h'.1 v).symm
  obtain rfl : z = z' := funext fun v => (h.2.1 v).trans (h'.2.1 v).symm
  obtain rfl : R = R' := h.2.2.trans h'.2.2.symm
  rfl

theorem reduction_radius_eq (h : E.IsReduction P E') : E'.degree2 = E.degree2 := by rw [Data2.degree2, h.2.2, Data2.degree2]

theorem adapted_of_reduction_adapted (h : E.IsReduction P E') {p : ℤ × ℤ} (hp : E'.IsAdapted (p.1, p.2)) :
    E.IsAdapted (intPairToRat p) := by
  refine ⟨fun h₀ => hp.1 ?_, fun v h₀ => hp.2 v ?_⟩
  · obtain ⟨h₁, h₂⟩ : p.1 = 0 ∧ p.2 = 0 := by simpa [intPairToRat, Prod.ext_iff] using h₀
    simp [h₁, h₂]
  · have int : E.mappedLift v 0 0 * p.1 + E.mappedLift v 0 1 * p.2 = 0 := by
      simp only [Data2.ratio_scalar_descends, E.cast, intPairToRat, Matrix.map_apply] at h₀
      exact_mod_cast h₀
    simpa [Data2.ratio_scalar_descends, h.1] using congrArg (Int.cast : ℤ → algClosureZMod P) int

def sectionMassDefect (E' : Data2 (A.res P).M k) (e : ℕ) : ℝ := FiniteRankModel.size2 (E'.product_le_sections e) -
    FiniteRankModel.size2 (E.product_le_sections e)

theorem sectionMassDefect_nonneg (h : E.IsReduction P E') (e : ℕ) : 0 ≤ sectionMassDefect E E' e :=
  sub_nonneg.2 (A.dim_red P (E.product_le_sections e) ▸ FiniteRankModel.dim_mono (red_sections_le E h e))

open Classical in
def reductionDefect (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.IsReduction P E' then ∑ j ∈ Finset.range (2 * E.degree2), sectionMassDefect E h.choose (j + 1) else 0

theorem reductionDefect_eq_sum (h : E.IsReduction P E') : reductionDefect E P = ∑ j ∈ Finset.range (2 * E.degree2),
    sectionMassDefect E E' (j + 1) := by
  have ex : ∃ E', E.IsReduction P E' := ⟨E', h⟩
  rw [reductionDefect, dite_eq_left ex, reduction_unique E ex.choose_spec h]

theorem reductionDefect_nonneg (P : Nat.Primes) : 0 ≤ reductionDefect E P := by
  rw [reductionDefect]
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => sectionMassDefect_nonneg E h.choose_spec _, le_rfl]

theorem reductionDefect_le_sum_localDefect (d : DegreeTheory A) (P : Nat.Primes) :
    reductionDefect E P ≤ ∑ j ∈ Finset.range (2 * E.degree2), A.localDefect P (jointJetMatrix E (j + 1)) (jointJetDomain E (j + 1)) := by
  rw [reductionDefect]
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => dim_sections_jump_le_localDefect E d h.choose_spec _,
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem norm_sq_eval_reduction (h : E.IsReduction P E') {p : ℚ × ℚ} {p' : algClosureZMod P × algClosureZMod P}
    (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm2 (E'.supportFiltration.eval2 p') ^ 2 = norm2 (E.supportFiltration.eval2 p) ^ 2 + 2 * reductionDefect E P := by
  have below := E.sum_dim_product_eq_norm_sq hp
  have above := E'.sum_dim_product_eq_norm_sq hp'
  simp only [reduction_radius_eq E h, h.2.1, degree_reduce, (A.res P).mass] at above
  rw [A.mass] at below
  simp only [reductionDefect_eq_sum E h, sectionMassDefect, Finset.sum_sub_distrib]
  linarith

theorem eval_rel_le_sectionMassDefect (h : E.IsReduction P E') (p : ℤ × ℤ) (e : ℕ) :
    ValuedLattice.rel ((E'.product_le_sections e).map (evalRow ((p.1 : algClosureZMod P),
        (p.2 : algClosureZMod P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.product_le_sections e).map (evalRow (intPairToRat p) e))) ≤ sectionMassDefect E E' e := by
  have low := (A.red_shift_bounds P (evalRow p e) (E.product_le_sections e)).1
  rw [show intMatrixCast ℚ (evalRow p e) = evalRow (intPairToRat p) e from map_evalRow (Int.castRingHom ℚ) p e,
    show intMatrixCast (algClosureZMod P) (evalRow p e) = evalRow ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) e from
      map_evalRow (Int.castRingHom (algClosureZMod P)) p e] at low
  refine (ValuedLattice.rel_anti_right _ low).trans ?_
  rw [← FiniteRankModel.rel_toReal, sectionMassDefect, ← A.dim_red P (E.product_le_sections e),
      ← FiniteRankModel.rel_toReal_eq_dim_sub (red_sections_le E h e)]
  exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) (MeasuredSystem.rel_map_le _ _ _ _)

theorem eval_step_eq_map_evalRow {K : Type} [Field K] {M : FiniteRankModel.{0} K} (D : Data2 M k) {p : K × K}
    (hp : D.IsAdapted p) (j : ℕ) :
    (D.eval2 p).step (D.degree2 - j) = (D.product_le_sections (j + 1)).map (evalRow p (j + 1)) := by
  have idx : D.stepIndex (D.degree2 - j) = j + 1 := by
    rw [Data2.stepIndex, show (D.degree2 - j : ℝ) = ((D.degree2 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.eval_step_eq_map hp]
  exact congrArg (fun e => (D.product_le_sections e).map (evalRow p e)) idx

theorem dist_sq_reduce_eval_le (h : E.IsReduction P E') {p : ℤ × ℤ} (hp' : E'.IsAdapted (p.1, p.2)) :
    dist (A.restrictValue P (E.eval2 (intPairToRat p))) (E'.eval2 (p.1, p.2)) ^ 2 ≤ 4 * E.degree2 * reductionDefect E P := by
  have hp := adapted_of_reduction_adapted E h hp'
  have hx : GridBounded (E'.eval2 (p.1, p.2)) 1 E.degree2 :=
    grid_bounded_one_iff_integer_step.2 (reduction_radius_eq E h ▸ E'.supportFiltration_eval_of_adapted hp' ▸
        E'.supportFiltration_eval_boundedBy hp'.1)
  have hy : GridBounded (A.restrictValue P (E.eval2 (intPairToRat p))) 1 E.degree2 :=
    gridBounded_reduceFiltration P (grid_bounded_one_iff_integer_step.2 (E.supportFiltration_eval_of_adapted
        hp ▸ E.supportFiltration_eval_boundedBy hp.1))
  have mean : (E'.eval2 (p.1, p.2)).mean2 = (A.restrictValue P (E.eval2 (intPairToRat p))).mean2 := by
    rw [degree_reduce, ← E.supportFiltration_eval_of_adapted hp, ← E'.supportFiltration_eval_of_adapted hp',
        E.supportFiltration_degree_eq_sum hp.1, E'.supportFiltration_degree_eq_sum hp'.1]
    simp only [h.2.1, degree_reduce]
  have l1 : ∫ a, ValuedLattice.rel ((E'.eval2 (p.1, p.2)).step a) ((A.restrictValue P (E.eval2
      (intPairToRat p))).step a) ≤ reductionDefect E P := by
    rw [integral_eq_sum_ceil_grid one_pos (r := E.degree2) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hy.bounded2.low a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hx.2.2 a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [sum_Ioc_eq_sum_fin _ fun a => ValuedLattice.rel ((E'.eval2 (p.1, p.2)).step a) ((A.restrictValue P
        (E.eval2 (intPairToRat p))).step a), reductionDefect_eq_sum E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [step_reduce, eval_step_eq_map_evalRow E.toData2 hp, ← reduction_radius_eq E h, eval_step_eq_map_evalRow E' hp']
    exact eval_rel_le_sectionMassDefect E h p _
  have law := (Filtration2.dist_sq_and_norm_sq_sub_le hx.bounded2 hy.bounded2).1
  rw [Filtration2.integral_abs_sub_of_degree_eq mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.degree2.cast_nonneg (α := ℝ))]

end SupportReduction
end AuxiliaryTheory
