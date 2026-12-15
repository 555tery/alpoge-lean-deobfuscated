/- Reading edition
Combines filtration splitting, Gaussian coordinate laws, and Gram matrix calculations to
construct a geometric point satisfying an exponential bound on intersection dimensions.
-/

module

public import P.CoordinateModels.S.ShearedFrameFiltrations
import P.CoordinateModels.G.GaussianResidualAndTailBounds
import P.CoordinateModels.S.ShearedLineBlockDecomposition
import P.CoordinateModels.F.FrameCoordinateGramFormula
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}

private theorem cell_split_step_of_opposite {Ω L : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : MeasureLattice Ω L) {x x' : Filtration2 L}
    (o : Filtration2.IsOpposite x x') (h : ∀ F, MeasurableSet F → Filtration2.IsCellSplit x x' (C.cell F)) (c : ℝ) : C.IsCellSplit (x.step c) := by
  refine (C.isCellSplit_iff _).2 fun f => ((C.filtration_neg_pair f).compatible_iff_inner_add_eq_zero x).2 ?_ c
  have eval_pairing_cancels : ∀ g, pairing2 x (C.level2 g) + pairing2 x' (C.level2 g) = 0 := fun g => by
    rw [inner_comm x, inner_comm x']
    exact (o.compatible_iff_inner_add_eq_zero _).1 fun a => h _ ((Lp.aestronglyMeasurable g).measurable_mk measurableSet_Ici)
  linarith [eval_pairing_cancels f, eval_pairing_cancels (-f), (C.filtration_neg_pair f).inner_add_inner_nonpos x, (C.filtration_neg_pair f).inner_add_inner_nonpos x']

namespace GaussianFiltrationData
open FrameEstimates
variable (d : GaussianFiltrationData ζ κ j E)

private theorem transfer_first_line_eq_zeta (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0) i)) = ζ E (levelWeight2 n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [linePoint_zero, (d.b.X β).additionLawsExistIff.bot, levelWeight_zero, zeta_zero h d.exists_uniform_multiplier_of_lifts, mapFilt, FiniteRankModel.isoTransfer_zero]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [zeta_levelWeight_succ h d.exists_uniform_multiplier_of_lifts _ ⟨i, lt⟩, reduce2] using d.b.shiftValue β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem transfer_second_line_eq_zeta (β : σ) {i : ℕ} (hi : i ≤ j β) :
    mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 1) (i + 1))) = ζ E (levelWeight2 n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.unitValue β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans (zeta_levelWeight_succ h d.exists_uniform_multiplier_of_lifts (β, true) ⟨i, _⟩).symm

private theorem translated_up_eq_transfer_line (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.shearedGrading β z).up = mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0 + z • basisVector 1) (j β + 1))) :=
  congrArg (mapFilt (d.b.size2 β)) ((d.b.X β).slope_grading_up z)

private theorem zero_up_eq_transfer_first_line (β : σ) : (d.shearedGrading β 0).up = mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0) (j β + 1))) := by
  rw [translated_up_eq_transfer_line, _root_.zero_smul, add_zero]

private def pairedGrading : σ × Bool → GradingRep W.M
  | (β, false) => d.shearedGrading β 0
  | (β, true) => d.secondGrading β

private theorem coordinate_up_eq_zeta : ∀ q, (d.pairedGrading q).up = ζ E (levelWeight2 n q (j q.1 + 1))
  | (β, false) => (d.zero_up_eq_transfer_first_line β).trans (d.transfer_first_line_eq_zeta β le_rfl)
  | (β, true) => d.transfer_second_line_eq_zeta β le_rfl

private def flattenedMeasureLattice : MeasureLattice (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.comap2 (flat σ) (flat σ).measurable

private theorem exists_lp_coordinate_of_cells : ∃ f : σ × Bool → Lp ℝ 2 d.flattenedMeasureLattice.ν,
    (∀ q, f q =ᵐ[d.flattenedMeasureLattice.ν] fun x => x q) ∧ ∀ q, d.flattenedMeasureLattice.level2 (f q) = ζ E (levelWeight2 n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.flattenedMeasureLattice.cell {x | a ≤ x q} = (d.pairedGrading q).up.step a ∧ d.flattenedMeasureLattice.cell {x | a ≤ -x q} = (d.pairedGrading q).down2.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.roundedOppositePair_C.cell_up_fst β a, d.roundedOppositePair_C.cell_down_fst β a⟩
    · exact ⟨d.roundedOppositePair_C.cell_up_snd β a, d.roundedOppositePair_C.cellStep β a⟩
  choose f hf level2 _ using Filtration2.exists_lp_coordinate_of_cells d.flattenedMeasureLattice cells
  exact ⟨f, hf, fun q => (level2 q).trans (d.coordinate_up_eq_zeta q)⟩

include d in
private theorem matched_generated_coord_combination (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    MatchedGenerated (b • ζ E w ⊞₂ coneSum Finset.univ fun q => a q • ζ E (levelWeight2 n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.exists_uniform_multiplier_of_lifts, ← zeta_finset_sum h d.exists_uniform_multiplier_of_lifts, ← h.add E _ _ d.exists_uniform_multiplier_of_lifts]
  exact d.ex.normal E _ d.exists_uniform_multiplier_of_lifts

include d in
private theorem gram_coordinate_filtrations (q q' : σ × Bool) : pairing2 (ζ E (levelWeight2 n q (j q.1 + 1))) (ζ E (levelWeight2 n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private theorem flat_measure_eq_gaussian_product : d.flattenedMeasureLattice.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, level2⟩ := d.exists_lp_coordinate_of_cells
  rw [law_eq_pi_gaussian d.flattenedMeasureLattice hf level2 (fun a => by simpa using d.matched_generated_coord_combination 0 a 0) fun q q' ne => by simp [d.gram_coordinate_filtrations, ne]]
  simp only [← inner_self, d.gram_coordinate_filtrations, ite_true]

theorem extendedGroupLaw : d.C.ν = coordinateFamily j κ := (flat σ).map_measurableEquiv_injective (d.flat_measure_eq_gaussian_product.trans (map_flat_eq_pi_gaussianReal j κ).symm)

private theorem single_shift_eq_translated_up (β : σ) : shearedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0 = (d.shearedGrading β (p ^ j β)).up := by
  rw [d.shearedFiltration_single_left, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]

theorem shifted_step_split_sum_cell (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (shearedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (shearedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (lowerUnit ⁻¹' F) ⊔
        (shearedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (lowerUnit ⁻¹' F)ᶜ := by
  rw [d.single_shift_eq_translated_up]
  exact cell_split_step_of_opposite (d.C.comap2 lowerUnit measurable_coordSum) (d.shearedGrading β _).of_equiv2 (fun _ => d.sheared_split_coord_sum_cell β _) c F hF
def mixedFiltration (β : σ) : W.M.F := mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0) (j β)) ⊞₂ (d.b.X β).ζ (linearCombo (basisVector 1) 1))
private theorem mixedFiltration_eq_transfer (β : σ) : d.mixedFiltration β = mapFilt (d.b.size2 β) ((d.b.X β).ζ (splitBlock p (j β))) :=
  congrArg (mapFilt (d.b.size2 β)) (zeta_split_block_eq_sum (d.b.X β).additionLawsExistIff.toIsModularEmbedding)
theorem zero_add_shift_eq_mixed_add_zero (β : σ) : (d.shearedGrading β 0).up ⊞₂ (d.shearedGrading β (p ^ j β)).up = d.mixedFiltration β ⊞₂ (d.shearedGrading β 0).up := by
  rw [zero_up_eq_transfer_first_line, translated_up_eq_transfer_line, mixedFiltration_eq_transfer, ← FiniteRankModel.isoTransfer_add, ← FiniteRankModel.isoTransfer_add, zeta_sheared_pair_eq (d.b.X β).additionLawsExistIff.toIsModularEmbedding]

private theorem coordinate_pair_cancels_mixed (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    Filtration2.CancelsOnSteps (mapFilt (d.b.size2 β') ((d.b.X β').ζ (linearCombo (basisVector l) (j β' + 1)))) (mapFilt (d.b.size2 β') ((d.b.X β').ζ (hyp 1 l)))
      (d.mixedFiltration β) := by
  have of_equiv2 : Filtration2.IsOpposite ((d.b.X β').ζ (linearCombo (basisVector l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    (d.b.X β').additionLawsExistIff.toIsModularEmbedding.of_equiv2 (.inl (linePoint_fg _ _)) (.inr (cofinite_hyp 1 l)) (linePoint_full (basisVector l : LevelVector p (j β')) ▸ isCompl_span_hyp 1 l)
  rw [mixedFiltration_eq_transfer]
  rcases eq_or_ne β β' with rfl | ne
  · exact mapFiltration_cancelsOnSteps_iff _ _ of_equiv2 (line_cancels_on_steps (d.b.X β).additionLawsExistIff.toIsModularEmbedding hl)
  · rw [(isoTransfer_equiv _ _ of_equiv2).compatible_iff_inner_add_eq_zero, d.b.trace_zero_on_real_span _ _ _ _ ne (.inl split_block_fg) (.inl (linePoint_fg _ _)),
      d.b.trace_zero_on_real_span _ _ _ _ ne (.inl split_block_fg) (.inr (cofinite_hyp 1 l)), add_zero]

theorem mixed_step_cell_split (β : σ) (a : ℝ) : d.C.IsCellSplit ((d.mixedFiltration β).step a) :=
  d.roundedOppositePair_C.eval_pairing_cancels _ fun β' => ⟨by
    rw [GradingRep.IsCellSplit, zero_up_eq_transfer_first_line]
    exact d.coordinate_pair_cancels_mixed β β' (.inl rfl) a, d.coordinate_pair_cancels_mixed β β' (.inr rfl) a⟩

private def combinedWeight (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  levelWeight2 n (β, false) (j β) + levelWeight2 n (β, true) 1 + levelWeight2 n (β, false) (j β + 1)

private theorem mixed_add_zero_eq_zeta (β : σ) : d.mixedFiltration β ⊞₂ (d.shearedGrading β 0).up = ζ E (combinedWeight n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [mixedFiltration, mapFilt, FiniteRankModel.isoTransfer_add, combinedWeight, h.add E _ _ d.exists_uniform_multiplier_of_lifts, h.add E _ _ d.exists_uniform_multiplier_of_lifts, ← d.transfer_first_line_eq_zeta β (j β).le_succ,
    ← d.transfer_second_line_eq_zeta β (Nat.zero_le _), ← d.transfer_first_line_eq_zeta β le_rfl, zero_up_eq_transfer_first_line]

private theorem step_is_cell_split (β : σ) (a : ℝ) : d.flattenedMeasureLattice.IsCellSplit ((ζ E (combinedWeight n j β)).step a) := fun F hF => by
  obtain ⟨f, -, level2⟩ := d.exists_lp_coordinate_of_cells
  rw [← d.mixed_add_zero_eq_zeta, show (d.shearedGrading β 0).up = _ from d.coordinate_up_eq_zeta (β, false), ← level2]
  exact (d.flattenedMeasureLattice.add_assoc_split (fun b G hG => d.mixed_step_cell_split β b _ ((flat σ).measurable hG)) _ 0).2 a F hF

private def regressionCoeffs (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem regressionCoeffs_dot (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, regressionCoeffs j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [regressionCoeffs, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem gram_prefix_combinedWeight (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) : pairing2 (ζ E (levelWeight2 n q i)) (ζ E (combinedWeight n j β)) =
    (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) + (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [combinedWeight, gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts, gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts, gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ hi (d.lt β).le,
    gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ hi (d.lt β)]

include d in
private theorem gram_coord_eq_regression_mul_var (β : σ) (q : σ × Bool) :
    pairing2 (ζ E (levelWeight2 n q (j q.1 + 1))) (ζ E (combinedWeight n j β)) = regressionCoeffs j β q * ((j q.1 + 1) * κ) := by
  rw [d.gram_prefix_combinedWeight β q (d.lt _), regressionCoeffs, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem combinedWeight_norm_sq (β : σ) : norm2 (ζ E (combinedWeight n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← inner_self]
  nth_rw 2 [combinedWeight]
  rw [gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts, gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts]
  simp only [inner_comm (ζ E (combinedWeight n j β))]
  rw [d.gram_prefix_combinedWeight β _ (d.lt β).le, d.gram_prefix_combinedWeight β _ ((Nat.zero_le _).trans_lt (d.lt β)), d.gram_prefix_combinedWeight β _ (d.lt β)]
  simp
  ring

private theorem regression_variance_sum (β : σ) :
    ∑ q, regressionCoeffs j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, regressionCoeffs_dot]
  simp [regressionCoeffs]
  field_simp
  ring

theorem meet2 (β : σ) (A : Set (logT σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    size2 (d.C.cell A ⊓ (shearedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, level2⟩ := d.exists_lp_coordinate_of_cells
  obtain ⟨μ, _, fst, snd, law⟩ := exists_joint_gaussian d.flattenedMeasureLattice hf level2 (d.step_is_cell_split β) (d.matched_generated_coord_combination _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have hRatioBounds : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have inside : d.C.cell A ⊓ (d.shearedGrading β (p ^ j β)).up.step a' ≤ d.C.cell A ⊓ (ζ E (combinedWeight n j β)).step (a + a') := by
    have low : d.C.cell A ≤ (d.shearedGrading β 0).up.step a := by
      rw [← d.roundedOppositePair_C.cell_up_fst]
      exact d.C.cell_mono_ae hA (measurableSet_le measurable_const (by fun_prop)) (.of_forall fun ω hω => (h ω hω).1)
    rw [← d.mixed_add_zero_eq_zeta, ← d.zero_add_shift_eq_mixed_add_zero]
    exact le_inf inf_le_left ((inf_le_inf_right _ low).trans (Filtration2.inf_step_le_box_step_add _ _ a a'))
  have tail := gaussian_prod_Ici_le μ (v := fun q => (j q.1 + 1) * κ) (r := regressionCoeffs j β) (N := (4 * j β + 2) * κ) (w := 2 * κ)
    (fun q => by positivity) (by rw [regression_variance_sum]; nlinarith [hRatioBounds.1]) (by positivity)
    (by rw [regression_variance_sum]; nlinarith [hRatioBounds.2])
    (fun c b => by simpa only [d.gram_coordinate_filtrations, d.gram_coord_eq_regression_mul_var, d.combinedWeight_norm_sq, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← pow_two] using law c b)
    hA' hs (a := a + a') fun x hx => by rw [regressionCoeffs_dot]; exact (h _ hx).2
  rw [snd _ _ hA', fst, show d.flattenedMeasureLattice.ν = d.C.ν.map (flat σ) from rfl, map_measureReal_apply (flat σ).measurable hA',
    show d.flattenedMeasureLattice.cell _ = d.C.cell (flat σ ⁻¹' _) from rfl, back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [d.single_shift_eq_translated_up]
  exact (ValuedLattice.val_mono inside).trans tail
def interp : GeometricPoint2 p W.M j κ where
  C := d.C
  law := d.extendedGroupLaw
  Y z s t := (shearedFiltration ζ j E z s t).step
  zero_eq_cell := d.zero_shear_step_eq_cell
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.perm_apply_eq_of_fixes_torsion z h)
  move := d.move
  shifted_step_split_sum_cell := d.shifted_step_split_sum_cell
  meet := d.meet2
end GaussianFiltrationData

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
