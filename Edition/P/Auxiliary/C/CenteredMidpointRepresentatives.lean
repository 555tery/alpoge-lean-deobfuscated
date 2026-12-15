/- Reading edition
Defines approximation by filtrations of controlled range, proves uniqueness of represented
points, and establishes representation and height bounds for centered middle intervals.
-/

module

public import P.Auxiliary.M.MidShiftSplitOfIntegerFiltrations
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.ConeNormalizationGrowthEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
open MetricCone Filtration2 FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def Preliminaries3 (S : FinitePlace2 R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.SupportedIn (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem bounded_range_of_degree_compatible (h : S.DegreeCompatible y x.1) : Preliminaries3 S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.uniform_approx_and_limit_eq_copy.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.eventually_one_le_lam] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.rescaleFiltration y i).truncate2 c, mul_comm (c : ℝ) _ ▸ (truncate_supportedIn _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [MetricCone.dist_smul_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem exists_point_of_approx (h : S.IsAdmissibleExtension y) (ht : Preliminaries3 S y) : ∃ x : S.X, S.DegreeCompatible y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.DegreeCompatible y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine IsAdmissibleExtension.exists_measurable_rep h ⟨1 + c, hc.mono fun i ⟨v, hWitness, controlled_approx_of_same_point⟩ => ?_⟩
    have short := hWitness.norm_le_of_boundedBy (by positivity) (FiltrationApproximation.mass_eq_one S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add controlled_approx_of_same_point short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.pairModel_property fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, hWitness, controlled_approx_of_same_point⟩ => (dist_truncate_le_two_mul2 hWitness _).trans (by linarith)⟩

theorem degree_compatible_unique (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)

theorem tendsto_centered_dist_smul (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).center2 (t • (y' i).center2) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, controlled_approx_of_same_point, -⟩ := h'.smul t
  have err := (h.tendsto_scaled_norm.2.2.add (h'.tendsto_scaled_norm.2.2.const_mul (t : ℝ))).add
    (FiltrationApproximation.tendsto_div_lambda_of_bounded S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.tendsto_dist_ultraproduct rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).center2), controlled_approx_of_same_point i, MetricCone.dist_smul_smul t (y' i) (y' i).center2]

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem interval_length_isBigO (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (FiltrationApproximation.lambda_isBigO_J_tenth S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi

private theorem degree_is_big_o_of_le (h : S.IsAdmissibleExtension y) (fin : ∀ i, S.A.isFiniteBasic (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.D_nonneg (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height

private theorem centeredMid_mean_isLittleO (y : ℕ → S.A.M.F) :
    (fun i => (centeredMid (a i) (k i) (y i)).mean2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  FiltrationApproximation.isLittleO_lambda_of_div_tendsto S (FiltrationApproximation.tendsto_div_lambda_of_bounded S (.of_forall fun _ => abs_firstMoment_centeredMid_le_one _ _ _ (FiltrationApproximation.mass_eq_one S.A)))

theorem exists_centeredMid_representative (h : S.IsAdmissibleExtension y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ originalWittFamily : S.X, S.DegreeCompatible (fun i => centeredMid (a i) (k i) (y i)) originalWittFamily.1 := by
  obtain ⟨ρ, component2, -⟩ := h.range
  have fin := fun i => isFiniteBasic_centeredMid (a i) (k i) (h.fin i)
  refine exists_point_of_approx ⟨fin, ⟨_, fun i => isIntegerStep_centeredMid _ _ (FiltrationApproximation.mass_eq_one S.A) (component2 i), interval_length_isBigO hk⟩,
    centeredMid_mean_isLittleO y, degree_is_big_o_of_le h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (centeredMid_bounded _ (k i) _ (FiltrationApproximation.mass_eq_one S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [degree_split_additive (a i) (k i) (component2 i), S.d.D_nonneg (isFiniteBasic_shiftedOuter (a i) (k i) (h.fin i))]

theorem exists_remainder_representative (h : S.DegreeCompatible y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ remainder5 : S.X, S.DegreeCompatible (fun i => shiftedOuter (a i) (k i) (y i)) remainder5.1 := by
  obtain ⟨ρ, component2, hρ⟩ := h.1.range
  have fin := fun i => isFiniteBasic_shiftedOuter (a i) (k i) (h.1.fin i)
  refine exists_point_of_approx ⟨fin, ⟨_, fun i => isIntegerStep_shiftedOuter _ _ (FiltrationApproximation.mass_eq_one S.A) (component2 i), ?_⟩, ?_,
    degree_is_big_o_of_le h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (interval_length_isBigO hk)
  · refine (h.1.mean.sub (centeredMid_mean_isLittleO (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← degree_box, outer_box_centered_eq]
  · linarith [degree_split_additive (a i) (k i) (component2 i), S.d.D_nonneg (isFiniteBasic_centeredMid (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := bounded_range_of_degree_compatible h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, hWitness, controlled_approx_of_same_point⟩ hi
    obtain ⟨w, hw, hApproxBound2⟩ := exists_bounded_near_shiftedOuter (a i) (k i) (y i) (FiltrationApproximation.mass_eq_one S.A) hWitness
    exact ⟨w, hw.mono (by push_cast; linarith), hApproxBound2.trans controlled_approx_of_same_point⟩

theorem centeredMid_height_le_basePairing (h : S.DegreeCompatible y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ originalWittFamily : S.X, S.DegreeCompatible (fun i => centeredMid (a i) (k i) (y i)) originalWittFamily.1 ∧ ∀ z, S.exists_geometric_base_change.Top (P₀ R) z → S.basePairing x z = S.D x →
      S.ht (fun i => centeredMid (a i) (k i) (y i)) ≤ S.basePairing originalWittFamily z := by
  obtain ⟨originalWittFamily, hm⟩ := exists_centeredMid_representative (a := a) h.1 hk
  obtain ⟨remainder5, hr⟩ := exists_remainder_representative (a := a) h hk
  refine ⟨originalWittFamily, hm, fun z top hConv2 => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), StepsComparable (shiftedOuter (a i) (k i) (y i)) (centeredMid (a i) (k i) (y i)) :=
    .of_forall fun i => outer_centered_comparable _ _ _
  have importedMixedShimuraHeightsProof := hr.height_box_eq_add_of_comparable hm chain
  have sum := (hr.box hm).1
  simp only [outer_box_centered_eq] at importedMixedShimuraHeightsProof sum
  obtain rfl : x = remainder5 ⊞ originalWittFamily := degree_compatible_unique h sum
  have combined_hypotheses : S.basePairing remainder5 z ≤ S.D remainder5 := top remainder5
  linarith [hr.basePairing_box_add_of_comparable hm chain z, S.D_le_ht hr, show S.ht (fun i => y i) = S.ht y from rfl]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
