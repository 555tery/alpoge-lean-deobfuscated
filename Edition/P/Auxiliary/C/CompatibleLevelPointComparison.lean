/- Reading edition
Combines orthogonality, auxiliary independent processes, and logarithmic width chains to
bound squared distances between images of level points compatible modulo prime powers.
-/

module

public import P.Auxiliary.S.SingleLevelElementsAndShearBounds
public import P.Auxiliary.C.CongruenceDistanceBoundsForSmallFamilies
public import P.Auxiliary.A.AuxiliarySummandsInConeDistanceBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.OffsetChoice
open GrowthScale HeightModel AuxiliarySummandComparison

variable {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ] (o : Fin R.n)

def singleBlockWeights [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then levelWeight o t p.2 else 0

theorem K_single_block_eq_levelPoint [DecidableEq σ] {Z : σ → IntegerProcess} (h : StructuralData R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (singleBlockWeights o t α) = W.levelPoint o t (Z α) := W.combination_single_block h α (levelWeight o t)

theorem gram_levelPoints_eq_zero_of_ne {Z : σ → IntegerProcess} (h : StructuralData R Z) {α γ : σ} (hNonzero : α ≠ γ) (s t : ℝ≥0) :
    pairing2 (W.levelPoint o s (Z α)) (W.levelPoint o t (Z γ)) = 0 := by
  classical
  rw [← K_single_block_eq_levelPoint W o h, ← K_single_block_eq_levelPoint W o h, W.gram_combination_eq_sum h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [singleBlockWeights, hδ, hNonzero]
  · simp [singleBlockWeights, hδ]

theorem K_pair_eq_sum_levelPoints {X Y : IntegerProcess} (h : StructuralData R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => levelWeight o t p.2) = W.levelPoint o t X ⊞ W.levelPoint o t Y := W.combination_pair_eq_box h _

theorem levelPoint_sum_shear {X V : IntegerProcess} (h : StructuralData R ![X, V]) {z} (hs : R.BoxLaw (V + (1 : IntegerSequence) • X) z) (t : ℝ≥0) :
    (W.levelPoint o t (V + (1 : IntegerSequence) • X) ⊞ W.levelPoint o t V : W.X) = W.levelPoint o t X ⊞ W.levelPoint o t V := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : IntegerSequence) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  rw [← K_pair_eq_sum_levelPoints W o h, ← K_pair_eq_sum_levelPoints W o (graded_pair_add_smul h (β := 1) (exponential_bound_const 1) h1 hs), ← update_pair_linear_form]
  exact W.combination_update_elementary _ 0 1 1 1 _ zero_ne_one h.1 h.2 (exponential_bound_const 1) (exponential_bound_const 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem scale_constant_nonneg : 0 ≤ W.topGram := mul_nonneg R.n.cast_nonneg W.growth.le

variable {𝔭 : Place2} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : IntegerProcess} {hXAux levelProfile : ℕ → ℝ}

theorem sq_dist_auxiliary_sum_le (d : LinearComparisonData R 𝔭 r z X L Y hXAux levelProfile 1) (hWithinBounds3 : 𝔭.withinBounds R) (hc : W.DefectFreeFamilies 𝔭 𝔖)
    (hl : W.ForwardChain 𝔭 𝔖 r z) (hV : R.BoxLaw V (z 0)) (hi : R.ApproxIndependent V ![X, L, Y])
    (hcd : W.lexKey 𝔭 (W.levelPoint o r V) (W.levelPoint o r (V + (1 : IntegerSequence) • X)) = 0) :
    dist (W.ν 𝔭 (W.levelPoint o r X ⊞ W.levelPoint o r V)) (W.ν 𝔭 (W.levelPoint o r L ⊞ W.levelPoint o r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.topGram := by
  obtain ⟨hW, hi'⟩ := d.box_and_indep_add_smul hV hi
  have hsum := d.box_add_linear_form W hl hV hi
  have hLocAdd : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).pair2 (d.lowLiftSpec.1 () i)).comp fun c => c.1 + c.2
  have hAddSmulLaw : R.BoxLaw (V + (1 : IntegerSequence) • L) (z 0) := by
    rw [one_smul]
    exact box_of_approx_eq hsum hLocAdd (d.add_approx_linear_form V).symm
  have hGradedFamily4 : StructuralData R ![X, V] := .of_joint_box_law (box_family_pair_swap (box_pair_of_indep_family hV d.compare_of_coordinate_dependence hi 0 d.scaleSq))
  have fL : StructuralData R ![L, V] := .of_joint_box_law (box_family_pair_swap (box_pair_of_indep_family hV d.compare_of_coordinate_dependence hi 1 d.lowLiftSpec))
  have h5 := W.dist_proj_shear_indep_le (o := o) hWithinBounds3 hc hl hW d.loc2 (linear_form_error_isBigO_inv_J (hW.1 ()) d.compare_of_coordinate_dependence hi' 2) d.below
  have e : W.levelPoint o r (V + (1 : IntegerSequence) • X + (𝔭.convolveMatrix ^ r) • Y) = W.levelPoint o r (V + (1 : IntegerSequence) • L) := by
    rw [one_smul IntegerSequence L]
    exact W.combination_congr_of_equiv _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => hLocAdd) fun _ => (d.add_approx_linear_form V).symm
  rw [e] at h5
  have hNormBound := h5.trans (show 4 * ((o : ℕ) : ℝ) * √W.topGram ≤ 4 * R.n * √W.topGram by gcongr; exact o.2.le)
  have p₁ : pairing2 (W.levelPoint o r (V + (1 : IntegerSequence) • X)) (W.levelPoint o r V) = 0 :=
    gram_levelPoints_eq_zero_of_ne W o (graded_pair_add_smul hGradedFamily4 d.exp d.ne hW) zero_ne_one r r
  have p₂ : pairing2 (W.levelPoint o r (V + (1 : IntegerSequence) • L)) (W.levelPoint o r V) = 0 :=
    gram_levelPoints_eq_zero_of_ne W o (graded_pair_add_smul fL d.exp d.ne hAddSmulLaw) zero_ne_one r r
  have h4 := dist_sq_add_common_le W hWithinBounds3 (p₁.trans p₂.symm).le hNormBound
  rw [levelPoint_sum_shear W o hGradedFamily4 hW, levelPoint_sum_shear W o fL hAddSmulLaw, hcd] at h4
  have hn : norm2 (W.levelPoint o r V) ≤ r * √W.topGram := W.norm_singleLevel_le hV r
  have hz : √W.topGram ^ 2 = W.topGram := Real.sq_sqrt (scale_constant_nonneg W)
  refine h4.trans (le_trans (b := 8 * (4 * R.n * √W.topGram) * (r * √W.topGram) + 4 * (4 * R.n * √W.topGram) ^ 2 + 8 * 0)
    (by gcongr) (le_of_eq ?_))
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem dist_le_of_auxiliary_sum_bound2 (hWithinBounds3 : 𝔭.withinBounds R) (hc : W.DefectFreeFamilies 𝔭 𝔖) (hX : R.BoxLaw X hXAux) (hL : R.BoxLaw L levelProfile)
    (hX' : hXAux ∈ 𝔖) (hL' : levelProfile ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hWitness : R.AdmissibleLogWidth v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.BoxLaw V v → R.ApproxIndependent V ![X, L, Y] →
      dist (W.ν 𝔭 (W.levelPoint o t X ⊞ W.levelPoint o t V)) (W.ν 𝔭 (W.levelPoint o t L ⊞ W.levelPoint o t V)) ≤ e) :
    dist (W.ν 𝔭 (W.levelPoint o t X)) (W.ν 𝔭 (W.levelPoint o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.dist_map_le_of_orthogonal_shifts hWithinBounds3 _ _ e (t * √W.topGram) fun m => ?_
  obtain ⟨V, hV, hi, hVProp⟩ := exists_independent_box_extension l (w := fun _ : Fin m => v) fun _ => hWitness
  have hJointBoxXV : R.JointBoxLaw (Sum.elim (fun _ : Unit => X) V) _ := hVProp (fun _ _ x => x 0) _ hX
  have hJointBoxLV : R.JointBoxLaw (Sum.elim (fun _ : Unit => L) V) _ := hVProp (fun _ _ x => x 1) _ hL
  have hGradedFamily4 := StructuralData.of_joint_box_law hJointBoxXV
  have fL := StructuralData.of_joint_box_law hJointBoxLV
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, singleBlockWeights o t (.inl ()), singleBlockWeights o t (.inl ()),
    fun l => singleBlockWeights o t (.inr l), fun l => singleBlockWeights o t (.inr l), hGradedFamily4, fL,
    hc _ _ hJointBoxXV (by rintro (_ | _) <;> assumption), hc _ _ hJointBoxLV (by rintro (_ | _) <;> assumption),
    K_single_block_eq_levelPoint W o hGradedFamily4 t _, K_single_block_eq_levelPoint W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [K_single_block_eq_levelPoint W o hGradedFamily4, K_single_block_eq_levelPoint W o fL]
    rfl
  · rw [K_single_block_eq_levelPoint W o hGradedFamily4]
    exact W.norm_singleLevel_le (hV.coordinate2 k) t
  · simp only [K_single_block_eq_levelPoint W o hGradedFamily4]
    exact gram_levelPoints_eq_zero_of_ne W o hGradedFamily4 (Sum.inr_injective.ne hk) t t
  · rw [W.combination_add hGradedFamily4, W.combination_add fL, K_single_block_eq_levelPoint W o hGradedFamily4, K_single_block_eq_levelPoint W o hGradedFamily4, K_single_block_eq_levelPoint W o fL, K_single_block_eq_levelPoint W o fL]
    exact h (V k) (hV.coordinate2 k) (approx_indep_of_indepFun (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

theorem mem_of_tower_constants {z : ℕ → ℝ} (h : TowerConstants2 R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

theorem chain_property_of_growth_function {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg : W.Good 𝔖 P)
    {z} (hz : TowerConstants2 R 𝔖 z) (hs : R.AdmissibleLogWidth z) (r : ℕ) :
    W.ForwardChain (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * chainIndex R i := by
  refine ⟨fun α _ => ⟨hz _, scale_add_nat_mul_shift hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * chainIndex R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * chainIndex R i) := by
    filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 1] with i hIndexJ
    rw [← exp_scale_shift hIndexJ, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hPi hIndexJ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.mem_coefficient_window_iff hPi hIndexJ).2.2.2
  calc R.J i * ((Place2.fin P).convolveMatrix i : ℝ) = R.J i * P i := by simp [Place2.convolveMatrix]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ hIndexJ two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem eventually_exp_add_chain_index_ge (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * chainIndex R i) := by
  filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 1] with i hIndexJ
  rw [Real.exp_add, Real.exp_nat_mul, exp_scale_shift hIndexJ, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (one_le_scale_shift_factor hIndexJ) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hIndexJ two_ne_zero, one_le_initial_power hIndexJ]

theorem linear_comparison_of_compatible_order {P : ℕ → ℕ} {x} {X₂ : IntegerProcess} (h : R.BoxLaw X x) (h₂ : R.BoxLaw X₂ x)
    (hc : R.CompatibleOrder (fun i => P i ^ r) X X₂) :
    LinearComparisonData R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * chainIndex R i) X X₂ (differenceQuotient (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, loc_difference_quotient _ (h.1 ()) (h₂.1 ()), exponential_bound_const 1, Eventually.of_forall fun _ => one_ne_zero, ?_,
    difference_quotient_imported_below _ h h₂ ?_, ?_⟩
  · have e : (Place2.fin P).convolveMatrix ^ r = constantLift fun i => P i ^ r := funext fun i => by simp [Place2.convolveMatrix]
    rw [one_smul, e]
    exact approx_eq_add_mul_quotient hc
  · filter_upwards [eventually_exp_add_chain_index_ge (R := R) x (k := r + 1 - r) (by omega), ModularEquidistribution.eventually_J_pos] with i hi hIndexJ
    rw [le_div_iff₀ hIndexJ]
    linarith
  · filter_upwards [eventually_exp_add_chain_index_ge (R := R) x (k := r + 1 - 0) (by omega), ModularEquidistribution.eventually_J_pos] with i hi hIndexJ
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    linarith [mul_pos hIndexJ (Real.exp_pos (x i))]

theorem sq_dist_levelPoints_le_of_compatible {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg : W.Good 𝔖 P) {x}
    (hx : TowerConstants2 R 𝔖 x) {X₂ : IntegerProcess} (h : R.BoxLaw X x) (h₂ : R.BoxLaw X₂ x) (r : ℕ)
    (hc : R.CompatibleOrder (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.levelPoint o r X)) (W.ν (.fin P) (W.levelPoint o r X₂)) ^ 2 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.topGram := by
  have hl := chain_property_of_growth_function W hP hg hx (h.2.1 ()) r
  have d := linear_comparison_of_compatible_order h h₂ hc
  have top := hl.1 0 r.zero_le
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.topGram := by
    have := scale_constant_nonneg W
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (dist_le_of_auxiliary_sum_bound2 W o (withinBounds_fin_of_eventually hP) hg.1 h h₂ (mem_of_tower_constants hx) (mem_of_tower_constants hx)
    d.loc2 top.2 top.1 r fun V hV hi => Real.le_sqrt_of_sq_le ?_)
  refine sq_dist_auxiliary_sum_le W o d (withinBounds_fin_of_eventually hP) hg.1 hl hV hi ?_
  have hRel : R.JointBoxLaw ![V, X] _ := box_pair_of_indep_family hV d.compare_of_coordinate_dependence hi 0 h
  have hPair : StructuralData R ![V + (1 : IntegerSequence) • X, V] :=
    graded_pair_add_smul (.of_joint_box_law (box_family_pair_swap hRel)) d.exp d.ne (d.box_and_indep_add_smul hV hi).1
  rw [one_smul] at hPair ⊢
  have clean : W.DefectVanishesOn (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ hRel (Fin.forall_fin_two.2 ⟨top.1, mem_of_tower_constants hx⟩) (by simpa using d.hundred_le_lam)
  exact clean _ (W.singleLevel_mem_range hPair r 0) _ (W.singleLevel_mem_range hPair r 1)

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.OffsetChoice
