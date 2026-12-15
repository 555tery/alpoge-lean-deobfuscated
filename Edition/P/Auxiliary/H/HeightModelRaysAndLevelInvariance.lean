/- Reading edition
Derives distance identities when defects vanish, identifies top points from budget
weights, and proves finite and infinite place invariance under suitable process
perturbations.
-/

module

public import P.Auxiliary.B.BlockGramHeightDomination
import P.Auxiliary.L.LogWidthChainsAndSmallPerturbations

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ] {𝔭 : Place2}

theorem Top.model_integral_le_pow {W : HeightModel R} (hWithinBounds3 : 𝔭.withinBounds R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ pairing2 w Θ) (x : W.X) : W.busemannSlope 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + pairing2 x Θ := by
  have upper : ∀ y, W.busemannSlope 𝔭 y (W.ν 𝔭 (w ⊞ Θ)) - W.D y ≤ norm2 y * norm2 Θ := fun y => by
    have controlled_approx_of_same_point : dist (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w) ≤ norm2 Θ := by
      rw [dist_comm]
      exact (W.dist_le3 𝔭 _ _ hWithinBounds3).trans (GramCone.dist_self_box_le_norm w Θ)
    linarith [W.pairing_sub_le_norm_mul_dist hWithinBounds3 y (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left controlled_approx_of_same_point (dist_nonneg : 0 ≤ norm2 y)]
  have lower : norm2 Θ ^ 2 ≤ W.busemannSlope 𝔭 Θ (W.ν 𝔭 (w ⊞ Θ)) := by
    linarith [GramCone.norm_sq_eq_weighted_step_sum Θ, GramCone.gramBoxSuperadditive Θ w Θ, W.gramLe 𝔭 Θ (w ⊞ Θ) hWithinBounds3, GramCone.inner_comm w Θ]
  refine BlockLocalApproximation.le_of_forall_small_nnreal_error (norm2 x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 (w ⊞ Θ)) Θ (ς • x) (fun _ => hWithinBounds3) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.D_smul_translate, W.busemann_smul_shift 𝔭 ς x _ hWithinBounds3] at col
  have box : norm2 (Θ ⊞ ς • x) ^ 2 = norm2 Θ ^ 2 + ς ^ 2 * norm2 x ^ 2 + 2 * (ς * pairing2 x Θ) := by
    rw [GramCone.norm_sq_eq_weighted_step_sum, GramCone.gram_box_self, ← GramCone.norm_sq_eq_weighted_step_sum, ← GramCone.norm_sq_eq_weighted_step_sum, GramCone.normOf_smul, GramCone.gram_smul_right,
      mul_pow, GramCone.inner_comm]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper (Θ ⊞ ς • x), sq_nonneg (norm2 (Θ ⊞ ς • x) - norm2 Θ)]

private theorem dist_along_ray_of_defect_vanishes (hWithinBounds3 : 𝔭.withinBounds R) {Z : σ → IntegerProcess} (h : StructuralData R Z) (hc : W.DefectVanishesOn 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * norm2 (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * norm2 (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.dist_proj_eq_of_flat hWithinBounds3 hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, GramCone.norm_sq_eq_weighted_step_sum, W.dist_combination_sq_eq_sum h, W.gram_combination_eq_sum h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ray_compatible_of_defect_vanishes (hWithinBounds3 : 𝔭.withinBounds R) {Z : σ → IntegerProcess} (h : StructuralData R Z) (hc : W.DefectVanishesOn 𝔭 (Set.range (W.K Z))) (a b) :
    W.PairingBoxLowerBound 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine BlockLocalApproximation.le_of_forall_small_nnreal_error (W.busemannSlope 𝔭 x (W.ν 𝔭 (W.K Z a)) - pairing2 x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have proveFueterPolyaFromIntegerStatement := W.dist_along_ray_of_defect_vanishes hWithinBounds3 h hc a b (zero_le (a := ε⁻¹))
  have first := W.dist_along_ray_of_defect_vanishes hWithinBounds3 h hc a b zero_le_one
  have second := W.dist_along_ray_of_defect_vanishes hWithinBounds3 h hc a b ((one_le_inv₀ pos).2 le)
  have interp := CompleteCATZeroSpace.eq_geodesic_of_dist_le mem (first.trans (by rw [proveFueterPolyaFromIntegerStatement]; push_cast; field_simp; ring)).le
    (second.trans (by rw [proveFueterPolyaFromIntegerStatement]; push_cast; field_simp; ring)).le
  have hEstimate25 := W.busemann_regular 𝔭 x hWithinBounds3 (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← interp, zero_smul, add_zero, one_smul, W.combination_add h a b] at hEstimate25
  have eventually_low_gap_top : pairing2 x (W.K Z a) + (ε : ℝ)⁻¹ * pairing2 x (W.K Z b) ≤ W.busemannSlope 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.gramLe 𝔭 x _ hWithinBounds3)
    rw [W.combination_add h, W.combination_smul h, ← NNReal.coe_inv, ← GramCone.gram_smul_right]
    exact GramCone.gramBoxSuperadditive _ _ _
  have hApprox8 := mul_le_mul_of_nonneg_left eventually_low_gap_top ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at hApprox8
  linarith

end HeightModel

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c) {σ : Type} [Fintype σ] {𝔭 : Place2}

theorem degree_eq_gram_blockLevelWeights (hn : 0 < R.n) {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.budget (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = pairing2 (W.K Z w) (W.K Z (blockLevelWeights o t)) := by
  rw [W.height_combination_eq_sum hn h, W.toHeightModel.gram_combination_eq_sum (.of_joint_box_law h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mass2, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [blockLevelWeights, levelWeight, hj']) (by simp)]
  simp only [blockLevelWeights, levelWeight, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]

theorem top_of_blockLevelWeights (hn : 0 < R.n) (hWithinBounds3 : 𝔭.withinBounds R) (hd : 𝔭.depth R = 1) {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.budget (z α)) :
    W.toHeightModel.Top 𝔭 (W.K Z (blockLevelWeights o t)) := by
  intro x
  have height := W.degree_eq_gram_blockLevelWeights hn h o (fun α => (ht α).2) (w := blockLevelWeights o t) fun α j hj => by simp [blockLevelWeights, levelWeight, hj.ne']
  set w := W.K Z (blockLevelWeights o t) with hw
  have sectionMassDefect : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - pairing2 x w) := fun ς => by
    have low := W.block_gram_le_height h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have add := GramCone.gramBoxSuperadditive w w (ς • x)
    rw [GramCone.gram_smul_right, GramCone.inner_comm w x, GramCone.inner_comm w (w ⊞ ς • x)] at add
    rw [W.D_smul_translate, height]
    linarith
  have bound := W.toHeightModel.sum_depth_defect_le (fun _ : Unit => 𝔭) (fun _ => hWithinBounds3) Subsingleton.pairwise w x _
    (Eventually.of_forall sectionMassDefect) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, HeightModel.lexKey, GramCone.inner_comm w x] at bound
  linarith

private theorem dist_levelPoint_prime_power_add_le (hn : 0 < R.n) (hWithinBounds3 : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : IntegerProcess} {z}
    (hDataZ : R.BoxLaw Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.budget z) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.Small2 Y) :
    dist (W.ν 𝔭 (W.toHeightModel.levelPoint o ρ Z)) (W.ν 𝔭 (W.toHeightModel.levelPoint o ρ (Z + (𝔭.convolveMatrix ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toHeightModel.topGram :=
  W.toHeightModel.dist_proj_shear_indep_le hWithinBounds3 (W.flat_univ_of_depth_pos hn hWithinBounds3 hd) (BlockLocalApproximation.scaledLevelSum W hn hWithinBounds3 hd (hDataZ.2.1 ()) hρ) (BlockLocalApproximation.chainIndex_zero.symm ▸ hDataZ) hY hi
    (BlockLocalApproximation.small_below_exp_div_J hb (BlockLocalApproximation.tendsto_scale_shift_div_J hWithinBounds3 (hDataZ.2.1 ()) ρ) (by linarith))

private theorem dist_scaled_levelPoint_inf_add_le (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (Place2.inf u).withinBounds R) {r : ℝ≥0}
    (hd : r * (Place2.inf u).depth R = 1) (o : Fin R.n) {Z Y : IntegerProcess} {z} (hDataZ : R.BoxLaw Z z)
    (hZ' : R.BoxLaw (Z + Y) z) {t : ℝ≥0} (hBudget7 : t ≤ R.budget z) (hTwoLeRT : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.Small2 Y) :
    dist (W.ν (.inf u) (r • W.toHeightModel.levelPoint o t (Z + Y))) (W.ν (.inf u) (r • W.toHeightModel.levelPoint o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toHeightModel.topGram := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast hTwoLeRT))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (Place2.inf u).depth R < R.budget z := by
    calc (ρ + 1) * (Place2.inf u).depth R < r * t * (Place2.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.budget z := hBudget7
  have step := W.dist_levelPoint_prime_power_add_le hn hu pos o hDataZ depth hY hi hb
  rw [Place2.convolveMatrix, one_pow, one_smul] at step
  have controlled_approx_of_same_point : ∀ {X}, R.BoxLaw X z → dist (W.ν (.inf u) (r • W.toHeightModel.levelPoint o t X))
      (W.ν (.inf u) (W.toHeightModel.levelPoint o ρ X)) ≤ 3 * √W.toHeightModel.topGram := fun {X} hX => by
    refine (W.dist_le3 _ _ _ hu).trans ?_
    rw [← W.toHeightModel.singleLevel_mul hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.toHeightModel.singleLevel_mul hX,
      W.toHeightModel.singleLevel_mul hX ρ, GramCone.dist_smul_same]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.toHeightModel.norm_singleLevel_le hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.toHeightModel.levelPoint o t (Z + Y)))
    (W.ν (.inf u) (r • W.toHeightModel.levelPoint o t Z)) (W.ν (.inf u) (W.toHeightModel.levelPoint o ρ (Z + Y)))
    (W.ν (.inf u) (W.toHeightModel.levelPoint o ρ Z))
  rw [dist_comm] at step
  linarith [controlled_approx_of_same_point hDataZ, controlled_approx_of_same_point hZ']

theorem nu_inf_levelPoint_add_eq (hn : 0 < R.n) (hs : W.toHeightModel.InfiniteDepthScaling) {u : ℕ → ℕ} (hu : (Place2.inf u).withinBounds R)
    (hd : (Place2.inf u).depth R = 1) (o : Fin R.n) {Z Y : IntegerProcess} {z} (hDataZ : R.BoxLaw Z z) {t : ℝ≥0} (ht : 0 < t)
    (hBudget7 : t ≤ R.budget z) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.Small2 Y) :
    W.ν (.inf u) (W.toHeightModel.levelPoint o t (Z + Y)) = W.ν (.inf u) (W.toHeightModel.levelPoint o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := BlockLocalApproximation.boxLaw_add_small hDataZ (ht'.trans_le hBudget7) hY hi hb
  have norm : norm2 (W.toHeightModel.levelPoint o t (Z + Y)) = norm2 (W.toHeightModel.levelPoint o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.toHeightModel.norm_singleLevel_sq hZ', W.toHeightModel.norm_singleLevel_sq hDataZ]
  refine W.toHeightModel.proj_eq_of_pairing_ge hu norm ?_
  rw [← norm]
  set x := W.toHeightModel.levelPoint o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.toHeightModel.topGram with hC
  refine BlockLocalApproximation.le_of_forall_small_nnreal_error (t / 2 * (norm2 x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, hWitness, coordWeight⟩ := BlockLocalApproximation.exists_inf_depth_eq (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (Place2.inf v).depth R = 1 := by
    rw [coordWeight, hr]
    push_cast
    field_simp
  have exists_cubic_dominant : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have controlled_approx_of_same_point := W.dist_scaled_levelPoint_inf_add_le hn hWitness inv o hDataZ hZ' hBudget7 exists_cubic_dominant hY hi hb
  have profile_le_add_abs := W.toHeightModel.pairing_sub_le_norm_mul_dist hWitness x (W.ν _ (r • x)) (W.ν _ (r • W.toHeightModel.levelPoint o t Z))
  rw [W.toHeightModel.pairing_proj_smul_self hWitness] at profile_le_add_abs
  have low : r * norm2 x ^ 2 - norm2 x * C ≤ W.busemannSlope _ x (W.ν (.inf v) (r • W.toHeightModel.levelPoint o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left controlled_approx_of_same_point (dist_nonneg : 0 ≤ norm2 x)]
  have scale := hs v u r 1 x (W.toHeightModel.levelPoint o t Z) hWitness hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have hLowMul := mul_le_mul_of_nonneg_left low (hWitness.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, coordWeight] at hLowMul
  linarith

theorem nu_fin_levelPoint_add_eq {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : IntegerProcess} {z} (hDataZ : R.BoxLaw Z z) (hz : 2 * (Place2.fin u).depth R < R.budget z) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.Small2 Y) :
    W.ν (.fin u) (W.toHeightModel.levelPoint o 1 (Z + constantLift u • Y)) = W.ν (.fin u) (W.toHeightModel.levelPoint o 1 Z) := by
  have step := W.dist_levelPoint_prime_power_add_le o.pos hu hd o hDataZ (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, Place2.convolveMatrix, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm

end HeightEstimateModel
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
