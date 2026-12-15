/- Reading edition
Uses arbitrarily many orthogonal intermediate branch chains to prove that shifting a
random variable by an independent small multiple of a power of the place parameter barely
changes its mapped image.
-/

module

public import P.Auxiliary.H.HeightModelWeightAndGramEstimates
public import P.Auxiliary.P.ProjectionDefectAndFlatness
import P.Auxiliary.T.TransvectionCancellation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace HeightModel
open GrowthScale TransvectionCancel L2
variable {R : GrowthScale} (W : HeightModel R)

private theorem exists_combination_realization {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} (h :
    StructuralData R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : GramCombination W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.exists_combination_of_coefficients fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩

theorem dist_map_le_of_orthogonal_shifts {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → IntegerProcess) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), StructuralData R Z ∧ StructuralData R Z' ∧ W.DefectVanishesOn 𝔭 (Set.range (W.K Z)) ∧
      W.DefectVanishesOn 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, norm2 (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => pairing2 (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.dist_proj_le_of_flat_approx hWithinBounds3 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', hDataZ, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.exists_combination_realization hDataZ a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.exists_combination_realization hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.combination_add hDataZ, W.combination_add hZ', ← hb] at this

private def pairWeights (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem dist_pairWeights_zeta_le {X Y : IntegerProcess} {x y} (h : R.JointBoxLaw ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (pairWeights R.n r)) (W.ζ r X) ≤ R.n * √W.topGram := by
  have hF := StructuralData.of_joint_box_law h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.combination_single_block hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.growth.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.dist_combination_sq_eq_sum hF, mul_pow, Real.sq_sqrt (by unfold topGram; positivity)]
  simp only [pairWeights, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => wt_sub_top_quadratic_le R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, topGram]
  linarith

private def chainIndex {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def branchWeights (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def endpointWeights (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => pairWeights n r (α, p.2)) 0

private def chainScales2 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem chain_scales_mem {𝔭 : Place2} {𝔖 r z} (hl : W.ForwardChain 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, chainScales2 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem cancels_on_branch_chain {𝔭 : Place2} {𝔖 r z} (hr : 0 < r) (hl : W.ForwardChain 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    CancelsOnSteps W 𝔭 (chainScales2 z r m) (endpointWeights R.n r m + branchWeights R.n r l) (.inl 0) (.inl 1)
        (𝔭.convolveMatrix ^ r) := by
  have h := cancels_on_steps_chain_pow_and_neg (a := endpointWeights R.n r m + branchWeights R.n r l) hl
      (W.chain_scales_mem hl m) (chainIndex r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [chainIndex, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold chainIndex
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold chainIndex
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold chainIndex
    split_ifs with h₀ h₁
    · simp [endpointWeights, branchWeights, pairWeights, h₀]
    · simp [endpointWeights, branchWeights]
    · simp [endpointWeights, branchWeights, pairWeights, show k = r by omega]

private theorem gram_branchWeights {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntegerProcess} (h : StructuralData R Z) (l l' : Fin m) :
    pairing2 (W.K Z (branchWeights R.n r l)) (W.K Z (branchWeights R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.gram_combination_eq_sum h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hNonzero => by simp [branchWeights, hNonzero]) (by simp)]
  split_ifs with hl <;> simp [branchWeights, hl]

private theorem comb_endpointWeights {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntegerProcess} (h : StructuralData R Z) :
    W.K Z (endpointWeights R.n r m) = W.K (Z ∘ .inl) (pairWeights R.n r) :=
  W.combination_comp_embedding Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [endpointWeights])

private theorem map_pairWeights_shift_eq {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc :
    W.DefectFreeFamilies 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.ForwardChain 𝔭 𝔖 r z) {Z Y : IntegerProcess} (h : R.JointBoxLaw ![Z, Y] ![z 0, z r]) :
    R.JointBoxLaw ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (pairWeights R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] (pairWeights R.n r)) := by
  have hExistsProc : ∀ m : ℕ, ∃ V : Fin m × Fin r → IntegerProcess, R.JointBoxLaw (Sum.elim ![Z, Y] V) (chainScales2 z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := exists_independent_box_extension h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have hProcProp : ∀ {m : ℕ} (V : Fin m × Fin r → IntegerProcess),
      shearMatrix (.inl 0) (.inl 1) (𝔭.convolveMatrix ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.convolveMatrix ^ r) • Y,
          Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := hExistsProc 1
    exact hProcProp V ▸ (W.cancels_on_branch_chain hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.dist_map_le_of_orthogonal_shifts hWithinBounds3 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := hExistsProc (m + 1)
  have hV' := (W.cancels_on_branch_chain hr hl 0 _ hV).1
  have hF := StructuralData.of_joint_box_law hV
  have hF' := StructuralData.of_joint_box_law hV'
  refine ⟨_, inferInstance, _, _, endpointWeights R.n r (m + 1), endpointWeights R.n r (m + 1), fun l => branchWeights R.n r l.succ,
    fun l => branchWeights R.n r l.succ, hF, hF', hc _ _ hV (W.chain_scales_mem hl _), hc _ _ hV' (W.chain_scales_mem hl _),
    W.comb_endpointWeights hF, by rw [W.comb_endpointWeights hF', hProcProp], fun l =>
        W.combination_congr_on_support hF hF' _ ?_, fun l => ?_, fun l l' hNonzero => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [shearMatrix]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [GramCone.norm_sq_eq_weighted_step_sum, W.gram_branchWeights hF, ite_eq_left rfl]
  · exact (W.gram_branchWeights hF _ _).trans (ite_eq_right fun e => hNonzero (Fin.succ_injective _ e))
  · rw [(W.cancels_on_branch_chain hr hl l.succ _ hV).2, dist_self]

theorem dist_map_zeta_shift_le {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖)
    {r z} (hr : 0 < r) (hl : W.ForwardChain 𝔭 𝔖 r z)
    {Z Y : IntegerProcess} (h : R.JointBoxLaw ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.convolveMatrix ^ r) • Y))) ≤ 2 * R.n * √W.topGram := by
  obtain ⟨h', e⟩ := W.map_pairWeights_shift_eq hWithinBounds3 hc hr hl h
  have d := (W.dist_le3 𝔭 _ _ hWithinBounds3).trans (W.dist_pairWeights_zeta_le h r)
  have d' := (W.dist_le3 𝔭 _ _ hWithinBounds3).trans (W.dist_pairWeights_zeta_le h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.convolveMatrix ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (pairWeights R.n r)))]

private theorem indep_of_tv_bound {Z Y : IntegerProcess} (hDataZ : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω =>
        (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i)))) :
    R.ApproxIndependent Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := total_variation_map_le (pairConsistencyIndicator.map fun ω => (Z i ω,
      Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_of_local (hDataZ i)).prodMk (measurable_of_local (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_of_local (hY i))] at this

private theorem joint_law_of_indep {X Y : IntegerProcess} {x y} (hX : R.BoxLaw X x) (hY : R.BoxLaw Y y)
    (h : R.ApproxIndependent Y fun _ : Unit => X) : R.JointBoxLaw ![X, Y] ![x, y] := by
  have := (JointBoxLaw.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem dist_map_zeta_indep_perturbation_le {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc :
    W.DefectFreeFamilies 𝔭 𝔖) {r z} (hl : W.ForwardChain 𝔭 𝔖 r z) {Z Y : IntegerProcess}
    (hDataZ : R.BoxLaw Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω =>
        (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.ImportedBelow Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.convolveMatrix ^ r) • Y))) ≤ 4 * R.n * √W.topGram := by
  have small : R.ImportedBelow ((𝔭.convolveMatrix ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine imported_below_smul hb _ ?_
    filter_upwards [eventually_pow_mul_exp_le hl r le_rfl, ModularEquidistribution.eventually_J_pos] with i h hIndexJ
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (rank_multiplier_nonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hIndexJ.le
  have hZ' : R.BoxLaw (Z + (𝔭.convolveMatrix ^ r) • Y) (z 0) :=
    (box_indep_add_small_shift hDataZ (fun _ => hY) (indep_of_tv_bound (hDataZ.1 ()) hY hi) (fun i y =>
        (𝔭.convolveMatrix ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.zeta_eq_smul_one hDataZ, W.zeta_eq_smul_one hZ', Nat.cast_zero, GramCone.zero_smul', GramCone.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hDataZ.1 (), hY]
  obtain ⟨T, hT, hind⟩ := remove_basic_tensor l (hl.1 r le_rfl).2
  have hTi := approx_indep_of_indepFun (R := R) (hT.1 ()) l hind
  obtain ⟨hT', hTAux⟩ := box_indep_add_small_shift hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.JointBoxLaw ![Z, T + Y] ![z 0, z r] :=
    joint_law_of_indep hDataZ hT' (hTAux.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.JointBoxLaw ![Z + (𝔭.convolveMatrix ^ r) • Y, T] ![z 0, z r] :=
    joint_law_of_indep hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.convolveMatrix ^ r) i * x 1)
  have d₁ := W.dist_map_zeta_shift_le hWithinBounds3 hc hr hl c₁
  have d₂ := W.dist_map_zeta_shift_le hWithinBounds3 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.convolveMatrix ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.convolveMatrix ^ r) • Y + (𝔭.convolveMatrix ^ r) • T)))]
end HeightModel

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
