/- Reading edition
Propagates cancellation along chains of interlacing weights and uses orthogonal copies of
intermediate coordinates to establish invariance under an endpoint shear.
-/

module

public import P.Auxiliary.O.OrthogonalChainShiftStability
public import P.Auxiliary.T.TransvectionCancellation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleChainCancellation
open GrowthScale HeightModel TransvectionCancel L2

variable {R : GrowthScale} {W : HeightModel R} {w : ℕ → Fin R.n → ℝ≥0}

theorem cancels_on_steps_chain_pow_and_neg (hw : ∀ i, InterlacingTails (w (i + 1)) (w i)) {σ : Type} [Fintype σ]
    [DecidableEq σ] {𝔭 : Place2}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.ForwardChain 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    CancelsOnSteps W 𝔭 s a (e 0) (e (k + 1)) (𝔭.convolveMatrix ^ (k + 1)) ∧ CancelsOnSteps W 𝔭 s a (e 0)
        (e (k + 1)) (-𝔭.convolveMatrix ^ (k + 1)) := by
  have step : ∀ k < r, CancelsOnSteps W 𝔭 s a (e k) (e (k + 1)) 𝔭.convolveMatrix ∧ CancelsOnSteps W 𝔭 s a (e k)
      (e (k + 1)) (-𝔭.convolveMatrix) := by
    intro k hk
    refine cancels_on_steps_of_step_data hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.dual_cover_package h₁ h₂ h₃ p' q q', p'.dual_cover_package h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩

def pairWeights {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2

private def chainIndex {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def chainWeights {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def endpointWeights {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => pairWeights w r (α, p.2)) 0

private def chainScales (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem chainScales_mem {𝔭 : Place2} {𝔖 r z} (hl : W.ForwardChain 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, chainScales z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem cancelsOnSteps_chain (hw : ∀ i, InterlacingTails (w (i + 1)) (w i)) {𝔭 : Place2} {𝔖 r z} (hr : 0 < r)
    (hl : W.ForwardChain 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    CancelsOnSteps W 𝔭 (chainScales z r m) (endpointWeights w r m + chainWeights w r l) (.inl 0) (.inl 1) (𝔭.convolveMatrix ^ r) := by
  have h := cancels_on_steps_chain_pow_and_neg hw (a := endpointWeights w r m + chainWeights w r l) hl
      (chainScales_mem hl m) (chainIndex r l) ?_ ?_ ?_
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
    · simp [endpointWeights, chainWeights, pairWeights, h₀]
    · simp [endpointWeights, chainWeights]
    · simp [endpointWeights, chainWeights, pairWeights, show k = r by omega]

private theorem gram_chainWeights {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntegerProcess} (h : StructuralData R Z) (l l' : Fin m) :
    pairing2 (W.K Z (chainWeights w r l)) (W.K Z (chainWeights w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.gram_combination_eq_sum h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hNonzero => by simp [chainWeights, hNonzero]) (by simp)]
  split_ifs with hl <;> simp [chainWeights, hl]

private theorem K_endpointWeights {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntegerProcess} (h : StructuralData R Z) :
    W.K Z (endpointWeights w r m) = W.K (Z ∘ .inl) (pairWeights w r) :=
  W.combination_comp_embedding Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [endpointWeights])

theorem jointBoxLaw_shear_invariant (hw : ∀ i, InterlacingTails (w (i + 1)) (w i)) {𝔭 : Place2} (hWithinBounds3 :
    𝔭.withinBounds R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.ForwardChain 𝔭 𝔖 r z) {Z Y : IntegerProcess} (h : R.JointBoxLaw ![Z, Y] ![z 0, z r]) :
    R.JointBoxLaw ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (pairWeights w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] (pairWeights w r)) := by
  have hExistsProc : ∀ m : ℕ, ∃ V : Fin m × Fin r → IntegerProcess, R.JointBoxLaw (Sum.elim ![Z, Y] V) (chainScales z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := exists_independent_box_extension h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have hProcProp : ∀ {m : ℕ} (V : Fin m × Fin r → IntegerProcess),
      shearMatrix (.inl 0) (.inl 1) (𝔭.convolveMatrix ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.convolveMatrix ^ r) • Y,
          Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := hExistsProc 1
    exact hProcProp V ▸ (cancelsOnSteps_chain hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.dist_map_le_of_orthogonal_shifts hWithinBounds3 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := hExistsProc (m + 1)
  have hV' := (cancelsOnSteps_chain hw hr hl 0 _ hV).1
  have hF := StructuralData.of_joint_box_law hV
  have hF' := StructuralData.of_joint_box_law hV'
  refine ⟨_, inferInstance, _, _, endpointWeights w r (m + 1), endpointWeights w r (m + 1), fun l => chainWeights w r l.succ,
    fun l => chainWeights w r l.succ, hF, hF', hc _ _ hV (chainScales_mem hl _), hc _ _ hV' (chainScales_mem hl _),
    K_endpointWeights hF, by rw [K_endpointWeights hF', hProcProp], fun l => W.combination_congr_on_support hF hF' _ ?_,
        fun l => ?_, fun l l' hNonzero => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [shearMatrix]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [GramCone.norm_sq_eq_weighted_step_sum, gram_chainWeights hF, ite_eq_left rfl]
  · exact (gram_chainWeights hF _ _).trans (ite_eq_right fun e => hNonzero (Fin.succ_injective _ e))
  · rw [(cancelsOnSteps_chain hw hr hl l.succ _ hV).2, dist_self]

theorem approxIndependent_of_tv {Z Y : IntegerProcess} (hDataZ : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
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

theorem jointBoxLaw_pair_of_independent {X Y : IntegerProcess} {x y} (hX : R.BoxLaw X x) (hY : R.BoxLaw Y y)
    (h : R.ApproxIndependent Y fun _ : Unit => X) : R.JointBoxLaw ![X, Y] ![x, y] := by
  have := (JointBoxLaw.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleChainCancellation
