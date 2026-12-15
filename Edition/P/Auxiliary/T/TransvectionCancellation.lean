/- Reading edition
Studies elementary transvections on integer coordinate families, proving inverse and
commutator identities and preservation of nondegeneracy under growth conditions. Shows
suitable steps preserve valuations, closing under composition along chains.
-/

module

public import P.Auxiliary.H.HeightModelWeightAndGramEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.TransvectionCancel
open GrowthScale Function

variable {R : GrowthScale} {σ : Type}

theorem rank_multiplier_nonneg (𝔭 : Place2) (i : ℕ) : 0 ≤ 𝔭.convolveMatrix i := by
  cases 𝔭 <;> simp [Place2.convolveMatrix]

theorem imported_below_smul {Y : IntegerProcess} {N N' : ℕ → ℝ} (h : R.ImportedBelow Y N) (u : IntegerSequence)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.ImportedBelow (u • Y) N' := by
  refine IsInverseScaleError.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, smul_process_apply, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

def shearMatrix [DecidableEq σ] (α γ : σ) (u : IntegerSequence) (Z : σ → IntegerProcess) : σ → IntegerProcess :=
    update Z α (Z α + u • Z γ)

section PointDifferenceCriterion
variable [DecidableEq σ] {α β γ : σ}

theorem transvect_neg_cancel (hNonzero : α ≠ γ) (u : IntegerSequence) (Z : σ → IntegerProcess) :
    shearMatrix α γ u (shearMatrix α γ (-u) Z) = Z := by
  simp [shearMatrix, hNonzero.symm]

theorem transvect_commutator (hαβ : α ≠ β) (hBetaNeGamma : β ≠ γ) (hαγ : α ≠ γ) (u v : IntegerSequence) (Z : σ → IntegerProcess) :
    shearMatrix α β (-u) (shearMatrix β γ (-v) (shearMatrix α β u (shearMatrix β γ v Z))) = shearMatrix α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, shearMatrix, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne hBetaNeGamma.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, shearMatrix, update_self, update_of_ne hαβ.symm, update_of_ne hBetaNeGamma.symm, update_of_ne hαγ.symm]
      module
    · simp only [shearMatrix, update_of_ne hα, update_of_ne hβ]

variable [Fintype σ]

theorem nondeg_transvect {Z : σ → IntegerProcess} {s} (h : R.JointBoxLaw Z s) (hNonzero : α ≠ γ) {u : IntegerSequence}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.JointBoxLaw (shearMatrix α γ u Z) s := by
  refine (box_update_add_small_shift h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ hNonzero.symm)) ⟨1, ?_⟩).1
  refine imported_below_smul (h.coordinate2 γ).le_ack_five_factorial_add u ?_
  filter_upwards [hu, ModularEquidistribution.eventually_J_pos] with i hi hIndexJ
  rw [le_div_iff₀ hIndexJ]
  linarith

variable (W : HeightModel R) (𝔭 : Place2) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def CancelsOnSteps (α γ : σ) (u : IntegerSequence) : Prop := ∀ Z : σ → IntegerProcess, R.JointBoxLaw Z s →
  R.JointBoxLaw (shearMatrix α γ u Z) s ∧ W.ν 𝔭 (W.K (shearMatrix α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem CancelsOnSteps.dual_cover_package (hαβ : α ≠ β) (hBetaNeGamma : β ≠ γ) (hαγ : α ≠ γ) {u v :
    IntegerSequence} (hu : CancelsOnSteps W 𝔭 s a α β u)
    (hu' : CancelsOnSteps W 𝔭 s a α β (-u)) (hWitness : CancelsOnSteps W 𝔭 s a β γ v) (hv' : CancelsOnSteps W 𝔭 s a β γ (-v)) :
    CancelsOnSteps W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := hWitness Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← transvect_commutator hαβ hBetaNeGamma hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩

theorem cancels_on_steps_of_step_data {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (hNonzero : α ≠ γ) (hE : W.ForwardStep 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.convolveMatrix i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)) :
    CancelsOnSteps W 𝔭 s a α γ 𝔭.convolveMatrix ∧ CancelsOnSteps W 𝔭 s a α γ (-𝔭.convolveMatrix) := by
  have habs : ∀ i, |(𝔭.convolveMatrix i : ℝ)| = 𝔭.convolveMatrix i := fun i =>
      abs_of_nonneg (by exact_mod_cast rank_multiplier_nonneg 𝔭 i)
  have step : ∀ Z, R.JointBoxLaw Z s → W.ν 𝔭 (W.K (shearMatrix α γ 𝔭.convolveMatrix Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a hNonzero h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨nondeg_transvect h hNonzero (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.JointBoxLaw (shearMatrix α γ (-𝔭.convolveMatrix) Z) s :=
    nondeg_transvect h hNonzero (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', transvect_neg_cancel hNonzero]⟩

theorem cancels_on_steps_chain_pow_and_neg {𝔖 r z} (hl : W.ForwardChain 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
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
      exact interlacing_tails_wt_succ _ _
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
end PointDifferenceCriterion

theorem eventually_pow_mul_exp_le {W : HeightModel R} {𝔭 : Place2} {𝔖 r z} (hl : W.ForwardChain 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.convolveMatrix i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, tendsto_scale_atTop.eventually_ge_atTop 1] with i h₁ h₂ hIndexJ
    have h0 : (0 : ℝ) ≤ 𝔭.convolveMatrix i := by exact_mod_cast rank_multiplier_nonneg 𝔭 i
    have h₃ : 𝔭.convolveMatrix i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hIndexJ
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.TransvectionCancel
