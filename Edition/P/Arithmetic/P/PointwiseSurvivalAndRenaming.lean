/- Reading edition
Shows that the survival transformation acts pointwise and commutes with finite renamings,
and establishes locality for functions of finite tuples.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem loc_of_finite_family {σ : Type} [Fintype σ] (Z : σ → IntegerObservable) (hDataZ : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (PrimeCoordinates.Loc.stack hDataZ).comp f

private theorem survives_apply_apply {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : IsPlaneNorm dep → IntegerObservable) (α : IsPlaneNorm dep) (ω : SampleDomain) :
    G.survives dep z E α ω = G.survives dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

private theorem survives_eq_pointwise {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : IsPlaneNorm dep → IntegerObservable) :
    G.survives dep z E = fun α ω => G.survives dep z (fun α' => E α' ω) α :=
  funext fun α => funext fun ω => survives_apply_apply z E α ω

private theorem rename_survives {ι : Type} {dep : ι → ℕ} (g : finiteRenamingGroup) (z : ι → ℤ) (E : IsPlaneNorm dep → IntegerObservable) :
    renameFamily2 g (G.survives dep z E) = G.survives dep z (renameFamily2 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

theorem exists_transfer_of_input : StageEstimateReduction := by
  intro hFirstLemma _ hSecondLemma exists_index_map hCombineLemma A d n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hEval, -, -, -, -, hCompAux, hComp, -, -, -, -, -, -, -, -, -, -, -, -, hLocal2, hInput,
    -, -, -, -, -⟩ := hFirstLemma.var
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨perm, hDegBound, hLocal⟩, hSetup, -⟩ := hCombineLemma K dep τ hN hS R q m hG
  have hInputApp := hSecondLemma K dep τ hN hS
  have hDataZ : ∀ α, Loc (R.Z α) := R.hCoordFamily.1
  have hπ := hN.piBound2.1
  have hInjPair : SeparatedByPoints (fun β : SignedDigitExpansion dep => (Sum.inr (β, false) : LayeredIndex K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have hDigitBound : ∀ β : SignedDigitExpansion dep, |((y (G.SignedDigitExpansion.slot β) : ℤ) : ℝ)| * Real.exp (budget K dep (.inr (β, true)) + K.hXAux) ≤
      Real.exp (budget K dep (.inr (β, false))) := by
    intro β
    simp only [budget]
    calc |((y (G.SignedDigitExpansion.slot β) : ℤ) : ℝ)| * Real.exp (K.hXAux + K.hXAux)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.hXAux + K.hXAux) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.hXAux) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.kernelMap := Real.exp_le_exp.2 hN.xs2.2.2.2.1
  obtain ⟨indexMap, hIndexMapSpec⟩ := exists_index_map K hN (fun β : SignedDigitExpansion dep => (Sum.inr (β, false) : LayeredIndex K dep))
    (fun β => .inr (β, true)) (fun β => y (G.SignedDigitExpansion.slot β)) R.Z (budget K dep) hInjPair hS.card R.hCoordFamily hDigitBound
  have hRenameRel : IsAdapted (renameFamily2 indexMap (R.Z ∘ Sum.inl)) (fun (x : DigitLayerIndex K dep) (ω : SampleDomain) => map_mem2 (rightDigitShear K dep y) R.Z (.inl x) ω)
      (K.π / 4) := hEval _ _ _ hIndexMapSpec fun (x : DigitLayerIndex K dep) v => v (.inl x)
  have hZInlEq : (fun (x : DigitLayerIndex K dep) (ω : SampleDomain) => map_mem2 (rightDigitShear K dep y) R.Z (.inl x) ω) = R.Z ∘ Sum.inl := by
    funext x ω
    exact hInputApp.hShearInl y _ x
  rw [hZInlEq] at hRenameRel
  have hDistLe : dist (indexMap • R.point2 q m) (R.point2 q m) ≤ m * (3 * K.invLogPow 60) :=
    hSetup indexMap (le_trans hRenameRel (by linarith))
  refine ⟨perm⁻¹ * indexMap * perm, ?_, ?_⟩
  ·
    have hdist : dist ((perm⁻¹ * indexMap * perm) • R.point2 q m) (R.point2 q m) ≤
        2 * dist (perm • R.point2 q m) (R.point2 q m) + dist (indexMap • R.point2 q m) (R.point2 q m) := by
      calc dist ((perm⁻¹ * indexMap * perm) • R.point2 q m) (R.point2 q m)
          = dist (indexMap • perm • R.point2 q m) (perm • R.point2 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul perm, smul_inv_smul]
        _ ≤ dist (indexMap • perm • R.point2 q m) (indexMap • R.point2 q m) + dist (indexMap • R.point2 q m) (R.point2 q m) +
            dist (R.point2 q m) (perm • R.point2 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (perm • R.point2 q m) (R.point2 q m) + dist (indexMap • R.point2 q m) (R.point2 q m) := by
            rw [_root_.dist_smul, dist_comm (R.point2 q m)]; ring
    have hLogQNonneg : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hMLogLe : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.xs2.1])
    have hNBound := hN.j_pos
    have hLQLam : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.invLogPow 11 * K.J := by
      have h1 : K.L * K.invLogPow 0 = K.invLogPow 13 * K.J := ValueContext.Admissible6.l_mul_inv_log_pow 0
      have h2 : (K.Q : ℝ) ^ 2 * K.invLogPow 13 = K.invLogPow 11 := hN.q_pow_mul_inv_log_pow_of_eq_add rfl
      rw [ValueContext.Admissible6.inv_log_pow_zero] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.invLogPow 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have hLInvLog : K.L * K.invLogPow 60 = K.invLogPow 73 * K.J := ValueContext.Admissible6.l_mul_inv_log_pow 60
    have hInvLogLe : K.invLogPow 73 ≤ K.invLogPow 11 := hN.errorBound_antitone (by norm_num)
    have hHundredLe : 100 * K.invLogPow 11 ≤ K.invLogPow 10 := hN.hundred_mul_inv_log_pow_le_of_lt (by norm_num)
    have hInvLogPos := hN.errorBound_pos 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.invLogPow 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.qpow_pos.le 2) hN.eventually_lam_pos.le))
        (mul_nonneg (by norm_num) (hN.errorBound_pos 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((perm⁻¹ * indexMap * perm) • R.point2 q m) (R.point2 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.invLogPow 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hLogQNonneg
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.invLogPow 60) := by ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.invLogPow 60) := mul_le_mul_of_nonneg_right hMLogLe hB
      _ = (4 * K.invLogPow 11 + 3 * K.invLogPow 73) * K.J := by
          linear_combination 4 * hLQLam + 3 * hLInvLog
      _ ≤ K.invLogPow 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hNBound.le
  ·
    have hRenamedRel : IsAdapted (renameFamily2 perm R.F)
        (fun α ω => chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (base_proof K dep τ α)) (K.π / 4) :=
      hEval _ _ _ hDegBound fun α v => v (base_proof K dep τ α)
    have hLocRenamed : ∀ α, Loc (renameFamily2 perm R.F α) := fun α => (hDataZ _).rename2 perm
    have hLocChainSum : ∀ α, Loc ((fun α ω => chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω)
        (base_proof K dep τ α) : IsPlaneNorm dep → IntegerObservable) α) :=
      fun α => loc_of_finite_family R.Z hDataZ fun v => chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m) v (base_proof K dep τ α)
    have E2 := hCompAux _ _ _ indexMap hLocRenamed hLocChainSum hRenamedRel
    have hRenamedChainRel : IsAdapted (renameFamily2 indexMap (fun α ω => chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (base_proof K dep τ α)))
        (fun α ω => chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m) (rightDigitShear K dep y fun α' => R.Z α' ω) (base_proof K dep τ α))
        (K.π / 4) :=
      hEval _ _ _ hIndexMapSpec fun α v => chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m) v (base_proof K dep τ α)
    have hChainSumEq : (fun α (ω : SampleDomain) => chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m) (rightDigitShear K dep y fun α' => R.Z α' ω)
          (base_proof K dep τ α)) =
        G.survives dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * slotExponent K τ l))
          (fun α ω => chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (base_proof K dep τ α)) := by
      funext α ω
      rw [survives_apply_apply]
      have h := congrFun (hInputApp.hShearCompat (((q : ℕ) : ℤ) ^ m) y fun α' => R.Z α' ω) α
      simp only [Function.comp_apply] at h
      simp only [pow_mul]
      exact h
    rw [hChainSumEq] at hRenamedChainRel
    have E6 := hEval _ _ _ (hLocal2 _ _ _ hRenamedRel) fun α v => G.survives dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * slotExponent K τ l)) v α
    rw [← survives_eq_pointwise, ← survives_eq_pointwise] at E6
    have T := hInput _ _ _ _ _ (hInput _ _ _ _ _ E2 hRenamedChainRel) E6
    have hLocDoubleRename : ∀ α, Loc (renameFamily2 indexMap (renameFamily2 perm R.F) α) := fun α => ((hDataZ _).rename2 perm).rename2 indexMap
    have hLocScaled : ∀ α, Loc (G.survives dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * slotExponent K τ l)) (renameFamily2 perm R.F) α) := by
      intro α
      rw [survives_eq_pointwise]
      exact loc_of_finite_family (renameFamily2 perm R.F) hLocRenamed fun v => G.survives dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * slotExponent K τ l)) v α
    have E7 := hCompAux _ _ _ perm⁻¹ hLocDoubleRename hLocScaled T
    have hInv : renameFamily2 perm⁻¹ (renameFamily2 perm R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : renameFamily2 (perm⁻¹ * indexMap * perm) R.F = renameFamily2 perm⁻¹ (renameFamily2 indexMap (renameFamily2 perm R.F)) := by
      rw [hComp, hComp]
    rw [rename_survives, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end ArithmeticCore.E.InfiniteDepthScaling
