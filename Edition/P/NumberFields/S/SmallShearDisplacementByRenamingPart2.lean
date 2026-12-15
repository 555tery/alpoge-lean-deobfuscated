/- Reading edition
Shows that finite tuple composition preserves locality and that family maps commute with
renaming, then combines these facts to establish the small shear displacement reduction.
-/

import P.NumberFields.C.CoordinateOffsetsAndSmallIntegerVanishing
import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem loc_of_finite_family2 {σ : Type} [Finite σ] (Z : σ → IntegerObservable) (hDataZ : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (PrimeCoordinates.Loc.stack hDataZ).comp f

private theorem rename_family_map {σ τ : Type} (g : finiteRenamingGroup) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → IntegerObservable) :
    renameFamily2 g (map_mem2 φ Z) = map_mem2 φ (renameFamily2 g Z) :=
  rfl

theorem small_shear_displacement_reduction : SmallShearDisplacementReduction := by
  intro hInitApp hInput3 hMainApp hScalePeriods A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hEval, -, -, -, -, hCompAux, hComp, -, -, -, -, -, -, -, -, -, -, -, -, hLocal2,
    hInput, -, -, -, -, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨perm, hDegBound, hLocal⟩, hSetup, -⟩ := hScalePeriods K dep τ hN hS R q m hG
  have hInit := hInitApp K dep τ hN hS
  have hInputApp := hInput3 K dep τ hN hS
  have hDataZ : ∀ α, Loc (R.Z α) := R.hCoordFamily.1
  have hπ := hN.piBound2.1
  have hInjPair : SeparatedByPoints (fun β : SignedDigitExpansion dep => (Sum.inr (β, false) : LayeredIndex K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have side : ∀ l I, I ≠ ∅ → y l I = 0 := fun l I hI => by simpa [hI] using hy l I
  have hCoordBound : ∀ (β : SignedDigitExpansion dep) (I : K.C), |((y (G.SignedDigitExpansion.slot β) I : ℤ) : ℝ)| *
      Real.exp (budget K dep τ (.inr (β, true)) + K.hXAux) ≤ Real.exp (budget K dep τ (.inr (β, false)) - K.agreeOff I) := by
    intro β I
    by_cases hI : I = ∅
    · subst hI
      refine (mul_le_mul_of_nonneg_right (((hy _ _).trans_eq (if_pos rfl)).trans
        (Real.exp_le_exp.2 (hN.log_scale_le_budget_sub_offset _ _))) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by simp only [budget]; linarith [hN.xs2.1, hN.xs2.2.2.2.1])
    · simpa [side _ I hI] using (Real.exp_pos _).le
  have hPowMul4 : (fun l I => y l I * (((q : ℕ) : ℤ) ^ m) ^ top K τ l) = fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * slotExponent K τ l) := by
    funext l I
    by_cases h : top K τ l = slotExponent K τ l
    · rw [h, pow_mul]
    · have h₀ : y l ∅ = 0 := hN.int_eq_zero_of_small_exp_bound (c := 1) (I := ∅) (level_mul_log_lt_three_mul_x hN hInit hG h) (by norm_num)
        (((hy l ∅).trans_eq (if_pos rfl)).trans ((le_mul_of_one_le_left (Real.exp_pos _).le
          (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))).trans_eq (one_mul _).symm))
      rw [show y l I = 0 from if hI : I = ∅ then hI ▸ h₀ else side l I hI, zero_mul, zero_mul]
  obtain ⟨gamma3, hTail⟩ := ((hMainApp K hN).2 R.Z (budget K dep τ) R.hCoordFamily hInit.card.1).2.2
    (fun β : SignedDigitExpansion dep => (Sum.inr (β, false) : LayeredIndex K dep)) (fun β => .inr (β, true))
    (fun β => y (G.SignedDigitExpansion.slot β)) hInjPair (fun _ => le_rfl) hCoordBound
  have hW : IsAdapted (renameFamily2 gamma3 R.Z) (map_mem2 (rightDigitShear K dep y) R.Z) (K.π / 4) := hTail
  have hAdaptedRename : IsAdapted (renameFamily2 gamma3 (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : DigitLayerIndex K dep × K.C) (ω : SampleDomain) => map_mem2 (rightDigitShear K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    hEval _ _ _ hW fun (x : DigitLayerIndex K dep × K.C) v => v (.inl x.1, x.2)
  have hFunEq : (fun (x : DigitLayerIndex K dep × K.C) (ω : SampleDomain) => map_mem2 (rightDigitShear K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact hInputApp.hShearInl2 y _ x.1 x.2
  rw [hFunEq] at hAdaptedRename
  have hDistLe : dist (gamma3 • R.point2 q m) (R.point2 q m) ≤ m * (3 * K.invLogPow 60) :=
    hSetup gamma3 (le_trans hAdaptedRename (by linarith))
  refine ⟨perm⁻¹ * gamma3 * perm, ?_, ?_⟩
  ·
    have hdist : dist ((perm⁻¹ * gamma3 * perm) • R.point2 q m) (R.point2 q m) ≤
        2 * dist (perm • R.point2 q m) (R.point2 q m) + dist (gamma3 • R.point2 q m) (R.point2 q m) := by
      calc dist ((perm⁻¹ * gamma3 * perm) • R.point2 q m) (R.point2 q m)
          = dist (gamma3 • perm • R.point2 q m) (perm • R.point2 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul perm, smul_inv_smul]
        _ ≤ dist (gamma3 • perm • R.point2 q m) (gamma3 • R.point2 q m) + dist (gamma3 • R.point2 q m) (R.point2 q m) +
            dist (R.point2 q m) (perm • R.point2 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (perm • R.point2 q m) (R.point2 q m) + dist (gamma3 • R.point2 q m) (R.point2 q m) := by
            rw [_root_.dist_smul, dist_comm (R.point2 q m)]; ring
    have hLogQNonneg : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hMLogLe : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.xs2.1])
    have hNBound := hN.j_pos
    have hLQLam : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.invLogPow 11 * K.J := by
      have h1 : K.L * K.invLogPow 0 = K.invLogPow 13 * K.J := ValueContext.Admissible6.L_mul_invLogPow 0
      have h2 : (K.Q : ℝ) ^ 2 * K.invLogPow 13 = K.invLogPow 11 := hN.Q_pow_mul_invLogPow rfl
      rw [ValueContext.Admissible6.invLogPow_zero] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.invLogPow 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have hLInvLog : K.L * K.invLogPow 60 = K.invLogPow 73 * K.J := ValueContext.Admissible6.L_mul_invLogPow 60
    have hInvLogLe : K.invLogPow 73 ≤ K.invLogPow 11 := hN.errorBound_antitone (by norm_num)
    have hHundredLe : 100 * K.invLogPow 11 ≤ K.invLogPow 10 := hN.hundred_mul_invLogPow_le (by norm_num)
    have hInvLogPos := hN.errorBound_pos 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.invLogPow 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.qpow_pos.le 2) hN.eventually_lam_pos.le))
        (mul_nonneg (by norm_num) (hN.errorBound_pos 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((perm⁻¹ * gamma3 * perm) • R.point2 q m) (R.point2 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.invLogPow 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hLogQNonneg
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.invLogPow 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.invLogPow 60) := mul_le_mul_of_nonneg_right hMLogLe hB
      _ = (4 * K.invLogPow 11 + 3 * K.invLogPow 73) * K.J := by
          linear_combination 4 * hLQLam + 3 * hLInvLog
      _ ≤ K.invLogPow 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hNBound.le
  ·
    have hAdaptedPerm : IsAdapted (renameFamily2 perm R.F) (fun (x : IsPlaneNorm dep × K.C) (ω : SampleDomain) =>
        mapEmptyColumn (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base_proof K dep τ x.1, x.2))
        (K.π / 4) :=
      hEval _ _ _ hDegBound fun (x : IsPlaneNorm dep × K.C) v => v (base_proof K dep τ x.1, x.2)
    have hLocPerm : ∀ x, Loc (renameFamily2 perm R.F x) := fun x => (hDataZ _).rename2 perm
    have hLocAll : ∀ x : IsPlaneNorm dep × K.C, Loc (fun ω : SampleDomain =>
        mapEmptyColumn (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base_proof K dep τ x.1, x.2)) :=
      fun x => loc_of_finite_family2 R.Z hDataZ fun v =>
        mapEmptyColumn (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) v (base_proof K dep τ x.1, x.2)
    have E2 := hCompAux _ _ _ gamma3 hLocPerm hLocAll hAdaptedPerm
    have hAdaptedGamma : IsAdapted (renameFamily2 gamma3 (fun (x : IsPlaneNorm dep × K.C) (ω : SampleDomain) =>
          mapEmptyColumn (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base_proof K dep τ x.1, x.2)))
        (fun (x : IsPlaneNorm dep × K.C) (ω : SampleDomain) =>
          mapEmptyColumn (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (rightDigitShear K dep y fun α => R.Z α ω)
            (base_proof K dep τ x.1, x.2)) (K.π / 4) :=
      hEval _ _ _ hW fun (x : IsPlaneNorm dep × K.C) v =>
        mapEmptyColumn (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) v (base_proof K dep τ x.1, x.2)
    have hFunEqPerm : (fun (x : IsPlaneNorm dep × K.C) (ω : SampleDomain) =>
          mapEmptyColumn (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (rightDigitShear K dep y fun α => R.Z α ω)
            (base_proof K dep τ x.1, x.2)) =
        map_mem2 (pairedCoordinateShear K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * slotExponent K τ l))
          (fun (x : IsPlaneNorm dep × K.C) (ω : SampleDomain) =>
            mapEmptyColumn (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base_proof K dep τ x.1, x.2)) := by
      funext x ω
      exact hPowMul4 ▸ congrFun (hInputApp.hColumnMap (((q : ℕ) : ℤ) ^ m) y (fun α => R.Z α ω) side) x
    rw [hFunEqPerm] at hAdaptedGamma
    have E6 := hEval _ _ _ (hLocal2 _ _ _ hAdaptedPerm) fun (x : IsPlaneNorm dep × K.C) v =>
      pairedCoordinateShear K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * slotExponent K τ l)) v x
    have T : IsAdapted (renameFamily2 gamma3 (renameFamily2 perm R.F))
        (map_mem2 (pairedCoordinateShear K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * slotExponent K τ l)) (renameFamily2 perm R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      hInput _ _ _ _ _ (hInput _ _ _ _ _ E2 hAdaptedGamma) E6
    have hLocGamma : ∀ x, Loc (renameFamily2 gamma3 (renameFamily2 perm R.F) x) := fun x => ((hDataZ _).rename2 perm).rename2 gamma3
    have hLocScaled : ∀ x, Loc (map_mem2 (pairedCoordinateShear K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * slotExponent K τ l))
        (renameFamily2 perm R.F) x) := fun x =>
      loc_of_finite_family2 (renameFamily2 perm R.F) hLocPerm fun v =>
        pairedCoordinateShear K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * slotExponent K τ l)) v x
    have E7 := hCompAux _ _ _ perm⁻¹ hLocGamma hLocScaled T
    have hInv : renameFamily2 perm⁻¹ (renameFamily2 perm R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : renameFamily2 (perm⁻¹ * gamma3 * perm) R.F = renameFamily2 perm⁻¹ (renameFamily2 gamma3 (renameFamily2 perm R.F)) := by
      rw [hComp, hComp]
    rw [rename_family_map, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
