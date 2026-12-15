/- Reading edition
Establishes a Witt representation with zero weights, filtration, and error for nonnegative
m, then derives a local factor network statement.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

theorem isWit_zero {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : FrobeniusData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (Z : σ → IntegerObservable) (p m : ℝ) (hm : 0 ≤ m) : IsWittRepresentation S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.scheme_tensor_admissible P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, MetricCone.zero_smul'] at hζ
  have hr := ArithmeticModel.reduce_smul P (0 : ℝ≥0) (0 : A.M.F)
  simp only [MetricCone.zero_smul'] at hr
  simp [hζ, hr]

theorem setupLattice_holds : SetupLatticeReduction := by
  intro hFirstInput hLFamily A d n K hN σ _ _
  have hL := hLFamily K hN
  obtain ⟨-, -, -, -, -, -, -, -, -, hCombinationLaws, hApproxMono, -, -, hDerived, hApproxOfCoordinate, -, -, -, -, -, -, hComponent, -, -,
    hTransferConsequence, hFinalAux5, -⟩ := hFirstInput.rep
  obtain ⟨-, -, -, -, -, -, -, -, hPatchCond, -⟩ := hFirstInput.patchState
  have hπ : 0 < K.π := hN.piBound2.1
  have hμ : 0 ≤ K.μ := hN.mu_nonneg
  have count_mono_of_subset_holds : ∀ {Z : σ → IntegerObservable} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ},
      IsWittRepresentation K.S Z a y e p m → e ≤ e' → p' ≤ p → m ≤ m' → IsWittRepresentation K.S Z a y e' p' m' :=
    fun h he hp hm => hApproxMono K.S _ _ _ _ _ _ _ _ _ h he hp hm
  refine
    { mono := ?_, mv := ?_, off := ?_, box := ?_, smul := ?_, hCardBound4 := ?_, zero := ?_, ext := ?_, shift16 := ?_ }
  · intro Z a y e e' i i' c c' h he hi hc
    exact ⟨hL.mono c c' y h.1 hc, count_mono_of_subset_holds h.2 he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ)⟩
  · intro Z a y e i c g hloc h
    exact ⟨(hL.mv g y h.1.1).2.2.1 c h.1,
      hDerived K.S Z (fun P E => K.S.ζ P E a) y e _ _ g h.2 (hCombinationLaws K.S a).1 hloc⟩
  · intro Z Z' a y e i c hoff h
    refine ⟨h.1, ?_⟩
    have h' := hApproxOfCoordinate K.S Z (fun P E => K.S.ζ P E a) y e _ _ Z' K.π h.2 hoff
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = (i : ℝ) * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro Z a b y y' e e' i c c' h h' hcc
    have hlo : K.S.ActiveKeysBounded y := hL.low c y h.1 (le_trans (Nat.le_add_right c c') hcc)
    have hYLow : K.S.ActiveKeysBounded y' := hL.low c' y' h'.1 (le_trans (Nat.le_add_left c' c) hcc)
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, ?_⟩
    exact count_mono_of_subset_holds (hTransferConsequence K.S Z a b y y' e e' _ _ _ h.2 h'.2 hlo hYLow) (by linarith [hN.translate_witt_le_one]) le_rfl
      (by push_cast; linarith [hN.levelBounds3.2.1])
  · intro Z a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1) (Nat.mul_le_mul_right c (Nat.le_succ N)), ?_⟩
    have h' := hFinalAux5 K.S Z a y e _ _ (N : ℝ≥0) h.2
    rw [NNReal.coe_natCast] at h'
    have hNCMuNonneg : (0 : ℝ) ≤ N * c * K.μ := mul_nonneg (by positivity) hμ
    exact count_mono_of_subset_holds h' le_rfl le_rfl (by push_cast; linarith)
  · intro Z a y e i hs h
    refine ⟨hL.hCardBound4 y h.1.1 hs, ?_⟩
    have h' := hFinalAux5 K.S Z a y e _ _ (K.k : ℝ≥0) h.2
    rwa [NNReal.coe_natCast] at h'
  · intro Z i
    exact ⟨hL.zero, isWit_zero K.S Z _ _ (by simp)⟩
  · intro τ _ _ f Z a b y e i c hf hab hoff h
    refine ⟨h.1, hComponent K.S ⟨f, hf⟩ Z a y e _ _ ?_ hoff⟩
    have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
    show IsWittRepresentation K.S (Z ∘ f) (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
    rw [hb]
    exact h.2
  · intro Z a y e i c h
    have hs := hPatchCond K.S Z Z (fun P E => K.S.ζ P E a) y e _ _ 0 (fun _ => AddMonoidHom.id _) h.2
      (hCombinationLaws K.S a).1 ⟨∅, by simp, fun P _ _ => ⟨fun x => ⟨x, rfl⟩, fun ω => rfl⟩⟩
    rwa [add_zero] at hs

end ArithmeticCore.E.InfiniteDepthScaling
