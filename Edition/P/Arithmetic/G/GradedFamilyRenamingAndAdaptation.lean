/- Reading edition
Combines monotonicity in the grading parameter with preservation under renaming and an
additive error bound for adapted families.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ}

private theorem graded_family_mono_parameter (hM : ModularApproximationMonotonicity) (S : FrobeniusData d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable}
    {p p' m : ℝ} (h : StructuralData S Z p m) (hp : p ≤ p') : StructuralData S Z p' m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP hGood17 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP hGood17
  exact ⟨E, hM _ Z E p p' hE hp⟩

private theorem graded_family_rename (hAuxInput14 : modApproxRenaming) (S : FrobeniusData d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable}
    {p m : ℝ} (h : StructuralData S Z p m) (hL : ∀ α, Loc (Z α)) (g : finiteRenamingGroup) : StructuralData S (renameFamily2 g Z) p m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP hGood17 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP hGood17
  exact ⟨_, hAuxInput14 _ Z E p hE hL g⟩

private theorem graded_family_of_adapted (hO : modApproxTransferByDisagreement) (S : FrobeniusData d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z Z' : σ → IntegerObservable}
    {p m π : ℝ} (h : StructuralData S Z p m) (hDataZ : IsAdapted Z Z' π) : StructuralData S Z' (p + π) m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP hGood17 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP hGood17
  exact ⟨E, hO _ Z Z' E p π hE hDataZ⟩

theorem graded_family_transfer_of_input : gradedFamilyReduction := by
  intro scalingLaws A d n K hK σ _ _ Z Z' z g hC hz hcard
  obtain ⟨hRep, -⟩ := scalingLaws.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVariationInput, hAuxInput14, -, -, -, -, -, -, hVariationAux, -, -, -, -⟩ := scalingLaws.var
  have hsum : ∑ α, 2 * Real.exp (n * K.S.logP2 - z α) ≤ K.π := by
    calc ∑ α, 2 * Real.exp (n * K.S.logP2 - z α) ≤ ∑ _α : σ, 2 * Real.exp (n * K.S.logP2 - K.hXAux) :=
          Finset.sum_le_sum fun α _ => by
            have := hz α
            gcongr
      _ = (Fintype.card σ : ℝ) * (2 * Real.exp (n * K.S.logP2 - K.hXAux)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K.Q : ℝ) ^ 15 * (2 * Real.exp (n * K.S.logP2 - K.hXAux)) := by
          have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
          have := Real.exp_pos (n * K.S.logP2 - K.hXAux)
          gcongr
      _ = 2 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.S.logP2 - K.hXAux) := by ring
      _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.logP2 - K.hXAux) := by
          have h₁ := hK.hundred_mul_q_pow_le_of_lt_real (i := 15) (j := 60) (by norm_num)
          have h₂ := hK.prime_pow_real_pos 15
          have h₃ := Real.exp_pos (n * K.S.logP2 - K.hXAux)
          gcongr
          linarith
      _ ≤ K.π := hK.piBound2.2.2
  have hπ := hK.piBound2.1
  have h₀ := hRep K.S Z z 0 hC
  have h₁ : StructuralData K.S Z K.π 0 := graded_family_mono_parameter hVariationAux K.S h₀ (by linarith)
  refine ⟨h₁, graded_family_mono_parameter hVariationAux K.S h₁ (by linarith), fun hZ' => ?_⟩
  exact graded_family_mono_parameter hVariationAux K.S (graded_family_of_adapted hVariationInput K.S (graded_family_rename hAuxInput14 K.S h₁ hC.1 g) hZ') (by linarith)

end ArithmeticCore.E.InfiniteDepthScaling
