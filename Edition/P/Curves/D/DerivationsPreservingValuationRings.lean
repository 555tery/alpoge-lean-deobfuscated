/- Reading edition
Shows that a derivation preserving a valuation ring evaluates differential forms over that
ring inside it, then applies this criterion to component germs.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace component_derivation_preserves_forms

theorem lift_differential_mem_valuation {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (P : ValuationSubring K) (hF : ∀ c : F, algebraMap F K c ∈ P) (hδ : ∀ f ∈ P, δ f ∈ P)
    {ω : Ω[K⁄F]} (hω : ω ∈ formsOn2 F (P : Set K)) : δ.liftKaehlerDifferential ω ∈ P := by
  unfold formsOn2 at hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem hc (hδ u hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul K a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hF a) hx

end component_derivation_preserves_forms

theorem component_derivation_preserves_forms : DifferentialReductionOfChartReduction := by
  intro hGerm4 hExistsDelta M Γ s z hs
  simp only [regularFormsAtAllValuationRings, Submodule.mem_iInf]
  intro Q hQ
  obtain ⟨A, hA⟩ := hGerm4 M Γ Q hQ
  obtain ⟨c, hc, hMemA, -⟩ := hA.chart2
  have hVAux4 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (hMemA hx)
  obtain ⟨-, hNotMem, -⟩ := M.atlas.chart2 c hc
  obtain ⟨δ, -, -, hDeltaInv, -, hReductionBound⟩ := hExistsDelta M Γ ⟨c.2, hVAux4 hNotMem⟩ c hc hVAux4 rfl
  obtain ⟨f', hf', hDz⟩ := hReductionBound z
  have hsA : s.1 * f'.1 ∈ A := by
    obtain ⟨a, ha, hAbsLe⟩ := hA.normal (s.1 * f'.1) (fun P hP hAAux => by
      simp only [regularFormsAtAllValuationRings, Submodule.mem_iInf] at hs
      have h1 := component_derivation_preserves_forms.lift_differential_mem_valuation δ P hP (hDeltaInv P hP (fun x hx => hAAux (hMemA hx)))
        (hs P hP)
      rwa [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, ← hf',
        smul_eq_mul] at h1)
    exact hA.saturated _ (mul_mem s.2 f'.2) a ha hAbsLe
  rw [hDz, smul_smul, ← map_mul]
  apply Submodule.subset_span
  refine ⟨Γ.ρ (s * f'), ?_, Γ.ρ ⟨c.2, hVAux4 hNotMem⟩, ?_, rfl⟩
  · rw [← hA.image]; exact ⟨s * f', hsA, rfl⟩
  · rw [← hA.image]; exact ⟨_, hMemA hNotMem, rfl⟩

end ArithmeticCore.SmoothCurveData
