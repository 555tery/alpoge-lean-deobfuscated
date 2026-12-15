/- Reading edition
Uses valuation and approximation hypotheses to find a single element of a Dedekind
subalgebra matching finitely many prescribed values up to a common scaling factor.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace approximation_from_scaled_estimates

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem inv_mem_of_not_mem2 {P : ValuationSubring K} {x : K} (h : x ∉ P) : x⁻¹ ∈ P :=
  (P.mem_or_inv_mem x).resolve_left h

theorem adjoin_subset_valuation_subring {s : Set K} (P : ValuationSubring K) (hP : Over F P) (hs : s ⊆ P) :
    (Algebra.adjoin F s : Set K) ⊆ P := by
  let B : Subalgebra F K := { P.toSubring with algebraMap_mem' := hP }
  exact Algebra.adjoin_le (S := B) hs

theorem exists_simultaneous_approximation (hValuationCriterion : DedekindOverringProperties) (hPa : ApproximationConditions) (D : Subalgebra F K) (hD : IsAffineDedekindModel D)
    (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K) (hc : c ≠ 0)
    (hS : ∀ P ∈ S, (D : Set K) ⊆ P) (ha : ∀ P ∈ S, a P ∈ P) (hc' : ∀ P ∈ S, c⁻¹ ∈ P) :
    ∃ f ∈ D, ∀ P ∈ S, c * (f - a P) ∈ P := by
  have : IsDedekindDomain D.toSubring := hD.isDedekind
  have : IsFractionRing D.toSubring K := hD.fraction
  obtain ⟨f, hf₁, hf₂⟩ := hPa K D.toSubring inferInstance inferInstance S a c hS
  refine ⟨f, ?_, hf₁⟩
  have hmem := (hValuationCriterion K D.toSubring inferInstance inferInstance).1 D.toSubring le_rfl f
    (fun W hW => by
      by_cases h : W ∈ S
      · have e : f = c⁻¹ * (c * (f - a W)) + a W := by field_simp; ring
        rw [e]
        exact add_mem (mul_mem (hc' W h) (hf₁ W h)) (ha W h)
      · exact hf₂ W h hW)
  exact hmem

end approximation_from_scaled_estimates

theorem approximation_from_scaled_estimates : PoleApproximationOfGenericFiber := by
  classical
  intro hReductionInput4 hPl hValuationCriterion hPa hCA M Γ Q A ψ hA hψ
  have hExt2 : IsOneVariableFunctionField M.F M.K := M.function.1
  have hPsiInv : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  have hPsiNonneg : ψ ≠ 0 := by
    rintro rfl
    exact hψ (isAlgebraic_zero)
  obtain ⟨hcov, hsub, -, -, -⟩ := hReductionInput4 M.F M.K hExt2 ψ⁻¹ hPsiInv
  have hfin := (hPl M.F M.K hExt2).1 ψ
  constructor
  · intro b hb
    obtain ⟨ch, hch, hle, -⟩ := hA.chart2
    obtain ⟨hD, -, hDiffAux3⟩ := hCA M ch hch
    have hFinite : {P : ValuationSubring M.K | Over M.F P ∧ (A : Set M.K) ⊆ P ∧ ψ ∉ P}.Finite :=
      hfin.subset fun P h => ⟨h.1, h.2.2⟩
    obtain ⟨f, hDeg4, hf⟩ := approximation_from_scaled_estimates.exists_simultaneous_approximation hValuationCriterion hPa _ hD hFinite.toFinset (fun _ => b) ψ hPsiNonneg
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact approximation_from_scaled_estimates.adjoin_subset_valuation_subring P hP.1 fun x hx => hP.2.1 (hle hx))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (approximation_from_scaled_estimates.inv_mem_of_not_mem2 hP.2.2) hb)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact approximation_from_scaled_estimates.inv_mem_of_not_mem2 hP.2.2)
    obtain ⟨a', ha', hfa2⟩ := (hDiffAux3 f).1 hDeg4
    refine ⟨a', ha', a' • f, hle hfa2, fun P hP hAAux hPsiAux12 => ?_⟩
    have hPIn : P ∈ hFinite.toFinset := (Set.Finite.mem_toFinset _).2 ⟨hP, hAAux, hPsiAux12⟩
    have hc : algebraMap M.O M.K a' ∈ P := by
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
      exact hP _
    have e : ψ * (a' • b - a' • f) = -(algebraMap M.O M.K a') * (ψ * (f - b)) := by
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [e]
    exact mul_mem (neg_mem hc) (hf P hPIn)
  · intro a c y hc hca
    let ap : ValuationSubring M.K → M.K := fun P =>
      if (A : Set M.K) ⊆ P then a else algebraMap M.F M.K y
    have hu0 : algebraMap M.F M.K (algebraMap M.O M.F c) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap M.F M.K).injective,
        map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)]
      exact hc
    obtain ⟨b, hMul3, hb⟩ := approximation_from_scaled_estimates.exists_simultaneous_approximation hValuationCriterion hPa _ hcov.1 hfin.toFinset ap ψ hPsiNonneg
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (approximation_from_scaled_estimates.inv_mem_of_not_mem2 hP.2))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        simp only [ap]
        split_ifs with hAAux
        · have e : a = (algebraMap M.F M.K (algebraMap M.O M.F c))⁻¹ * (c • a) := by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
              inv_mul_cancel₀ hu0, one_mul]
          rw [e, ← map_inv₀]
          exact mul_mem (hP.1 _) (hAAux hca)
        · exact hP.1 y)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact approximation_from_scaled_estimates.inv_mem_of_not_mem2 hP.2)
    refine ⟨b, hMul3, fun P hP hAAux hPsiAux12 => ?_, fun P hP hAAux hPsiAux12 => ?_⟩
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, hPsiAux12⟩)
      simpa [ap, hAAux] using h
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, hPsiAux12⟩)
      simpa [ap, hAAux] using h

end ArithmeticCore.SmoothCurveData
