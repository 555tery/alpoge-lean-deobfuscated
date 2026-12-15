/- Reading edition
Uses a local logarithmic sum bound to give exponential lower bounds for selected basis
scales whenever the datum size is sufficiently small relative to J.
-/

module
public import P.Arithmetic.B.BranchScalingUniformSizeLowerBound
public import P.Arithmetic.F.FiniteChartPairSelectionPatterns

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω : Type}

theorem ReducedBasisFamily.exists_small_size_imp_scale_lower_bound (hPAux2 : LocalLogSumBound) (hs :
    s.Admissible5) (V : ReducedBasisFamily hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨PluricanonicalIndex.fourfoldDegree s.σ.g s.σ.two_le, a⟩ := by
  classical
  obtain ⟨R, A, ρ₁, hRho6, hFourK⟩ := V.exists_uniform_scaling_parameters hδ
  rcases isEmpty_or_nonempty Ω with hOmegaPos | ⟨⟨pt0⟩⟩
  · exact ⟨1, one_pos, fun o => isEmptyElim o⟩
  have root : Fin s.β.r := ⟨0, by have := (V.C pt0).two_le; omega⟩
  have hMemAll : ∀ o, ((V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨PluricanonicalIndex.fourfoldDegree s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o))) →
      ∃ (τ : ChartPairPattern s R) (hτ : τ.HasNondegenerateShiftChains root),
        Nonempty ((V.C o).BranchScalingData (τ.toSelection A root hτ) (V.lam o) (δ * V.J o)) := by
    rintro o ⟨hs, a, ha⟩
    obtain ⟨U, q, h⟩ := hFourK o hs
    exact h.exists_shift_chain_witness hT ha.le root
  choose τ hτ hF using hMemAll
  let σ : Ω → Option (ChartPairPattern s R) := fun o =>
    if h : (V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨PluricanonicalIndex.fourfoldDegree s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) then some (τ o h) else none
  refine exists_uniform_threshold_of_finite2 σ
    (P := fun ρ o => (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨PluricanonicalIndex.fourfoldDegree s.σ.g s.σ.two_le, a⟩) ?_ ?_
  · intro ρ ρ' o _ hle hP hs
    exact hP (hs.trans (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (V.one_le_bound3 o))))
  rintro (_ | t)
  · refine ⟨ρ₁, hRho6, fun o ho hs a => ?_⟩
    by_contra hlt
    have hb : (V.X o).size ≤ ρ₁ * V.J o ∧
        ∃ a, V.lam o ⟨PluricanonicalIndex.fourfoldDegree s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) :=
      ⟨hs, a, not_le.1 hlt⟩
    simp [σ, hb] at ho
  by_cases ht : t.HasNondegenerateShiftChains root
  swap
  · refine ⟨1, one_pos, fun o ho => ?_⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    cases Option.some_inj.1 ho
    exact absurd (hτ o hb) ht
  have key : ∀ o : {o // σ o = some t},
      Nonempty ((V.C o.1).BranchScalingData (t.toSelection A root ht) (V.lam o.1) (δ * V.J o.1)) := by
    rintro ⟨o, ho⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    obtain rfl := Option.some_inj.1 ho
    exact hF o hb
  obtain ⟨ρ, hρ, hlt⟩ := (V.comap2 (Subtype.val : {o // σ o = some t} → Ω)).exists_size_lower_bound_of_scaling hPAux2 hs
    (t.toSelection A root ht) rfl (fun _ => rfl) hδ fun o => Classical.choice (key o)
  exact ⟨ρ, hρ, fun o ho hs => absurd hs (not_le.2 (hlt ⟨o, ho⟩))⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
