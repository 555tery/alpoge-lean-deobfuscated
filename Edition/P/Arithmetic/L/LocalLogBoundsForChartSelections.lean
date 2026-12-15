/- Reading edition
Applies a local logarithmic sum bound to valid line class charts and chart pair tables
under uniform field degree and placewise bounds on selected entries.
-/

module
public import P.Arithmetic.W.WittFiltrationWeightsAndLogSums
public import P.Arithmetic.U.UniformFrobeniusBoundForLineClasses
public import P.Arithmetic.U.UniformFrobeniusBoundForChartPairs
public import P.Arithmetic.H.HeightControlledPolynomialDescent
public import P.Arithmetic.H.HeightControlledCoefficientRing

@[expose] public section

noncomputable section

open NumberField Module
open ArithmeticCore.HeightElimination (onePlusLogAbsDiscriminant)

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {J : Ω → ℝ} {d : ℕ} {s : WeightedBasisSetup}
  {ψ φ : Type} [Finite ψ] [Finite φ]

theorem LineClassChart.negative_local_log_sum_lt2 (hPAux2 : LocalLogSumBound) (hd : ∀ o, finrank ℚ (F o) = d) (hIndexJ : ∀ o, 1 ≤ J o)
    (c : LineClassSelection s φ) (t : LineClassChart s φ (heightControlledRing F J))
    (ht : ∀ o, (t.filtrationRingMap (heightControlledRing.value2 o)).Valid2 c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), onePlusLogAbsDiscriminant (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.filtrationRingMap (heightControlledRing.value2 o)).selectiveStack c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.filtrationRingMap (heightControlledRing.value2 o)).selectiveStack c (a v), v z ≤ Real.exp (ρ * J o)) →
      negativeLocalLogSum ((t.filtrationRingMap (heightControlledRing.value2 o)).convolveMatrix c) a b < δ * J o := by
  obtain ⟨Z, hDataZ, hlift⟩ := t.exists_finite_subring_data
  obtain ⟨t', htLift⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := finite_type_closure_of_finite hDataZ
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (heightControlledRing.value2 o).comp (Subring.closure Z).subtype
  have hAux : ∀ o, t.filtrationRingMap (heightControlledRing.value2 o) = t'.filtrationRingMap (T o) := fun o => by
    rw [← htLift, LineClassChart.map_map3]
  have hSmooth : t'.Valid2 c :=
    LineClassChart.Valid2.of_jointly_injective_maps (heightControlledRing.values_jointly_detect_zero.restrict_subring _) fun o => by
      rw [← hAux]
      exact ht o
  obtain ⟨ρ, hρ, hRhoBound2⟩ := negativeLocalLogSum_lt hPAux2 (t'.constraint_coeffs_finite c) hSmooth.distinguished_factor_is_unit
    hSmooth.has_uniform_frobenius_bound hd T (fun a => heightControlledRing.mem_subsystem_iff.1 a.1.2) hIndexJ hδ
  refine ⟨ρ, hρ, fun o a b hLD hb ha => ?_⟩
  rw [hAux] at hb ha ⊢
  have hm : (t'.filtrationRingMap (T o)).convolveMatrix c = fun f => T o (t'.convolveMatrix c f) :=
      funext (t'.distinguished_factor_map c (T o))
  rw [hm]
  refine hRhoBound2 o a b hLD (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [LineClassChart.constraint_coeffs_map]
    exact ⟨z, hz, rfl⟩
  · rw [LineClassChart.constraint_coeffs_map]
    exact ⟨z, hz, rfl⟩

theorem ChartPairTables.negative_local_log_sum_lt2 (hPAux2 : LocalLogSumBound) (hT : ChartTreeHypotheses) (hd : ∀ o, finrank ℚ (F o) = d)
    (hIndexJ : ∀ o, 1 ≤ J o) (c : ChartPairSelection s ψ φ) (t : ChartPairTables s ψ φ (heightControlledRing F J))
    (ht : ∀ o, (t.filtrationRingMap (heightControlledRing.value2 o)).Valid2 c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → ψ ⊕ φ) (b : FinitePlace (F o) → ψ ⊕ φ),
      onePlusLogAbsDiscriminant (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.filtrationRingMap (heightControlledRing.value2 o)).selectiveStack c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.filtrationRingMap (heightControlledRing.value2 o)).selectiveStack c (a v), v z ≤ Real.exp (ρ * J o)) →
      negativeLocalLogSum ((t.filtrationRingMap (heightControlledRing.value2 o)).convolveMatrix c) a b < δ * J o := by
  obtain ⟨Z, hDataZ, hlift⟩ := t.exists_finite_subring_data
  obtain ⟨t', htLift⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := finite_type_closure_of_finite hDataZ
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (heightControlledRing.value2 o).comp (Subring.closure Z).subtype
  have hAux : ∀ o, t.filtrationRingMap (heightControlledRing.value2 o) = t'.filtrationRingMap (T o) := fun o => by
    rw [← htLift, ChartPairTables.map_map3]
  have hSmooth : t'.Valid2 c :=
    ChartPairTables.Valid2.of_jointly_injective_maps (heightControlledRing.values_jointly_detect_zero.restrict_subring _) fun o => by
      rw [← hAux]
      exact ht o
  obtain ⟨ρ, hρ, hRhoBound2⟩ := negativeLocalLogSum_lt hPAux2 (t'.constraint_coeffs_finite c) hSmooth.distinguished_factor_is_unit
    (hSmooth.has_uniform_frobenius_bound hT) hd T (fun a => heightControlledRing.mem_subsystem_iff.1 a.1.2) hIndexJ hδ
  refine ⟨ρ, hρ, fun o a b hLD hb ha => ?_⟩
  rw [hAux] at hb ha ⊢
  have hm : (t'.filtrationRingMap (T o)).convolveMatrix c = fun f => T o (t'.convolveMatrix c f) :=
      funext (t'.distinguished_factor_map c (T o))
  rw [hm]
  refine hRhoBound2 o a b hLD (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [ChartPairTables.constraint_coeffs_map]
    exact ⟨z, hz, rfl⟩
  · rw [ChartPairTables.constraint_coeffs_map]
    exact ⟨z, hz, rfl⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
