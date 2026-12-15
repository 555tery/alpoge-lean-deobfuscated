/- Reading edition
Expresses the result of applying N times m differential steps to A divided by Δ as a
transformed numerator divided by Δ raised to N times m plus one.
-/

import P.Arithmetic.D.DifferentialNumeratorStepIdentity

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

private theorem foldl_eq_iterated_differential_quotient (M : ImportedModel K δ Λ) (ι : K →+* AlgNumbers)
    (ApproximableFamily : SaturatedFiltration Ω) (y : Ω) (hM : M.ForGenericSequence ι ApproximableFamily y)
    (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) => (p.1 : Ω) * value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y
        (.C M.R) * ApproximableFamily.d u +
        (p.2 : Ω) * ApproximableFamily.d (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.R)) * u)
        (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y A / value2 ((algebraMap AlgNumbers
            Ω).comp ι) ApproximableFamily.t y (.C M.Δ) ^ (k + 1)) =
      value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (iterateFilterNumerator M l A k) /
        value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [iterateFilterNumerator]
  | cons p l ih =>
    rw [List.foldl_cons, differential_step_eq_model_step_quotient M ι ApproximableFamily y hM, ih]
    simp only [iterateFilterNumerator, List.foldl_cons, List.length_cons]
    congr 2
    omega
theorem pole_clearing_eq_model_block_quotient (M : ImportedModel K δ Λ) (ι : K →+* AlgNumbers) (ApproximableFamily :
    SaturatedFiltration Ω) (y : Ω) (hM : M.ForGenericSequence ι ApproximableFamily y)
    (N m : ℕ) (A : (𝓞 K)[X][X]) :
    ApproximableFamily.iteratedTwistedDerivative (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.R)) N m
        (value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y A / value2 ((algebraMap AlgNumbers
            Ω).comp ι) ApproximableFamily.t y (.C M.Δ)) =
      value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (filterNumerator M N m A) /
        value2 ((algebraMap AlgNumbers Ω).comp ι) ApproximableFamily.t y (.C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length = N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := foldl_eq_iterated_differential_quotient M ι ApproximableFamily y hM ((List.range N).flatMap fun e =>
      (List.range m).map fun i => (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end ArithmeticCore.PlaneModel2
