/- Reading edition
Computes iterated derivations of quotients A/Δᵏ evaluated at a generic point, showing each
step remains an explicit polynomial expression divided by a higher power of Δ.
-/

import P.ExplicitBounds.D.DifferentialQuotientNumeratorIdentity

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

private theorem foldl_derivation_eval_eq (M : BoundedMonicModel K δ Λ) (ι : K →+* AlgNumbers) (filtration6 :
    DifferentialFunctionFieldChart Ω) (y : Ω)
    (hM : M.PresentsFunctionField ι filtration6 y)
    (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) => (p.1 : Ω) * evalBivariate ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y
        (.C M.R) * filtration6.d u +
        (p.2 : Ω) * filtration6.d (evalBivariate ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y (.C M.R)) * u)
        (evalBivariate ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y A / evalBivariate
            ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y
            (.C M.Δ) ^ (k + 1)) =
      evalBivariate ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y (iterateModelDifferential M l A k) /
        evalBivariate ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y (.C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [iterateModelDifferential]
  | cons p l ih =>
    rw [List.foldl_cons, weighted_derivative_quotient_eq M ι filtration6 y hM, ih]
    simp only [iterateModelDifferential, List.foldl_cons, List.length_cons]
    congr 2
    omega
theorem iterated_derivation_eval_eq (M : BoundedMonicModel K δ Λ) (ι : K →+* AlgNumbers) (filtration6 :
    DifferentialFunctionFieldChart Ω) (y : Ω)
    (hM : M.PresentsFunctionField ι filtration6 y)
    (N m : ℕ) (A : (𝓞 K)[X][X]) :
    filtration6.iteratedWeightedDerivative (evalBivariate ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y (.C M.R)) N m
        (evalBivariate ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y A / evalBivariate
            ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y
            (.C M.Δ)) =
      evalBivariate ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y (modelDifferentialBlock M N m A) /
        evalBivariate ((algebraMap AlgNumbers Ω).comp ι) filtration6.t y (.C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length =
      N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := foldl_derivation_eval_eq M ι filtration6 y hM ((List.range N).flatMap fun e => (List.range m).map fun i =>
      (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end ArithBounds.FunctionFieldReduction
