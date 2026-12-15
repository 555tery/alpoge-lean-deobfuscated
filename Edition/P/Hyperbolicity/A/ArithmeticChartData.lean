/- Reading edition
Defines compatibility conditions between two projective models and the data of homogeneous
generators whose rescalings span the preserved derivation fields and dual forms on each
affine chart.
-/

import P.Hyperbolicity.T.TwistedDerivationsOnCharts

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure ProductCompatibility {s : ℕ} (Y₀ Y : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) : Prop where
  trdeg : HasTrdeg2 k K n
  homogeneous : ∀ l, (g l).IsHomogeneous d
  smooth : ∀ b, Algebra.Smooth k (Y.chart2 b)
  hChartLe2 : ∀ b, Y₀.chart2 (b₀ b) ≤ Y.chart2 b
  nonempty_local_of_prime : ∀ b (q : PrimeSpectrum (Y.chart2 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), IsLocalParameterSystem Y₀ Y g d (b₀ b) b q z a l

abbrev fieldsOn {s : ℕ} (Y₀ Y : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.chart2 b) (TwistedDerivation k K) :=
  preservingFields Y b (chartFunctionSpan Y₀ Y g d (b₀ b) b)

abbrev dualLatticeAt {s : ℕ} (Y₀ Y : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.chart2 b) (Module.Dual K (TwistedDerivation k K)) :=
  dualSubmodule2 Y b (fieldsOn Y₀ Y g d b₀ b)

structure DualLatticeSpanData {s : ℕ} (Y₀ Y : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) where
  R : ℕ
  P : ℕ
  S : ℕ
  e : ℕ
  kf : ℕ
  eB : ℕ
  ν : Fin R → TwistedDerivation k K
  ω : Fin P → Module.Dual K (TwistedDerivation k K)
  β : Fin S → K
  σ : Fin R → Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k
  θ : Fin R → Fin P → MvPolynomial (Fin (Y.M + 1)) k
  u : Fin P → MvPolynomial (Fin (Y.M + 1)) k
  B : Fin S → MvPolynomial (Fin (Y.M + 1)) k
  hOneLeE7 : 1 ≤ e
  heBPos : 1 ≤ eB
  hSigmaHom : ∀ i l, (σ i l).IsHomogeneous e
  hThetaHom : ∀ i a, (θ i a).IsHomogeneous (e + kf)
  hUHom : ∀ a, (u a).IsHomogeneous (kf + 1)
  hBHom : ∀ l, (B l).IsHomogeneous eB
  hSigmaEval2 : ∀ i l, aeval Y.x (σ i l) = twistedApply (ν i) (Y.x l)
  hThetaEval3 : ∀ i a, aeval Y.x (θ i a) = ω a (ν i)
  hUEval3 : ∀ a, aeval Y.x (u a) = ω a (0, 1)
  hBEval : ∀ l, aeval Y.x (B l) = β l
  hSpanNu : ∀ b, fieldsOn Y₀ Y g d b₀ b =
    Submodule.span (Y.chart2 b) (Set.range fun i => (Y.x b ^ (e - 1))⁻¹ • ν i)
  hSpanOmega : ∀ b, dualLatticeAt Y₀ Y g d b₀ b =
    Submodule.span (Y.chart2 b) (Set.range fun a => (Y.x b ^ (kf + 1))⁻¹ • ω a)
  hSpanBeta : ∀ b, chartFunctionSpan Y₀ Y g d (b₀ b) b =
    Submodule.span (Y.chart2 b) (Set.range fun l => (Y.x b ^ eB)⁻¹ • β l)
  eval_pairing_cancels : ∀ i l, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
    (∀ l', (A l').IsHomogeneous (e - 1)) ∧
      aeval Y.x (∑ j, σ i j * pderiv j (B l)) = aeval Y.x (∑ l', A l' * B l')

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
