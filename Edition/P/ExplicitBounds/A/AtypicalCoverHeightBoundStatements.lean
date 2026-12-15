/- Reading edition
Defines monic homogeneous polynomial data over bivariate forms, coefficient height sums
and an admissibility condition, then states and derives existence and computability of
height bounds for points on such atypical covers.
-/

import P.ExplicitBounds.C.ComputabilityOfExplicitCurveBounds

noncomputable section

namespace ArithBounds.Curves2.AtypicalCovers

open NumberField Polynomial

section
variable {F : Type} [Field F]

structure IsMonicHomogeneousForm (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

noncomputable def normOfAdjoinRoot (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)

noncomputable def coeffPartialDeriv (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) :
    (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

noncomputable def twistedDerivation2 (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * coeffPartialDeriv 0 G + C (MvPolynomial.C β) * coeffPartialDeriv 1 G +
    C lm * derivative G

structure AdmissibleCoverData (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : IsMonicHomogeneousForm a N G
  lam : lm.IsHomogeneous (a - 1)
  geometricallyIrreducible : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ normOfAdjoinRoot G (derivative G) →
    h ∣ normOfAdjoinRoot G (twistedDerivation2 G α β lm) → h.totalDegree + 2 * N < a * N * (N - 1)

end

section
variable {F : Type} [Field F]
variable [NumberField F]

noncomputable def coeffHeightSum (P : MvPolynomial (Fin 2) F) : ℝ :=
  ∑ m ∈ P.support, StatementData.ht (P.coeff m)

noncomputable def polyHeightSum (G : (MvPolynomial (Fin 2) F)[X]) : ℝ :=
  ∑ i ∈ G.support, coeffHeightSum (G.coeff i)

end

section

def UniformPointHeightBound (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F),
    AdmissibleCoverData a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    StatementData.ht t ≤ A * (1 + polyHeightSum G + StatementData.ht α + StatementData.ht β + coeffHeightSum lm +
      Real.log |(discr F : ℝ)|)

def existsAtypicalCoverBound : Prop := ∀ a N d : ℕ, ∃ A : ℝ, UniformPointHeightBound a N d A

def computableAtypicalCoverBound : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, UniformPointHeightBound a N d (A (a, N, d))

theorem atypical_bound_of_explicit {a N d : ℕ} {A : ℝ} (h : ArithmeticCore.D.weightedCurveHeightBound a N d A) :
    UniformPointHeightBound a N d A :=
  fun F _ _ hd G α β lm hD ↦
    h F hd G α β lm
      ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.geometricallyIrreducible, hD.R⟩

theorem bounds_exist_of_statement (h : ArithmeticCore.D.weightedCurveHeightBoundExists) : existsAtypicalCoverBound :=
  fun a N d ↦ (h a N d).imp fun _ ↦ atypical_bound_of_explicit

theorem computable_bounds_of_statement (h : ArithmeticCore.D.computableWeightedCurveHeightBound) : computableAtypicalCoverBound :=
  let ⟨A, hA, hc⟩ := h
  ⟨fun q ↦ A q.1 q.2.1 q.2.2, hA, fun a N d ↦ atypical_bound_of_explicit (hc a N d)⟩

end

theorem atypical_cover_bounds_exist : existsAtypicalCoverBound :=
  bounds_exist_of_statement auxiliary_arithmetic_input

theorem atypical_cover_bounds_computable : computableAtypicalCoverBound :=
  computable_bounds_of_statement exists_computable_bound_function

end ArithBounds.Curves2.AtypicalCovers
