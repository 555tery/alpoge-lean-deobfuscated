/- Reading edition
Defines conjugation-symmetric scale weights, lattice-generated sets, agreement sets, and
the resulting tensor norm on pairs of spaces linked by a semilinear transport, plus
quantification over transport data.
-/

import P.Arithmetic.D.DegenerationBoundsForCurveFamilies
import P.Arithmetic.C.CurveFunctionFieldStatementCatalog

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module IntermediateField
open scoped NNReal Classical

def IsBasePointFree {k F : Type} [Field k] [Field F] [Algebra k F] (U : Submodule k F) (E : Divisor2 k F) : Prop :=
  U ≤ riemannRochSpace2 k E ∧ ∀ P : Place5 k F, ∃ u ∈ U, u ≠ 0 ∧ P.order3 u = -E P

structure AdmissibleFramePair {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (X : Frame k F)
    (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')) : Prop where
  genus2 : genus2 k F = g ∧ genus2 k F' = g
  pairwise_first_rows_independent : IsEmpty (F ≃ₐ[k] F')
  le : U ≤ (X.R 2 0).prod (X'.R 2 0)
  inj : ∀ u ∈ U, u.1 = 0 ∨ u.2 = 0 → u = 0

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : FiniteIntermediateField L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)

def symmetricScale (b : NormalizedPlace L t) : ℝ := if ∀ c ∈ N.1, b.1 (σ c) = b.1 c then b.positiveOrderInf N else 0

variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def intermediateFieldSpan (e : Fin r → V) : Set V := {v | ∃ g : Fin r → Ω, (∀ i, g i ∈ N.1) ∧ v = ∑ i, g i • e i}

structure SemilinearGraphData (j : V ≃+ V') (ν : NormalizedPlace L t → V → ℝ≥0) (ν' : NormalizedPlace L t → V' → ℝ≥0) (e : Fin r → V) : Prop where
  move_agreeOn : ∃ c ∈ N.1, σ c ≠ c
  hFixed66 : ∀ (c : Ω) v, j (c • v) = σ c • j v
  conj : ∀ b b', b.IsPullbackBy σ b' → ∀ v, ν' b (j v) = ν b' v
  ind : LinearIndependent Ω e
  degreeSub : HasGaloisOrthonormalBasis ν (.span Ω (Set.range e))
  independence : IsGaloisEquivariantNormFamily N ν e
  value : ∀ b, ∀ v ∈ intermediateFieldSpan N e, ∃ c ∈ N.1, ν b v = b.1 c

def graphBallUnion (j : V ≃+ V') (ν : NormalizedPlace L t → V → ℝ≥0) (ν' : NormalizedPlace L t → V' → ℝ≥0) (e : Fin r → V) (b : NormalizedPlace L t) :
    Set (V × V') :=
  {p | p.1 ∈ intermediateFieldSpan N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1} ∪
    {p | p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
      (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) ≤ Real.exp (-symmetricScale N σ b)}

def pairTensorNorm (j : V ≃+ V') (ν : NormalizedPlace L t → V → ℝ≥0) (ν' : NormalizedPlace L t → V' → ℝ≥0) (e : Fin r → V) (b : NormalizedPlace L t) :
    V × V' → ℝ≥0 := spanGauge b.1 (graphBallUnion N σ j ν ν' e b)

def both (Ω : Type) [Field Ω] [Module Ω V] [Module Ω V'] (j : V ≃+ V') (e : Fin r → V) : Submodule Ω (V × V') :=
  (Submodule.span Ω (Set.range e)).prod (.span Ω (Set.range (j ∘ e)))

def ForAllTransportData (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (_ : FiniteIntermediateField L t) (_ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (_ : V ≃+ V')
    (_ : NormalizedPlace L t → V → ℝ≥0) (_ : NormalizedPlace L t → V' → ℝ≥0), (Fin r → V) → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ (N : FiniteIntermediateField L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (j : V ≃+ V') ν ν'
    (e : Fin r → V), SemilinearGraphData N σ j ν ν' e → p L Ω t N σ V V' r j ν ν' e

end ArithmeticCore.ValuedFunctionFields.Pair
