/- Reading edition
States the scaled-sum membership trick, homogeneous decomposition of integral elements,
and existence of weighted normalization presentations for weighted-homogeneous primes,
plus implications between them.
-/

module
public import Mathlib
public import P.AbelianHeights.I.IntegralClosureFinitenessStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

open MvPolynomial

def ScaledSumComponentMembership : Prop :=
  ∀ (k V : Type) [Field k] [Infinite k] [AddCommGroup V] [Module k V] (U : Submodule k V)
    (T : Finset ℤ) (x : ℤ → V), (∀ c : k, c ≠ 0 → ∑ i ∈ T, (c ^ i) • x i ∈ U) → ∀ i ∈ T, x i ∈ U

def IntegralHomogeneousDecomposition : Prop :=
  ∀ (σ : Type) [Fintype σ] (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ)) [𝔭.IsPrime],
    (∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭) →
    ∀ x : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭),
      IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) x →
      ∃ (h : MvPolynomial σ ℚ) (d : ℕ), h.IsWeightedHomogeneous w d ∧ h ∉ 𝔭 ∧
        ∃ (T : Finset ℕ) (s : ℕ → MvPolynomial σ ℚ), (∀ m, (s m).IsWeightedHomogeneous w m) ∧
          x = ∑ m ∈ T, algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
              (Ideal.Quotient.mk 𝔭 (s m)) /
            algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 h) ∧
          ∀ m ∈ T, IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
            (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (s m)) /
              algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 h))

def WeightedNormalizationPresentation : Prop :=
  ∀ (σ : Type) [Fintype σ] (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ)), 𝔭.IsPrime →
    (∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭) →
    ∃ (η : Type) (_ : Fintype η) (wt : η → ℕ) (J : Ideal (MvPolynomial (σ ⊕ η) ℚ)),
      J.IsPrime ∧ J.comap (rename Sum.inl) = 𝔭 ∧
      (∀ P ∈ J, ∀ m, weightedHomogeneousComponent (Sum.elim w wt) m P ∈ J) ∧
      (∀ y, ∃ q : Polynomial (MvPolynomial σ ℚ), q.Monic ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) ∧
      (∀ y, ∃ P Q : MvPolynomial σ ℚ, Q ∉ 𝔭 ∧
        X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ J) ∧
      IsIntegrallyClosed (MvPolynomial (σ ⊕ η) ℚ ⧸ J)

def HomogeneousDecompositionOfPrereqs : Prop :=
  integralClosureFiniteNormalStatement → ScaledSumComponentMembership → IntegralHomogeneousDecomposition

def NormalizationPresentationOfPrereqs : Prop :=
  integralClosureFiniteNormalStatement → IntegralHomogeneousDecomposition → WeightedNormalizationPresentation

end ArithmeticCore.AbelianHeights2.Growth4
