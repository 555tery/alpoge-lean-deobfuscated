/- Reading edition
States that conjugation composes, preserves preperiodic counts, exists for every matrix,
and that three distinct preperiodic points can be moved to zero, one and infinity.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions
public import P.Arithmetic.B.BasicPreperiodicProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def ConjugationComposes : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g h : HomogeneousMap2 F δ) (M N : GL (Fin 2) F), f.IsConjugateBy g M →
      g.IsConjugateBy h N → f.IsConjugateBy h (N * M)

def PreperiodicUnderConjugation : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : HomogeneousMap2 F δ) (M : GL (Fin 2) F), f.IsConjugateBy g M →
    ∀ x, g.isPreperiodic ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) ↔ f.isPreperiodic x

def CountInvariantUnderConjugation : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : HomogeneousMap2 F δ) (M : GL (Fin 2) F) (B : ℕ), f.IsConjugateBy g M →
      (g.preperiodicCountAtMost B ↔ f.preperiodicCountAtMost B)

def CountConjugationReduction : Prop := PreperiodicUnderConjugation → PreperiodicScaleInvariant → CountInvariantUnderConjugation

def ConjugateExists : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (M : GL (Fin 2) F),
    ∃ g : HomogeneousMap2 F δ, f.IsConjugateBy g M

def NormalizeThreePreperiodic : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (a b c : Fin 2 → F), f.isPreperiodic a → f.isPreperiodic b →
    f.isPreperiodic c → wedge3 a b ≠ 0 → wedge3 a c ≠ 0 → wedge3 b c ≠ 0 →
      ∃ (g : HomogeneousMap2 F δ) (M : GL (Fin 2) F), f.IsConjugateBy g M ∧ g.PreperiodicAtStandardPoints

def ThreePointNormalizationReduction : Prop := ConjugateExists → PreperiodicUnderConjugation → PreperiodicScaleInvariant →
    NormalizeThreePreperiodic

end ArithmeticCore.UniformDegreeBound2
