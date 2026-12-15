/- Reading edition
States finiteness of attained sizes below a bound and that maps with at least three
preperiodic points admit a size-minimal normalized conjugate.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions
public import P.Arithmetic.B.BasicPreperiodicProperties
public import P.Arithmetic.C.ConjugationInvariance
public import P.Arithmetic.U.UniformBoundAssemblyStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def FiniteBoundedMapHeightValues : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (X : ℝ), {s : ℝ | s ≤ X ∧ ∃ g : HomogeneousMap2 F δ, g.size = s}.Finite

def ExistsMinimalConjugate : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : HomogeneousMap2 F δ), ¬ f.preperiodicCountAtMost 2 →
    ∃ (g : HomogeneousMap2 F δ) (M : GL (Fin 2) F), f.IsConjugateBy g M ∧ isSizeMinimal g

def MinimalConjugateReduction : Prop := FiniteBoundedMapHeightValues → NormalizeThreePreperiodic →
    ConjugationComposes → ExistsMinimalConjugate

def MinimalCaseReduction : Prop := CountInvariantUnderConjugation → ExistsMinimalConjugate → MinimalCaseSuffices

end ArithmeticCore.UniformDegreeBound2
