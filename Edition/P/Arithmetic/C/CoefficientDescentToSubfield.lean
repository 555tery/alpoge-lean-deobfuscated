/- Reading edition
States coprimality of the two forms, uniqueness of proportional syzygies, rescaling of
kernel vectors into subfields, and descent of map coefficients when preperiodic parameters
lie in a subfield.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions
public import P.Arithmetic.B.BasicPreperiodicProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def BinaryFormVanishing : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (D : MvPolynomial (Fin 2) F), D.IsHomogeneous n → ∀ x : Fin (n + 1) → Fin 2 → F,
    pairwiseNonproportional x → (∀ k, eval (x k) D = 0) → D = 0

def FormsRelativelyPrime : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ), IsRelPrime (f.form 0) (f.form 1)

def ProportionalSyzygyUnique : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (P₀ P₁ : MvPolynomial (Fin 2) F), P₀.IsHomogeneous δ →
    P₁.IsHomogeneous δ → P₀ * f.form 1 = P₁ * f.form 0 → ∃ a : F, P₀ = C a * f.form 0 ∧ P₁ = C a * f.form 1

def CoprimeImpliesSyzygyUnique : Prop := FormsRelativelyPrime → ProportionalSyzygyUnique

def KernelVectorRescalesIntoSubfield : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (m n : ℕ) (A : Matrix (Fin m) (Fin n) E) (v : Fin n → F), v ≠ 0 →
    (A.map (E.subtype : E →+* F)).mulVec v = 0 → (∀ w, (A.map (E.subtype : E →+* F)).mulVec w = 0 → ∃ a : F, w = a • v) →
      ∃ c : F, c ≠ 0 ∧ ∀ i, c * v i ∈ E

def CoefficientsDescendToSubfield : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (δ : ℕ) (f : HomogeneousMap2 F δ), (∀ t : F, f.isPreperiodic ![t, 1] → t ∈ E) →
    ¬ f.preperiodicCountAtMost (2 * δ + 2) → ∃ c : F, c ≠ 0 ∧ ∀ e m, c * (f.form e).coeff m ∈ E

def CoefficientDescentReduction : Prop :=
  LiftNonvanishing → PreperiodicForwardInvariant → BinaryFormVanishing → ProportionalSyzygyUnique →
      KernelVectorRescalesIntoSubfield → CoefficientsDescendToSubfield

end ArithmeticCore.UniformDegreeBound2
