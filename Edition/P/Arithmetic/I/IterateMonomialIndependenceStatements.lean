/- Reading edition
Defines statements linking homogeneity and coprimality of binary iterates to linear
independence of their monomial products and nonvanishing of evaluation determinants at
projectively distinct points.
-/

module
public import P.Arithmetic.B.BinaryLiftResultantAndIterates
public import P.Arithmetic.B.BasicPreperiodicProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def IterateFormEvalAgrees : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (i : ℕ) (x : Fin 2 → F) (e : Fin 2),
    eval x (f.iterateForm i e) = (f.lift^[i] x) e

def IterateFormsHomogeneous : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (i : ℕ) (e : Fin 2), (f.iterateForm i e).IsHomogeneous (δ ^ i)

def IterateFormsNoCommonNonzeroRoot : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (i : ℕ) (x : Fin 2 → AlgebraicClosure F),
    (∀ e, aeval x (f.iterateForm i e) = 0) → x = 0

def RelPrimeOfNoCommonNonzeroRoot : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D D' : ℕ), U.IsHomogeneous D → V.IsHomogeneous D' →
    (∀ x : Fin 2 → AlgebraicClosure F, aeval x U = 0 → aeval x V = 0 → x = 0) → IsRelPrime U V

def NoLowDegreePowerRelations : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D m n : ℕ) (A : Fin n → MvPolynomial (Fin 2) F),
    U.IsHomogeneous D → V.IsHomogeneous D → IsRelPrime U V → m < D → (∀ a, (A a).IsHomogeneous m) →
      ∑ a, A a * U ^ (a : ℕ) * V ^ (n - 1 - a) = 0 → ∀ a, A a = 0

def IterateMonomialsHomogeneous : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (j : ℕ) (a : Fin j → Fin δ), 1 ≤ δ →
    (f.iterateMonomial j a).IsHomogeneous (δ ^ j - 1)

def MonomialHomogeneityFromIterates : Prop := IterateFormsHomogeneous → IterateMonomialsHomogeneous

def IterateMonomialsLinearIndependent : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousMap2 F δ) (j : ℕ), 1 ≤ δ → LinearIndependent F (f.iterateMonomial j)

def MonomialIndependenceFromInputs : Prop :=
  IterateFormsHomogeneous → IterateFormsNoCommonNonzeroRoot → RelPrimeOfNoCommonNonzeroRoot → NoLowDegreePowerRelations →
      IterateMonomialsHomogeneous →
    IterateMonomialsLinearIndependent

def BinaryFormVanishingCriterion : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (P : MvPolynomial (Fin 2) F) (x : Fin (n + 1) → Fin 2 → F),
    P.IsHomogeneous n → pairwiseNonproportional x → (∀ b, eval (x b) P = 0) → P = 0

def BinaryEvaluationDetNonzero : Prop :=
  ∀ (F : Type) [Field F] (k : ℕ) (s : Fin k → MvPolynomial (Fin 2) F) (x : Fin k → Fin 2 → F), 1 ≤ k →
    (∀ a, (s a).IsHomogeneous (k - 1)) → LinearIndependent F s → pairwiseNonproportional x →
      (Matrix.of fun a b => eval (x b) (s a)).det ≠ 0

def EvaluationDetFromVanishing : Prop := BinaryFormVanishingCriterion → BinaryEvaluationDetNonzero

end ArithmeticCore.UniformDegreeBound2
