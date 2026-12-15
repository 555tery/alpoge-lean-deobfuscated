/- Reading edition
Defines degree-D exponent sets and states their count, Macaulay-type spanning, adjugate
representation, adjugate height and monomial height lemmas, which together give a height
lower bound for zero-free homogeneous systems.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.MapsToProj

open NumberField Height MvPolynomial Module

def degreeExponents3 (q D : ℕ) : Finset (Fin q →₀ ℕ) :=
  (Finset.Nat.antidiagonalTuple q D).map Finsupp.equivFunOnFinite.symm.toEmbedding

def DegreeExponentCount : Prop :=
  ∀ q D : ℕ, (∀ μ : Fin q →₀ ℕ, μ ∈ degreeExponents3 q D ↔ μ.degree = D) ∧ (0 < q → (degreeExponents3 q D).card ≤ (D + 1) ^ (q - 1))

def HomogeneousSpanOfNoCommonZero : Prop :=
  EffectiveNullstellensatz → ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (f : ι → MvPolynomial (Fin q) F),
    0 < q → (∀ a, (f a).IsHomogeneous m) →
    (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous (nullstellensatzDegreeBound q m) →
      g ∈ Submodule.span F (Set.range fun p : degreeExponents3 q (nullstellensatzDegreeBound q m - m) × ι => monomial p.1.1 1 * f p.2)

def ExistsNonsingularSelection : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F), (∀ b, (e b).IsHomogeneous D) →
    (∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) →
    ∃ selectionMatrix : degreeExponents3 q D → β, (Matrix.of fun μ ν : degreeExponents3 q D => (e (selectionMatrix μ)).coeff ν).det ≠ 0

def AdjugateRepresentation : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F) (selectionMatrix : degreeExponents3 q D → β),
    (∀ b, (e b).IsHomogeneous D) → ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D →
      C (Matrix.of fun μ ν : degreeExponents3 q D => (e (selectionMatrix μ)).coeff ν).det * g =
        ∑ μ, C (Matrix.vecMul (fun ν : degreeExponents3 q D => g.coeff ν)
          (Matrix.of fun μ ν : degreeExponents3 q D => (e (selectionMatrix μ)).coeff ν).adjugate μ) * e (selectionMatrix μ)

def AdjugateHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S κ : Type) [Fintype S] [DecidableEq S] [Fintype κ] (M : Matrix S S F)
    (c : κ → F), (∀ i j, M i j = 0 ∨ ∃ k, M i j = c k) → M.det ≠ 0 →
    logHeight (fun p : S × S => M.adjugate p.1 p.2) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) * logHeight c + 2 * finrank ℚ F * (Fintype.card S : ℝ) ^ 2

def HomogeneousMonomialHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q D : ℕ) (x : Fin q → F),
    logHeight (fun μ : degreeExponents3 q D => eval x (monomial μ.1 (1 : F))) ≤ D * logHeight x

def HeightLowerBoundAssembly : Prop :=
  EffectiveNullstellensatz → DegreeExponentCount → HomogeneousSpanOfNoCommonZero → ExistsNonsingularSelection →
      AdjugateRepresentation → AdjugateHeightBound → HomogeneousMonomialHeightBound →
    homogeneousImageHeightLowerBound

end ArithmeticCore.WeightedCopyFamily.MapsToProj
