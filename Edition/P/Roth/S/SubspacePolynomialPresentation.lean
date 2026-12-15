/- Reading edition
Defines variable and equation indices for a polynomial presentation built from matrix
rows, signed maximal minors, complementary block products and distinguished variables.
-/

module
public import P.Roth.O.OrthogonalVectorHeightStatements
public import P.Arithmetic.E.ExposureRuleSystemsAndValuations

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open MvPolynomial

abbrev HomVariableIndex (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8

namespace HomVariableIndex
variable {N q d : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : HomVariableIndex N q d := .inl (b, i)
abbrev f670928 (ρ : Fin d) : HomVariableIndex N q d := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : HomVariableIndex N q d := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : HomVariableIndex N q d := .inr (.inr (.inr (.inl ρ)))
abbrev u (f : Fin q) (i : Fin N) : HomVariableIndex N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
abbrev y' (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : HomVariableIndex N q d := .inr (.inr (.inr (.inr (.inr (.inl (f, i, b))))))
abbrev A (f : Fin q) : HomVariableIndex N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
abbrev one2 (k : Fin 8) : HomVariableIndex N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev oneZero : HomVariableIndex N q d := one2 0
abbrev energy : HomVariableIndex N q d := one2 1
abbrev squareInterp : HomVariableIndex N q d := one2 2
abbrev a : HomVariableIndex N q d := one2 3
abbrev oneFour : HomVariableIndex N q d := one2 4
abbrev g : HomVariableIndex N q d := one2 5
abbrev oneSix : HomVariableIndex N q d := one2 6
abbrev oneSeven : HomVariableIndex N q d := one2 7
end HomVariableIndex

abbrev HomRelationIndex (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4

def skipIndex {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

section
variable (R : Type) [CommRing R] {N q d : ℕ}

def homLinearForm (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (HomVariableIndex N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (HomVariableIndex.y b j)

def homSignedMinor (j : Fin N) : MvPolynomial (HomVariableIndex N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (HomVariableIndex.y b (skipIndex j i)) :
      MvPolynomial (HomVariableIndex N q d) R))

def complementUProduct (f : Fin q) : MvPolynomial (HomVariableIndex N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (HomVariableIndex.u f' i)

def homogeneousRelations (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (e G r : ℕ) : HomRelationIndex N q d → MvPolynomial (HomVariableIndex N q d) R
  | .inl (ρ, i, b) => X (HomVariableIndex.n ρ i b) - X (HomVariableIndex.f670928 ρ) * homLinearForm R B (matrixIndex ρ) i b
  | .inr (.inl ρ) => X (HomVariableIndex.n' ρ) - X (HomVariableIndex.f670928 ρ) * X HomVariableIndex.oneZero
  | .inr (.inr (.inl k)) =>
    ![X HomVariableIndex.energy - (∑ ρ : Fin d, X (HomVariableIndex.f670928 ρ)) ^ e * X HomVariableIndex.oneZero,
      X HomVariableIndex.squareInterp - X HomVariableIndex.energy * ∏ f : Fin q, ∏ i : Fin N, X (HomVariableIndex.u f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * homLinearForm R B f i b - X (HomVariableIndex.u f i) ^ r *
      X (HomVariableIndex.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (HomVariableIndex.A f) * complementUProduct R f) - C (M : R),
      C (M₀ : R) * homSignedMinor R j₁ - X HomVariableIndex.g * X HomVariableIndex.a,
      C (M₀ : R) * (homSignedMinor R j₂ + C (shiftCoeff2 : R) * homSignedMinor R j₁) - X HomVariableIndex.g * X HomVariableIndex.oneFour,
      X HomVariableIndex.oneSix * X HomVariableIndex.a + X HomVariableIndex.oneSeven * X HomVariableIndex.oneFour - C (M₀ : R)] k
end

def alternatingVariable {N q d : ℕ} : ℕ → HomVariableIndex N q d
  | 0 => HomVariableIndex.squareInterp
  | _ + 1 => HomVariableIndex.oneFour

end ArithmeticCore.Roth2.Subspace2
