/- Reading edition
States properties of the logarithmic derivative pairing polynomials, including
homogeneity, behaviour under linear changes of tangent basis, independence of base
coordinate, absence of common zeros, and coefficient norm bounds.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions
import P.Arithmetic.T.TangentFormMinorSupportingStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial Module Height AmpleCotangent2.TangentHeightLowerBound

open Classical in
def tangentFormPolynomial {F τ : Type} [Field F] {Λ : Set τ} (s : LogTangentForms F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (b : τ) (a : Fin s.N) : MvPolynomial (Fin q) F :=
  aeval (Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j) (s.σ (a, b))

def LogDerivPairingHomogeneous : Prop :=
  ∀ (F τ : Type) [Field F] (Λ : Set τ) (s : LogTangentForms F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N), (tangentFormPolynomial s z y b a).IsHomogeneous s.m

def LogDerivPairingLinearChange : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : LogTangentForms F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (G : Matrix (Fin q) (Fin q) F) (c : Fin q → F)
    (b : τ), s.AdmissibleAt ρ z → (∀ j, IsTangentVector ρ z (y j)) →
    (∀ a, tangentFormPolynomial s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (tangentFormPolynomial s z y b a)) ∧
      ∀ p, tangentWedgeForm z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (tangentWedgeForm z y p)

def LogDerivPairingBaseIndependent : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : LogTangentForms F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), s.AdmissibleAt ρ z → (∀ j, IsTangentVector ρ z (y j)) →
    ∀ b b' a, C (z b') ^ (s.W + s.k) * tangentFormPolynomial s z y b a = C (z b) ^ (s.W + s.k) * tangentFormPolynomial s z y b' a

def LogDerivPairingNoCommonZero : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : LogTangentForms F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ), s.AdmissibleAt ρ z →
    (∀ j, IsTangentVector ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b ≠ 0 →
    ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (tangentFormPolynomial s z y b a) = 0) → t = 0

open Classical in
def LogDerivPairingCoeffBound : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (n : ℕ) (τ : Type) [Fintype τ] (Λ : Set τ) (s : LogTangentForms F Λ)
    (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b b' : τ) (a : Fin s.N), Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n →
    (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → (∀ j l, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) →
    coeffSumNorm v (tangentFormPolynomial s z y b' a) ≤
        (2 * n + 1) ^ (2 * n) * q ^ s.m * (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W ∧
      (IsNonarchimedean v → coeffSupNorm3 v (tangentFormPolynomial s z y b' a) ≤
        (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W)

open Classical in
def LogHeightLeTangentMinorNoTangents : Prop :=
  ∀ (F τ : Type) [Field F] [NumberField F] [Fintype τ] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F),
    logHeight z ≤ weightedTangentMinorHeight Λ z y

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
