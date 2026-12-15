/- Reading edition
Defines bounded trace dual families, traces of conjugate theta products, matrices of
values and first derivatives, and explicit auxiliary degree bounds.
-/

import P.Periods.S.SemilinearGaloisActionOnThetaSections
import P.Periods.T.ThetaTangentHeightInequality
import P.Periods.S.SmallHeightThetaRelations
import P.AdditionalResults.B.BlockHomogeneousTangentSetup

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix

section
variable {L κ β ι σ : Type} [Field L] [NumberField L] [Fintype κ]

open Classical in
structure BoundedTraceDualFamily (c : ℕ) (δ ω : κ → L) : Prop where
  integral : ∀ j, IsIntegral ℤ (ω j)
  dual : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z
  norm_le : ∀ (φ : L →+* ℂ) j, ‖φ (δ j)‖ ≤ c
  sum_eq : ∀ φ ψ : L →+* ℂ, ∑ j, φ (ω j) * ψ (δ j) = if φ = ψ then 1 else 0
  bounded : ∀ φ : L →+* ℂ, ∃ γ : κ → ℂ, (∀ j, ‖γ j‖ ≤ c) ∧
    ∀ ψ : L →+* ℂ, ∑ j, γ j * ψ (δ j) = if φ = ψ then 1 else 0

noncomputable def log_form_combination_descent (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[ℚ] L) → β)) : ℚ :=
  Algebra.trace ℚ L (δ v.1 * ∏ s : L ≃ₐ[ℚ] L, s (p (v.2 s)))

def rowMinor [Fintype σ] [DecidableEq σ] (T : Matrix ι σ ℂ) (I : σ → ι) : ℂ := (T.submatrix I id).det

variable {g k : ℕ}

noncomputable def firstJetMatrix (ψ : ι → V (Fin g) → ℂ) (a : V (Fin g)) : Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure ArithmeticThetaSystem.GaloisSectionData (X : ArithmeticThetaSystem g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → LayeredIndex (Fin g) N → V (Fin g) → ℂ
  isSection3 : ∀ s b, IsLatticeSection X.Ω X.lattice (N ^ 2) (form s b)
  formOne : ∀ b a, form 1 b a = trivialAbelianVariety N X.Ω ((N : ℝ) • a) b
  value : ∀ a : RatCharSpace (Fin g), (a : RatCharSpace (Fin g) ⧸ X.lattice) ∈ X.fix_target_keys →
    ∃ p : LayeredIndex (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, LatticeDescription i (s ∘ p) fun b => form s b (withTensor a)

noncomputable def ArithmeticThetaSystem.GaloisSectionData.trace {X : ArithmeticThetaSystem g k ⊤} {N : ℕ} {i : L →+* ℂ} (D : X.GaloisSectionData N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → LayeredIndex (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

def quadraticFactorialBound (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def fixedClassDegreeFactorial (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def iteratedDegreeCutoff (e : ℕ → ℕ) (n r : ℕ) : ℕ := Bound3.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def dimensionGrowthFactor (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end PeriodLatticeRealization
