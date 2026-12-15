/- Reading edition
Defines block-wise homogeneous polynomials, directional derivatives, nondegenerate tangent
systems with dual frames, tangent minors, partial specialisation, generic polynomials and
an iterated correction bound function.
-/

import P.AdditionalResults.Z.ZilberPinkMathlibWrapper

namespace Bound3

open HeightFunctions MvPolynomial NumberField Height Module Function Set

section
variable {ι σ R F : Type} [CommRing R] [CommRing F] [Algebra R F]

def IsBlockHomogeneous {B : Type} [DecidableEq B] (β : ι → B) (G : MvPolynomial ι R) : Prop :=
  ∃ k : B → ℕ, G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

noncomputable def residueRatio [Fintype ι] (x w : ι → F) (G : MvPolynomial ι R) : F := ∑ l, w l * aeval x (pderiv l G)

structure HasFiniteDegreeSteps [Fintype ι] (f : σ → ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) : Prop where
  zero : ∀ l ∉ range f, aeval x (ρ l) = 0
  unique : ∀ w : ι → F, (∀ s, w (f s) = 0) → (∀ l ∉ range f, residueRatio x w (ρ l) = 0) → w = 0

structure IsPolyBasis [Fintype ι] [DecidableEq σ] (f : σ → ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (v : σ → ι → F) :
    Prop where
  dual : ∀ s t, v s (f t) = if s = t then 1 else 0
  tangent : ∀ s, ∀ l ∉ range f, residueRatio x (v s) (ρ l) = 0

def restrictedTuple [Fintype σ] [DecidableEq σ] (v : σ → ι → F) (I : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det

noncomputable def stableLead {Z : Type} (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun i => C (z i)) X) G

def glue2 {Z : Type} {r : ℕ} : Z ⊕ Fin r × ι → Option (Fin r) := Sum.elim (fun _ => none) fun v => some v.1

def HasDenseRange (r k : ℕ) (f : σ → ι) (P : Set (ι → F)) : Prop :=
  ∀ S : Finset (MvPolynomial (Fin r × σ) F), ∑ H ∈ S, H.totalDegree ≤ k → (∀ H ∈ S, H ≠ 0 ∧ IsBlockHomogeneous Prod.fst H) →
    ∃ x : Fin r → ι → F, (∀ j, x j ∈ P) ∧ ∀ H ∈ S, eval (fun v => x v.1 (f v.2)) H ≠ 0

noncomputable def equation2 {d : ℕ} [Fintype σ] [DecidableEq σ] (f : σ → ι) (b : ι) (c : (Fin d → Option σ) → R) :
    MvPolynomial ι R := ∑ m, C (c m) * ∏ j, X ((m j).elim b f)

noncomputable def Lemmas2 (d : ℕ) [Fintype σ] [DecidableEq σ] (f : σ → ι) (b : ι) :
    MvPolynomial ((ι × (Fin d → Option σ)) ⊕ ι) ℤ := ∑ m, X (.inl (b, m)) * ∏ j, X (.inr ((m j).elim b f))

end

def exists_power_series_correction (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (exists_power_series_correction e)^[n + 1] n

end Bound3
