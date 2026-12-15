/- Reading edition
Defines real and rational symplectic coordinates, period matrices, analytic theta series,
torsion translates and abstract theta identities governing lattice shifts and products.
-/

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import P.ExplicitBounds.A.AlgebraicHomomorphismsOfGeometricPoints

namespace ArithBounds.CoordinateBoundParameters

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev RealCoordinatePair (n : Type) : Type := (n → ℝ) × (n → ℝ)

def IsPeriodMatrix (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def expPiI (t : ℂ) : ℂ := exp (Real.pi * I * t)

def complexifyVector (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def periodMap (Ω : Matrix n n ℂ) (a : RealCoordinatePair n) : n → ℂ :=
  Ω *ᵥ complexifyVector a.1 + complexifyVector a.2

def symplecticPairing3 (a b : RealCoordinatePair n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def integerToRealPair (l : (n → ℤ) × (n → ℤ)) : RealCoordinatePair n := (fun i => l.1 i, fun i => l.2 i)

def isTorsionPair (a : RealCoordinatePair n) : Prop :=
  ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = integerToRealPair l

def IsThetaForm (Ω : Matrix n n ℂ) (k : ℝ) (F : RealCoordinatePair n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a,
    F a = expPiI (k * (complexifyVector a.1 ⬝ᵥ periodMap Ω a)) * f (periodMap Ω a)

noncomputable def twisted_translate (k : ℝ) (b : RealCoordinatePair n) (F : RealCoordinatePair n →
    ℂ) (a : RealCoordinatePair n) : ℂ := expPiI (k * symplecticPairing3 b a) * F (a + b)

noncomputable def thetaSeries3 (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, expPiI ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def theta7 (Ω : Matrix n n ℂ) (a : RealCoordinatePair n) : ℂ :=
  expPiI (complexifyVector a.1 ⬝ᵥ periodMap Ω a) * thetaSeries3 Ω (periodMap Ω a)

noncomputable def boundedToRealPair {m : ℕ} (b : BoundedCoordinatePair n m) : RealCoordinatePair n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def thetaCoordinates (m : ℕ) (Ω : Matrix n n ℂ) (a : RealCoordinatePair n)
    (b : BoundedCoordinatePair n m) : ℂ :=
  twisted_translate 1 (boundedToRealPair b) (theta7 Ω) ((m : ℝ) • a)

noncomputable def holomorphicThetaCoordinates (m : ℕ) (Ω : Matrix n n ℂ) (z : n →
    ℂ) (b : BoundedCoordinatePair n m) : ℂ :=
  expPiI (complexifyVector (boundedToRealPair b).1 ⬝ᵥ (periodMap Ω (boundedToRealPair b) +
    (2 * m : ℂ) • z)) * thetaSeries3 Ω ((m : ℂ) • z + periodMap Ω (boundedToRealPair b))

end ArithBounds.CoordinateBoundParameters

namespace ArithBounds.CoordinateBoundParameters

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev RationalCoordinatePair (n : Type) : Type := (n → ℚ) × (n → ℚ)

def rationalSymplecticPairing (a b : RationalCoordinatePair n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def integerLattice2 (n : Type) : AddSubgroup (RationalCoordinatePair n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def boundedToRationalPair {m : ℕ} (b : BoundedCoordinatePair n m) : RationalCoordinatePair n :=
  (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def rationalToRealPair (a : RationalCoordinatePair n) : RealCoordinatePair n := (fun i => a.1 i, fun i => a.2 i)

structure RationalThetaLaws (r : ℕ) (e : ℚ → k) (θ : RationalCoordinatePair n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  hPeriodic18 : ∀ a, ∀ l ∈ integerLattice2 n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + rationalSymplecticPairing a l) * θ a
  hSixProd : ∃ c : BoundedCoordinatePair n r → ℚ, ∀ a : Fin (2 * r) → RationalCoordinatePair n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + rationalSymplecticPairing (boundedToRationalPair b) (∑ j, a j)) * ∏ i,
        θ (a i + boundedToRationalPair b)

def hasNonvanishingTorsionShift (r : ℕ) (θ : RationalCoordinatePair n → k) : Prop :=
  ∀ a, ∃ b, r • b ∈ integerLattice2 n ∧ θ (a + b) ≠ 0

def rationalThetaCoordinates (m : ℕ) (e : ℚ → k) (θ : RationalCoordinatePair n → k) (a : RationalCoordinatePair n) (b : BoundedCoordinatePair n m) :
    k :=
  e (rationalSymplecticPairing (boundedToRationalPair b) (m • a)) * θ (m • a + boundedToRationalPair b)

end ArithBounds.CoordinateBoundParameters

namespace ArithBounds.CoordinateBoundParameters

open Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def respectsThetaAndPairingOnTorsion {k : Type} [Field k] (E : ℚ → k) (θ : RationalCoordinatePair n → k) (g : k → k) (N : ℕ)
    (U : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n) : Prop :=
  (∀ l ∈ integerLattice2 n, U l ∈ integerLattice2 n) ∧ ∀ a, N • a ∈ integerLattice2 n →
    g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ integerLattice2 n → g (E (rationalSymplecticPairing a b)) = E (rationalSymplecticPairing (U a) (U b))

end

end ArithBounds.CoordinateBoundParameters

section
open ArithBounds.AbelianVariety2 ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {w : B.X ⟶ B.X}
  {j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure))} {σ : RingAut ℂ}

def _root_.ArithBounds.ThetaUniformization.matrixTransposeAction {k : Type} [CommRing k] (s : Matrix (Fin g) (Fin g) ℤ)
    (a : (Fin g → k) × (Fin g → k)) :
    (Fin g → k) × (Fin g → k) := (s.map (↑) *ᵥ a.1, sᵀ.map (↑) *ᵥ a.2)

end ArithBounds.CoordinateBoundParameters

end

namespace ArithBounds.CoordinateBoundParameters

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def hasPrimitiveCharacterValues (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end ArithBounds.CoordinateBoundParameters

namespace ArithBounds.CoordinateBoundParameters

open Matrix MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k}
section

theorem eval_bihomogeneous_smul_left {I : Type} {P : MvPolynomial (I ⊕ I) k} {s t : ℕ}
    (h : IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) P (s, t))
    (c : k) (u v : I → k) : eval (Sum.elim (c • u) v) P = c ^ s * eval (Sum.elim u v) P := by
  have key : ∀ m : I ⊕ I →₀ ℕ, (m.prod fun i n => Sum.elim (c • u) v i ^ n) =
      c ^ (Finsupp.weight (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m).1 *
        m.prod fun i n => Sum.elim u v i ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b, Prod.fst_add, pow_add]
      ring
    | single s n => rcases s with s | s <;> simp [Finsupp.weight_single, mul_pow]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := key m
  rw [h (mem_support_iff.1 hm)] at this
  exact (congrArg _ this).trans (mul_left_comm _ _ _)

end

end ArithBounds.CoordinateBoundParameters
