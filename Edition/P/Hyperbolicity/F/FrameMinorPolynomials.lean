/- Reading edition
Introduces a variable type for frame, coordinate and inverse entries and defines
polynomial minors of frame variables and partner combinations, with evaluation lemmas
matching determinant minors and partner sums.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly

open ArithmeticCore.Hyperbolic2

inductive FrameVariable2 (n M : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | zeta
  | zetaInv
  | inverse3
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M : ℕ}

def frameVariableValue (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (ζ v : K) :
    FrameVariable2 n M → K
  | .frame a i => derivationFrame x D a i
  | .coord j => ξ j
  | .zeta => ζ
  | .zetaInv => ζ⁻¹
  | .inverse3 => v⁻¹

variable (k) in
def frameMinorPoly (α : Fin (n + 1) → Fin (M + 1)) : MvPolynomial (FrameVariable2 n M) k :=
  columnMinor (fun a i => X (FrameVariable2.frame a i)) α

def partnerPoly (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) : MvPolynomial (FrameVariable2 n M) k :=
  partner_orientation_spec (fun i α => C (c i α)) (fun i => X (FrameVariable2.frame 0 i)) fun a i => X (FrameVariable2.frame a i)

variable (k) in
def affineCoordPolynomial : Fin (n + 1) → MvPolynomial (FrameVariable2 n M) k :=
  Fin.cons 1 fun j => X (FrameVariable2.coord j)

variable {A : Type} [CommRing A] [Algebra k A]

theorem aeval_frameMinorPoly (w : FrameVariable2 n M → A) (α : Fin (n + 1) → Fin (M + 1)) :
    aeval w (frameMinorPoly k α) = columnMinor (fun a i => w (FrameVariable2.frame a i)) α := by
  simp only [frameMinorPoly, columnMinor, AlgHom.map_det]
  congr 1
  ext a b
  simp [AlgHom.mapMatrix_apply]

theorem aeval_partnerPoly (w : FrameVariable2 n M → A) (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) :
    aeval w (partnerPoly c) =
      partner_orientation_spec (fun i α => algebraMap k A (c i α)) (fun i => w (FrameVariable2.frame 0 i)) fun a i => w
          (FrameVariable2.frame a i) := by
  simp only [partnerPoly, partner_orientation_spec, map_sum, map_mul, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [show columnMinor (fun a i => (X (FrameVariable2.frame a i) : MvPolynomial (FrameVariable2 n M) k)) α = frameMinorPoly k
      α from rfl,
    aeval_frameMinorPoly]

theorem aeval_affine_coord_polynomial (w : FrameVariable2 n M → A) (i : Fin (n + 1)) :
    aeval w (affineCoordPolynomial k i) = (Fin.cons 1 fun j => w (FrameVariable2.coord j) : Fin (n + 1) → A) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [affineCoordPolynomial]

end ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly
