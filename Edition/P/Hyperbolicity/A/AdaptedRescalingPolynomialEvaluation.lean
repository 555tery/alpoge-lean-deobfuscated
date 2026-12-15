/- Reading edition
Encodes derivation frames, lifted rows and normalized coordinates as polynomial data and
proves evaluation formulas for these expressions and weighted sums of minors.
-/

import P.Hyperbolicity.H.HyperbolicProofDependencyChain

noncomputable section

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2.Log2.TerminalPointwiseAssembly

inductive ImportedVarTag (n M R : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | lift (j : Fin n) (r : Fin R)
  | zeta
  | zetaInv
  | invVar2
  | detInvVar
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M R P : ℕ}

def adaptedRescalingValues (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (c : Fin n → Fin R → K) (ζ v m : K) : ImportedVarTag n M R → K
  | .frame a i => derivationFrame x D a i
  | .coord j => ξ j
  | .lift j r => c j r
  | .zeta => ζ
  | .zetaInv => ζ⁻¹
  | .invVar2 => v⁻¹
  | .detInvVar => m⁻¹

def liftedFramePolys (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    Fin (n + 1) → Fin P → MvPolynomial (ImportedVarTag n M R) k :=
  Fin.cons (fun a => rename (ImportedVarTag.frame 0) (u a)) fun j a =>
    ∑ r, X (ImportedVarTag.lift j r) * rename (ImportedVarTag.frame 0) (θ r a)

variable (k) in
def normalizedCoordPolys : Fin (n + 1) → MvPolynomial (ImportedVarTag n M R) k :=
  Fin.cons 1 fun j => X (ImportedVarTag.coord j)

theorem map_minorDet2 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N : ℕ}
    (V : Fin r → Fin N → A) (α : Fin r → Fin N) :
    f (columnMinor V α) = columnMinor (fun a b => f (V a b)) α := by
  simp only [columnMinor, RingHom.map_det]
  congr 1

theorem map_weighted_minor_sum {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → A) (y : Fin N → A) (V : Fin r → Fin Q → A) :
    f (partner_orientation_spec l y V) = partner_orientation_spec (fun i α => f (l i α)) (fun i => f (y i)) fun a b => f (V a b) := by
  simp only [partner_orientation_spec, map_sum, map_mul, map_minorDet2]

variable {A : Type} [CommRing A] [Algebra k A]

theorem aeval_minorDet {ι : Type} (w : ι → A) {r N : ℕ} (V : Fin r → Fin N → MvPolynomial ι k)
    (α : Fin r → Fin N) : aeval w (columnMinor V α) = columnMinor (fun a b => aeval w (V a b)) α :=
  map_minorDet2 (aeval w).toRingHom V α

theorem aeval_weighted_minor_sum {ι : Type} (w : ι → A) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → MvPolynomial ι k)
    (y : Fin N → MvPolynomial ι k) (V : Fin r → Fin Q → MvPolynomial ι k) :
    aeval w (partner_orientation_spec l y V) =
      partner_orientation_spec (fun i α => aeval w (l i α)) (fun i => aeval w (y i)) fun a b => aeval w (V a b) :=
  map_weighted_minor_sum (aeval w).toRingHom l y V

theorem aeval_lifted_frame_polys (w : ImportedVarTag n M R → A) (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    (fun b a => aeval w (liftedFramePolys θ u b a)) =
      Fin.cons (fun a => aeval (fun i => w (.frame 0 i)) (u a)) fun j a =>
        ∑ r, w (.lift j r) * aeval (fun i => w (.frame 0 i)) (θ r a) := by
  funext b a
  cases b using Fin.cases with
  | zero => simp [liftedFramePolys, aeval_rename, Function.comp_def]
  | succ j => simp [liftedFramePolys, aeval_rename, Function.comp_def]

theorem aeval_normalized_coord_polys (w : ImportedVarTag n M R → A) (i : Fin (n + 1)) :
    aeval w (normalizedCoordPolys k i) = (Fin.cons 1 fun j => w (ImportedVarTag.coord j) : Fin (n + 1) → A) i := by
  cases i using Fin.cases with
  | zero => simp [normalizedCoordPolys]
  | succ j => simp [normalizedCoordPolys]

theorem eval_map_algebraMap_eq_aeval2 [Algebra k ℂ] {N : ℕ} (y : ComplexVec N) (G : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) G) = aeval y G := by
  rw [eval_map, aeval_def]

end ArithmeticCore.Hyperbolic2.Log2.TerminalPointwiseAssembly
