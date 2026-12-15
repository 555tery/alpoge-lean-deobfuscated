/- Reading edition
Defines local linear form schemes, weighted successive minima, compound matrices, and
subspace rigidity through vanishing conditions on exterior coordinates.
-/

module
public import P.Roth.S.SubspaceStatementsZilberPinkCopy

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure LocalFormMatrices (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def LocalFormMatrices.Regular2 (A : LocalFormMatrices K n) : Prop :=
  (∀ w, (A.inf w).det ≠ 0) ∧ ∀ v ∈ A.T, (A.fin v).det ≠ 0

def LocalFormMatrices.ofPlacewiseRows {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (archIndex : InfinitePlace K → Fin n → Fin R) (finiteIndex3 : FinitePlace K → Fin n → Fin R) : LocalFormMatrices K n where
  T := T
  inf w := Matrix.of fun i j => L (archIndex w i) j
  fin v := Matrix.of fun i j => L (finiteIndex3 v i) j

def IntegralEntryBound {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def discriminantHeight (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|

def placeNorm2 (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def locallyAdmissibleVectors (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ placeNorm2 v ^ (-(a v i : ℤ))}

def weightedArchimedeanSup (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def placeWeightSum (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (placeNorm2 v)

def spanFirstVectors (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def successiveMinima (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ locallyAdmissibleVectors A a ∧ lam k = weightedArchimedeanSup A b (x k) ∧
    ∀ z ∈ locallyAdmissibleVectors A a, z ∉ spanFirstVectors x k.val → lam k ≤ weightedArchimedeanSup A b z

def initialRows (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

abbrev SubsetIndex (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def subsetEquivFin (n s : ℕ) : SubsetIndex n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def fixedCardSubsetEnumeration (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((subsetEquivFin n s).symm I).1.orderEmbOfFin ((subsetEquivFin n s).symm I).2

def exteriorPowerMatrix {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (fixedCardSubsetEnumeration n s I) (fixedCardSubsetEnumeration n s J)).det

def wedge2 {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (fixedCardSubsetEnumeration n s I a)).det

def submoduleBasisVectors (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def subspaceHeight (U : Submodule K (Fin n → K)) : ℝ := absoluteLogProjectiveHeight (wedge2 (submoduleBasisVectors U))

def selectedRowMinors {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  wedge2 fun a => L (J a)

def wedgeConstraintSpace {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {omega2 | ∀ J : Fin k → Fin R, selectedRowMinors L J ⬝ᵥ om = 0 → selectedRowMinors L J ⬝ᵥ omega2 = 0}
  add_mem' := by
    intro p q hp hq J hIndexJ
    simp [dotProduct_add, hp J hIndexJ, hq J hIndexJ]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J hIndexJ
    simp [dotProduct_smul, hp J hIndexJ]

def ImportedIsRigid {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ wedgeConstraintSpace L (wedge2 (submoduleBasisVectors T)) = Submodule.span K {wedge2 (submoduleBasisVectors T)}

end ArithmeticCore.Roth2.Subspace2
