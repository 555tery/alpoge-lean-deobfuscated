/- Reading edition
Defines degree bounds for syzygies and solutions of polynomial linear systems, integral
and localized variants, effective Nullstellensatz and ideal membership statements, and the
implication chain linking them under growth function lifts.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Fintype Matrix
open scoped Nat

def SyzygyDegreeBound2 {k σ μ ι : Type} [Field k] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ k)) (β : ℕ) : Prop :=
  (∀ x, A *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}) ∧
    ∀ (x : ι → MvPolynomial σ k) (e : ℕ), (∀ m, ((A *ᵥ x) m).totalDegree ≤ e) →
      ∃ x', A *ᵥ x' = A *ᵥ x ∧ ∀ i, (x' i).totalDegree ≤ e + β

def SyzygyBoundInDim (n : ℕ) (β : ℕ → ℕ) : Prop := ∀ (g : ℕ) (k μ ι : Type) [Field k] [Infinite k] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial (Fin n) k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) → SyzygyDegreeBound2 A (β g)

def recursiveDegreeBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, g => recursiveDegreeBound n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def DegreePreservingCoordinateChange : Prop := ∀ (k : Type) [Field k] [Infinite k] (n : ℕ) (P : MvPolynomial (Fin (n + 1)) k), P ≠ 0 →
  ∃ ψ : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k, (∀ Q, (ψ Q).totalDegree = Q.totalDegree) ∧
    (ψ P).coeff (Finsupp.single 0 P.totalDegree) ≠ 0

def BoundedFirstVariableDivision : Prop := ∀ (k : Type) [Field k] (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) k),
  P.coeff (Finsupp.single 0 P.totalDegree) ≠ 0 → ∃ q r, Q = P * q + r ∧ q.totalDegree ≤ Q.totalDegree ∧
    r.totalDegree ≤ Q.totalDegree ∧ (r = 0 ∨ r.degreeOf 0 < P.totalDegree)

def DiagonalReductionStatement : Prop := ∀ (k σ μ ι : Type) [Field k] [Fintype μ] [Fintype ι] [DecidableEq ι] (g : ℕ)
  (A : Matrix μ ι (MvPolynomial σ k)), card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
  ∃ (T : Finset ι) (Δ : MvPolynomial σ k) (a : Matrix T μ (MvPolynomial σ k)), Δ ≠ 0 ∧ Δ.totalDegree ≤ g ^ 2 ∧
    (∀ i m, (a i m).totalDegree ≤ g ^ 2) ∧ (∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2) ∧
    (∀ i j : T, (a * A) i j = if i = j then Δ else 0) ∧ ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0

def SyzygyInductionStep : Prop := ∀ n β, SyzygyBoundInDim n β → SyzygyBoundInDim (n + 1) fun g => β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def SyzygyBoundAllDims : Prop := ∀ (g : ℕ) (k σ μ ι : Type) [Field k] [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
    SyzygyDegreeBound2 A (recursiveDegreeBound (card σ) g)

def Small2 (g : ℕ) {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) : Prop :=
  card σ + card μ + card ι ≤ g ∧ ∀ m i, Bounded2 g (A m i)

abbrev castPoly2 (Λ : Type) [CommRing Λ] {σ : Type} : MvPolynomial σ ℤ →+* MvPolynomial σ Λ := map (Int.castRingHom Λ)

abbrev castIdeal (Λ : Type) [CommRing Λ] {σ κ : Type} (f : κ → MvPolynomial σ ℤ) : Ideal (MvPolynomial σ Λ) :=
  Ideal.span (Set.range fun j => castPoly2 Λ (f j))

variable (G : ℕ → ℕ)

def RecursiveDegreeBound : Prop := ∀ n g, n ≤ g → recursiveDegreeBound n g ≤ G g

def IntegralSyzygyStatement (P : ∀ (Λ : Type) [CommRing Λ], Prop) : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ]
  [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)), Small2 g A → ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)),
    Small2 (G g) B ∧ A * B = 0 ∧ ∀ (Λ : Type) [CommRing Λ], P Λ → IsUnit ((G g)! : Λ) →
      ∀ x, A.map (castPoly2 Λ) *ᵥ x = 0 → ∃ z, B.map (castPoly2 Λ) *ᵥ z = x

def UniversalSyzygyStatement : Prop := IntegralSyzygyStatement G fun _ _ => True

def TorsionClearingStatement : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)), Small2 g A → ∀ (n : ℕ) (b : μ → MvPolynomial σ ℤ), n ≠ 0 →
    (∃ x, A *ᵥ x = n • b) → ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = (G g)! ^ a • b

def RationalToIntegralSolution : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (b : μ → MvPolynomial σ ℤ), Small2 g A → (∀ m, Bounded2 g (b m)) →
  (∃ x, A.map (castPoly2 ℚ) *ᵥ x = castPoly2 ℚ ∘ b) →
    ∃ (N : ℕ) (x : ι → MvPolynomial σ ℤ), 0 < N ∧ N ≤ G g ∧ (∀ i, Bounded2 (G g) (x i)) ∧ A *ᵥ x = N • b

def FactorialIdealMembership : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ),
  card σ + card κ ≤ g → (∀ j, Bounded2 g (f j)) → (∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) →
    (((G g)! : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f)

def BoundedSaturationMembership : Prop := ∀ (g : ℕ) (k σ κ : Type) [Field k] [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ k)
  (h F : MvPolynomial σ k), card σ + card κ ≤ g → (∀ j, (f j).totalDegree ≤ g) → h.totalDegree ≤ g →
  (∃ a, h ^ a * F ∈ Ideal.span (Set.range f)) → ∃ a ≤ F.totalDegree + G g, ∃ c : κ → MvPolynomial σ k,
    h ^ a * F = ∑ j, c j * f j ∧ ∀ j, (c j).totalDegree ≤ G g * (F.totalDegree + 1)

def SyzygyModuloIdealStatement : Prop := ∀ (g : ℕ) (σ μ ι κ : Type) [Fintype σ] [Fintype μ] [Fintype ι] [Fintype κ]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ), Small2 g A → card κ ≤ g → (∀ j, Bounded2 g (f j)) →
  ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)), Small2 (G g) B ∧
    (∀ i j, (A * B) i j ∈ Ideal.span (Set.range f)) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) →
      ∀ x, (∀ i, (A.map (castPoly2 Λ) *ᵥ x) i ∈ castIdeal Λ f) → ∃ z, B.map (castPoly2 Λ) *ᵥ z = x

def Regular2 : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (h : MvPolynomial σ ℤ), card σ + card κ ≤ g → (∀ j, Bounded2 g (f j)) → Bounded2 g h →
  (∀ x, castPoly2 ℚ h * x ∈ castIdeal ℚ f → x ∈ castIdeal ℚ f) →
    ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) → ∀ x, castPoly2 Λ h * x ∈ castIdeal Λ f → x ∈ castIdeal Λ f

def BoundedNonzerodivisorCombination : Prop := ∀ (g : ℕ) (σ κ ν : Type) [Fintype σ] [Fintype κ] [Fintype ν]
  (f : κ → MvPolynomial σ ℚ) (h : ν → MvPolynomial σ ℚ) (n : ν → ℤ), card σ + card κ + card ν ≤ g →
  (∀ j, (f j).totalDegree ≤ g) → (∀ i, (h i).totalDegree ≤ g) →
  (∀ x, (∑ i, n i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)) → ∃ n' : ν → ℤ,
    (∀ i, (n' i).natAbs ≤ G g) ∧ ∀ x, (∑ i, n' i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)

def IsLocalJacobianPresentation {σ : Type} [DecidableEq σ] (I : Ideal (MvPolynomial σ ℤ)) (T : Finset σ) (e : T → MvPolynomial σ ℤ)
    (h : MvPolynomial σ ℤ) (x : σ → ℂ) : Prop := (∀ i, e i ∈ I) ∧ (∀ F ∈ I, h * F ∈ Ideal.span (Set.range e)) ∧
  aeval x (h * (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det) ≠ 0

def importedCharts : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [DecidableEq σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (T : Finset σ) (x : σ → ℂ), card σ + card κ ≤ g → (∀ j, Bounded2 g (f j)) → (∀ j, aeval x (f j) = 0) →
  (∃ e h, IsLocalJacobianPresentation (Ideal.span (Set.range f)) T e h x) →
    ∃ (s : T → κ) (h : MvPolynomial σ ℤ), Bounded2 (G g) h ∧ IsLocalJacobianPresentation (Ideal.span (Set.range f)) T (f ∘ s) h x

def PolynomialBoundProperties2 : Prop := UniversalSyzygyStatement G ∧ TorsionClearingStatement G ∧ RationalToIntegralSolution G ∧ FactorialIdealMembership G ∧ BoundedSaturationMembership G ∧ SyzygyModuloIdealStatement G ∧
  Regular2 G ∧ BoundedNonzerodivisorCombination G ∧ importedCharts G

def SyzygyStepAssembly : Prop := DegreePreservingCoordinateChange → BoundedFirstVariableDivision → DiagonalReductionStatement → SyzygyInductionStep
def SyzygyAllDimsFromStep : Prop := SyzygyInductionStep → SyzygyBoundAllDims
def LiftDominatesImportedBound : Prop := ∀ G G', IteratedLift 1 G G' → RecursiveDegreeBound G'
def FieldSyzygyFromImportedBound : Prop := SyzygyBoundAllDims → ∀ G G', Lift G G' → RecursiveDegreeBound G → IntegralSyzygyStatement G' fun Λ _ => IsField Λ
def TorsionFromFieldSyzygy : Prop := ∀ G G', Lift G G' → IntegralSyzygyStatement G (fun Λ _ => IsField Λ) → TorsionClearingStatement G'
def UniversalFromFieldAndTorsion : Prop := ∀ G G', Lift G G' → IntegralSyzygyStatement G (fun Λ _ => IsField Λ) → TorsionClearingStatement G → UniversalSyzygyStatement G'
def RationalSolutionFromSyzygy : Prop := SyzygyBoundAllDims → ∀ G G', Lift G G' → RecursiveDegreeBound G → RationalToIntegralSolution G'
def NullstellensatzFromSolution : Prop := ∀ G G', Lift G G' → RationalToIntegralSolution G → FactorialIdealMembership G'
def SaturationMembershipOfRecursiveBound : Prop := SyzygyBoundAllDims → ∀ G G', Lift G G' → RecursiveDegreeBound G → BoundedSaturationMembership G'
def IdealSyzygyFromUniversal : Prop := ∀ G G', Lift G G' → UniversalSyzygyStatement G → SyzygyModuloIdealStatement G'
def RegularityOfLift : Prop := ∀ G G', Lift G G' → SyzygyModuloIdealStatement G → RationalToIntegralSolution G → Regular2 G'
def NonzerodivisorFromSyzygy : Prop := SyzygyBoundAllDims → ∀ G G', Lift G G' → RecursiveDegreeBound G → BoundedNonzerodivisorCombination G'
def ImportedChartsOfLift : Prop := ∀ G G', Lift G G' → SyzygyModuloIdealStatement G → importedCharts G'

end ArithmeticCore.Specialization12
