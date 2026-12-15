/- Reading edition
Defines affine coordinate atlases with bounded local equations, algebraically independent
sections, parameterized sharp and uniform atlas height inequalities, and maximizing-chart
coordinate bounds.
-/

module
public import P.Arithmetic.C.CanonicalDivisorHeightInequalities
public import P.Vojta.E.ExplicitAckermannArithmeticBounds

@[expose] public section

namespace ArithmeticCore.Complete2
def heightThreshold5 : ℕ → ℕ := V.Vojta.jump2^[2] V.Main7.strongAckermannBound
def weakAckermannBound : ℕ → ℕ := V.Vojta.jump2^[2] V.Main7.weakAckermannBound
def factorialPNat (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩
end ArithmeticCore.Complete2

noncomputable section
namespace ArithmeticCore.Complete2
open NumberField Module ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

namespace Variety2
variable {k : Type} [Field k] [NumberField k] (V : Variety2 k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure Atlas2 (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  embedCoordVars : ∀ i, AffineCoordinates (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  adjoinTop : gen (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def Atlas2.τ (𝒜 : V.Atlas2 q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def Atlas2.Size2 (𝒜 : V.Atlas2 q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, AlgOfSize2 g 𝒜.τ (𝒜.t i j)

def Atlas2.IsEquation2 (𝒜 : V.Atlas2 q s) (g : ℕ) (D : V.Divisor2) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.IsEquationOn2 (𝒜.U i) f ∧ AlgOfSize2 g 𝒜.τ f

def Atlas2.IsMaximizingPair (𝒜 : V.Atlas2 q s) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F)
    (i : Fin (q + 1)) : Prop := P.pt ∈ (𝒜.U i).1 ∧ ∀ i', P.pt ∈ (𝒜.U i').1 → ∀ B ≥ 1,
      (∀ j, w.norm (P.value2 (𝒜.t i' j)) ≤ B) → ∀ j, w.norm (P.value2 (𝒜.t i j)) ≤ B

def Divisor2.IsBigBy2 (A : V.Divisor2) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.PoleOrderAtMost m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0
end Variety2

def AtlasHeightInequality (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s) (K A : V.Divisor2)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Size2 g →
    K.IsDivisorOf2 (φ • Variety2.wedge2 𝒜.τ) → AlgOfSize2 g 𝒜.τ φ → (∀ i, 𝒜.IsEquation2 g K i (κ i)) →
    A.IsBigBy2 m σ → m ≤ g → (∀ l, AlgOfSize2 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IsEquation2 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional2 (e g (finrank ℚ F)) (P.value2 ∘ 𝒜.τ) ∨
    ∀ (c : IndexSet F → Fin (q + 1)) (T : Finset (IndexSet F)) (D : T → V.Divisor2) (h : T → V.K),
      (∀ w, 𝒜.IsMaximizingPair P w (c w)) → (∀ w, (D w).IsNormalCrossings2 ∧ 𝒜.IsEquation2 g (D w) (c w) (h w)) →
      (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.value2 (h w))) - w.1.logNorm2) ≤
        1 / (g + 1) * (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (a (c w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def SharpAtlasInequality : Prop := AtlasHeightInequality (growthValue G) fun g d L => L + G (g + d)
def UniformAtlasInequality : Prop := AtlasHeightInequality (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def AtlasCoordinateBound : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s), 𝒜.Size2 g →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional2 (G g) (P.value2 ∘ 𝒜.τ) ∨
    ∀ w i, 𝒜.IsMaximizingPair P w i → ∀ j, w.norm (P.value2 (𝒜.t i j)) ≤ w.bound (factorialPNat (G g))

def ExplicitInequalities2 : Prop := (Computable heightThreshold5 ∧ SharpAtlasInequality heightThreshold5) ∧
  Computable weakAckermannBound ∧ UniformAtlasInequality weakAckermannBound ∧ AtlasCoordinateBound weakAckermannBound

end ArithmeticCore.Complete2
