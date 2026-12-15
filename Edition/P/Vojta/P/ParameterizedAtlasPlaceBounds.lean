/- Reading edition
Defines an atlas place inequality with independent size and accuracy parameters, derives
its diagonal specialization, and specifies an explicit tower bound.
-/

module
public import P.Arithmetic.A.AtlasHeightInequalities
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open NumberField Module ArithmeticCore.V.Vojta ArithmeticCore.Complete2

def ParameterizedAtlasPlaceBound (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s) (K A : V.Divisor2)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Size2 g →
    K.IsDivisorOf2 (φ • Variety2.wedge2 𝒜.τ) → AlgOfSize2 g 𝒜.τ φ → (∀ i, 𝒜.IsEquation2 g K i (κ i)) →
    A.IsBigBy2 m σ → m ≤ g → (∀ l, AlgOfSize2 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IsEquation2 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional2 (e g j (finrank ℚ F)) (P.value2 ∘ 𝒜.τ) ∨
    ∀ (c : IndexSet F → Fin (q + 1)) (T : Finset (IndexSet F)) (D : T → V.Divisor2) (h : T → V.K),
      (∀ w, 𝒜.IsMaximizingPair P w (c w)) → (∀ w, (D w).IsNormalCrossings2 ∧ 𝒜.IsEquation2 g (D w) (c w) (h w)) →
      (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.value2 (h w))) - w.1.logNorm2) ≤
        1 / (j + 1) * (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (a (c w))))) +
          err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

theorem ParameterizedAtlasPlaceBound.diagonal_specialization {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ →
    ℝ} (h : ParameterizedAtlasPlaceBound e err) :
    AtlasHeightInequality (fun g => e g g) fun g => err g g := fun g => h g g

def atlasPlaceTowerBound (b j : ℕ) : ℕ := StatementData.expTower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))

def ExplicitAtlasPlaceBound : Prop := ParameterizedAtlasPlaceBound (fun g j d => atlasPlaceTowerBound (g +
    d) j) fun g j d L => L + atlasPlaceTowerBound (g + d) j

end ArithmeticCore.V.AtlasAssembly
