/- Reading edition
Defines tower bounds for quantitative atlas inequalities and a global height inequality
outside a proper closed subset with degree and discriminant error terms.
-/

module
public import P.Arithmetic.I.IdealSheafWeilAndHeightInequalities
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExplicitTowerBounds
open StatementData AlgebraicGeometry NumberField Module TopologicalSpace ArithmeticCore.V.Vojta ArithmeticCore.Complete2 ArithmeticCore.Complete2.IdealSheafHeightBounds Variety2

def atlasTowerBound (a j : ℕ) : ℕ := expTower 3 ((j + 2) ^ expTower 2 (10 ^ 11 * (a + 1) ^ 2))

def uniformTowerBound (g : ℕ) : ℕ := expTower 6 (10 ^ 12 * (g + 1) ^ 2)

def ParameterizedAtlasPlaceBound (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g n : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s) (K A : V.Divisor2)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Size2 g →
    K.IsDivisorOf2 (φ • wedge2 𝒜.τ) → AlgOfSize2 g 𝒜.τ φ → (∀ i, 𝒜.IsEquation2 g K i (κ i)) →
    A.IsBigBy2 m σ → m ≤ g → (∀ l, AlgOfSize2 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IsEquation2 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional2 (e g n (finrank ℚ F)) (P.value2 ∘ 𝒜.τ) ∨
    ∀ (b : IndexSet F → Fin (q + 1)) (T : Finset (IndexSet F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.IsMaximizingPair P w (b w)) → (∀ w, IsLogCanonicalWithIdeal (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ GeneratesIdealOn (Y w) (𝒜.U (b w)) (h w) ∧ GeneratesIdealOn (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, AlgOfSize2 g 𝒜.τ (h w i) ∧ AlgOfSize2 g 𝒜.τ (j w i)) →
      (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.value2 (h w i))) +
            Real.log (⨆ i, w.1.norm (P.value2 (j w i))) - w.1.logNorm2) ≤
        1 / (n + 1) * (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (a (b w))))) +
          err g n (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def ExplicitAtlasPlaceBound : Prop := ParameterizedAtlasPlaceBound (fun g n d => atlasTowerBound (g + d) n) fun g n d L => L + atlasTowerBound (g + d) n

def DegreeUniformAtlasHeightBound : Prop := ParameterizedAtlasPlaceBound (fun g n _ => atlasTowerBound g n) fun g n d L =>
  atlasTowerBound g n * (d * (1 + Real.log d) ^ atlasTowerBound g n + L)

def GlobalHeightInequality3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K A : V.Divisor2) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.IsCanonical2 → A.IsBig2 → (∀ i, IsLogCanonicalWithIdeal (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (lK2 hLocPair8 : V.LocalHeight2) (hYAux2 hLocW : Fin p → V.LocalHeight2),
    K.IsWeilFunction2 lK2 → A.IsWeilFunction2 hLocPair8 → (∀ i, IsWeilFunction2 (Y i) (hYAux2 i)) →
    (∀ i, IsWeilFunction2 (W i) (hLocW i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ Z →
    ∀ (T : Finset (IndexSet F)) (j : T → Fin p),
      lK2.height2 P + (∑ w : T, ((c (j w) : ℝ) * hYAux2 (j w) F P w - hLocW (j w) F P w - w.1.logNorm2)) / finrank k F ≤
        ε * hLocPair8.height2 P + C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

end ArithmeticCore.ExplicitTowerBounds
