/- Reading edition
Defines local ideal generators, Weil functions, valuative conditions on differential
forms, and sharp and uniform height inequalities for ideal sheaves and affine atlases.
-/

module
public import P.Arithmetic.A.AtlasHeightInequalities
public import P.Vojta.P.ProjectiveModelsAndGeneralType

@[expose] public section

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
def heightThreshold5 : ℕ → ℕ := V.Vojta.jump2^[3] V.Main7.strongAckermannBound
def weakAckermannBound : ℕ → ℕ := V.Vojta.jump2^[3] V.Main7.weakAckermannBound
end ArithmeticCore.Complete2.IdealSheafHeightBounds

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open AlgebraicGeometry NumberField Module IsLocalRing TopologicalSpace ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 Variety2

section Defs
variable {k : Type} [Field k] {V : Variety2 k} (Y : V.X.IdealSheafData)

def idealGerms (x : V.X) : Set V.K :=
  {f | ∃ (U : V.X.affineOpens) (hx : x ∈ U.1), ∃ a ∈ Y.ideal U, algebraMap _ V.K (V.X.presheaf.germ U.1 x hx a) = f}

def GeneratesIdealOn (U : V.X.affineOpens) {n : ℕ} (h : Fin n → V.K) : Prop :=
  ∀ x ∈ U.1, ∀ f, f ∈ idealGerms Y x ↔ ∃ c : Fin n → V.K, (∀ i, IsRegularAt2 x (c i)) ∧ f = ∑ i, c i * h i

def IsWeilFunction2 (l : V.LocalHeight2) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧
    GeneratesIdealOn Y U h ∧ AffineCoordinates U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
      (P : V.RationalPoint2 F) (w : IndexSet F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.value2 (t j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ i, w.norm (P.value2 (h i)))| ≤ Real.log (w.bound N')

def IsLogCanonicalWithIdeal (c : ℚ≥0) (W : V.X.IdealSheafData) : Prop := Y ≠ ⊥ ∧ W ≠ ⊥ ∧
  ∀ (x : V.X) (O : ValuationSubring V.K), IsDivisorial2 k V.dim O → (∀ f, IsRegularAt2 x f → f ∈ O) →
  (∀ a ∈ maximalIdeal (V.X.presheaf.stalk x), O.valuation (algebraMap _ V.K a) < 1) →
  ∀ η, IsRegularFormAt2 x η → ∀ j ∈ idealGerms W x, ∃ (u : Fin V.dim → V.K) (g : V.K), ∃ h ∈ idealGerms Y x, h ≠ 0 ∧
    η = (g / ∏ i, u i) • wedge2 u ∧ (j * g) ^ c.den / h ^ c.num ∈ O

def IsLogCanonical (c : ℚ≥0) : Prop := IsLogCanonicalWithIdeal Y c ⊤
end Defs

def SharpIdealPairInequality : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K A : V.Divisor2) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.IsCanonical2 → A.IsBig2 → (∀ i, IsLogCanonicalWithIdeal (Y i) (c i) (W i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (lK2 hLocPair8 : V.LocalHeight2) (hYAux2 hLocW : Fin p → V.LocalHeight2), K.IsWeilFunction2 lK2 →
    A.IsWeilFunction2 hLocPair8 → (∀ i, IsWeilFunction2 (Y i) (hYAux2 i)) → (∀ i, IsWeilFunction2 (W i) (hLocW i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
    ∀ (T : Finset (IndexSet F)) (j : T → Fin p),
      lK2.height2 P + (∑ w : T, ((c (j w) : ℝ) * hYAux2 (j w) F P w - hLocW (j w) F P w - w.1.logNorm2)) / finrank k F ≤
        relLogDiscriminant k F + ε * hLocPair8.height2 P + C

def UniformIdealPairInequality : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K A : V.Divisor2) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.IsCanonical2 → A.IsBig2 → (∀ i, IsLogCanonicalWithIdeal (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (lK2 hLocPair8 : V.LocalHeight2) (hYAux2 hLocW : Fin p → V.LocalHeight2), K.IsWeilFunction2 lK2 →
    A.IsWeilFunction2 hLocPair8 → (∀ i, IsWeilFunction2 (Y i) (hYAux2 i)) → (∀ i, IsWeilFunction2 (W i) (hLocW i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
    ∀ (T : Finset (IndexSet F)) (j : T → Fin p),
      lK2.height2 P + (∑ w : T, ((c (j w) : ℝ) * hYAux2 (j w) F P w - hLocW (j w) F P w - w.1.logNorm2)) / finrank k F ≤
        ε * hLocPair8.height2 P + C * (1 + Real.log |(discr F : ℝ)|)

def SharpIdealInequality : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K A : V.Divisor2) (p : ℕ) (Y : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.IsCanonical2 → A.IsBig2 → (∀ i, IsLogCanonical (Y i) (c i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (lK2 hLocPair8 : V.LocalHeight2) (hYAux2 : Fin p → V.LocalHeight2),
    K.IsWeilFunction2 lK2 → A.IsWeilFunction2 hLocPair8 → (∀ i, IsWeilFunction2 (Y i) (hYAux2 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
    ∀ (T : Finset (IndexSet F)) (j : T → Fin p),
      lK2.height2 P + (∑ w : T, ((c (j w) : ℝ) * hYAux2 (j w) F P w - w.1.logNorm2)) / finrank k F ≤
        relLogDiscriminant k F + ε * hLocPair8.height2 P + C

def AtlasHeightInequality (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s) (K A : V.Divisor2)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Size2 g →
    K.IsDivisorOf2 (φ • wedge2 𝒜.τ) → AlgOfSize2 g 𝒜.τ φ → (∀ i, 𝒜.IsEquation2 g K i (κ i)) →
    A.IsBigBy2 m σ → m ≤ g → (∀ l, AlgOfSize2 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IsEquation2 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional2 (e g (finrank ℚ F)) (P.value2 ∘ 𝒜.τ) ∨
    ∀ (b : IndexSet F → Fin (q + 1)) (T : Finset (IndexSet F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.IsMaximizingPair P w (b w)) → (∀ w, IsLogCanonicalWithIdeal (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ GeneratesIdealOn (Y w) (𝒜.U (b w)) (h w) ∧ GeneratesIdealOn (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, AlgOfSize2 g 𝒜.τ (h w i) ∧ AlgOfSize2 g 𝒜.τ (j w i)) →
      (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.value2 (h w i))) +
            Real.log (⨆ i, w.1.norm (P.value2 (j w i))) - w.1.logNorm2) ≤
        1 / (g + 1) * (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (a (b w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def SharpIdealAtlasInequality : Prop := AtlasHeightInequality (growthValue G) fun g d L => L + G (g + d)
def UniformIdealAtlasInequality : Prop := AtlasHeightInequality (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def ExplicitInequalities2 : Prop := (Computable heightThreshold5 ∧ SharpIdealAtlasInequality heightThreshold5) ∧
  Computable weakAckermannBound ∧ UniformIdealAtlasInequality weakAckermannBound

end ArithmeticCore.Complete2.IdealSheafHeightBounds
