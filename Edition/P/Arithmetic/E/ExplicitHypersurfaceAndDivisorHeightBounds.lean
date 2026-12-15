/- Reading edition
Defines exceptional set and height bounds for smooth hypersurfaces and divisors on
varieties, with explicit dependence on field degree and discriminant.
-/

module
public import P.Arithmetic.M.MainExplicitBoundStatements
public import P.Vojta.P.ParameterizedAtlasPlaceBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.VarietyHeights
open StatementData NumberField MvPolynomial Module ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly
    ArithmeticCore.Complete2 ArithmeticCore.EffectiveTranscendence

def HypersurfaceHeightBound2 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (n N : ℕ) (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ),
    let Ψ : MvPolynomial (Fin (n + 2)) k := aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ
    IntermediateField.adjoin ℚ {θ} = ⊤ → θ ≠ 0 → (Exceptional2 g fun _ : Unit => θ) → Bounded2 g Φ → 0 < n → n + 2 < N →
      Ψ.IsHomogeneous N → (∀ x : Fin (n + 2) → AlgebraicClosure k, (∀ i, aeval x (pderiv i Ψ) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (n + 2) → F), aeval x Ψ = 0 → x 0 ≠ 0 →
        (Exceptional2 (e g (finrank ℚ F)) fun l : Fin n => x l.succ.castSucc / x 0) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def UniformHypersurfaceHeightBound : Prop :=
  HypersurfaceHeightBound2 (fun g _ => mainExponent ((g + 2) ^ 6)) fun g d L => logPowerErrorBound (mainExponent ((g + 2) ^ 6)) d L

def DegreeDependentHypersurfaceBound : Prop := HypersurfaceHeightBound2 (fun g => growthValue mainExponent ((g + 2) ^ 6)) fun g d L =>
  mainExponent ((g + 2) ^ 6) * (L / d) + mainExponent ((g + 2) ^ 6 + d)

def LogDivisorHeightBound (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s) (K D A : V.Divisor2)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Size2 g →
    K.IsDivisorOf2 (φ • Variety2.wedge2 𝒜.τ) → AlgOfSize2 g 𝒜.τ φ → (∀ i, 𝒜.IsEquation2 g K i (κ i)) →
    D.IsNormalCrossings2 → (∀ i, 𝒜.IsEquation2 g D i (h i)) →
    A.IsBigBy2 m σ → m ≤ g → (∀ l, AlgOfSize2 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IsEquation2 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional2 (e g j (finrank ℚ F)) (P.value2 ∘ 𝒜.τ) ∨
    ∀ (c : IndexSet F → Fin (q + 1)) (S : Finset (IndexSet F)), (∀ w, 𝒜.IsMaximizingPair P w (c w)) →
      (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (κ (c w))))) +
          (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (h (c w))))) ≤
        (∑ᶠ (w : IndexSet F) (_ : w ∉ S), min (-Real.log (w.norm (P.value2 (h (c w))))) w.logNorm2) + ∑ w ∈ S, w.logNorm2 +
          1 / (j + 1) * (∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (a (c w))))) +
            err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def DegreeDependentLogDivisorBound : Prop :=
  LogDivisorHeightBound (fun g j d => atlasPlaceTowerBound (g + d) j) fun g j d L => L + atlasPlaceTowerBound (g + d) j

def UniformCanonicalHeightBound : Prop := ParameterizedAtlasPlaceBound (fun g j _ => atlasPlaceTowerBound g j) fun g j d L =>
  atlasPlaceTowerBound g j * (d * (1 + Real.log d) ^ atlasPlaceTowerBound g j + L)

def UniformLogDivisorHeightBound : Prop := LogDivisorHeightBound (fun g j _ => atlasPlaceTowerBound g j) fun g j d L =>
  atlasPlaceTowerBound g j * (d * (1 + Real.log d) ^ atlasPlaceTowerBound g j + L)

end ArithmeticCore.VarietyHeights
