/- Reading edition
Defines bounded atlas data, an exceptional set and an explicit Vojta inequality. The
bounded-degree version allows the exceptional set to depend on the degree bound. The
unrestricted version chooses one set and an exponent.
-/

import P.Arithmetic.W.WeilFunctionHeightBoundTransfer

noncomputable section
namespace ArithmeticCore.VarietyHeights
open NumberField Module TopologicalSpace ArithmeticCore.V.Vojta ArithmeticCore.Complete2 Variety2

section
variable {k : Type} [Field k] [NumberField k] {V : Variety2 k}

structure VojtaTowerData (K D A : V.Divisor2) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.Atlas2 q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.Size2 g
  form : K.IsDivisorOf2 (φ • wedge2 atlas.τ) ∧ AlgOfSize2 g atlas.τ φ
  equations : ∀ i, atlas.IsEquation2 g K i (κ i) ∧ atlas.IsEquation2 g D i (h i) ∧ atlas.IsEquation2 g A i (a i)
  sections : A.IsBigBy2 m σ ∧ m ≤ g ∧ ∀ l, AlgOfSize2 g atlas.τ (σ l)

variable {K D A : V.Divisor2} {g : ℕ}

def VojtaTowerData.vojtaExceptionalSet (Δ : VojtaTowerData K D A g) (e : ℕ) : Set V.X :=
  K.support2 ∪ D.support2 ∪ A.support2 ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ IsUnitAt2 x (Δ.σ 0)} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧ Bounded2 e H ∧ ¬ IsUnitAt2 x (MvPolynomial.aeval Δ.atlas.τ H)})

def VojtaTowerData.IsVojtaModulus (Δ : VojtaTowerData K D A g) (e : ℕ) (ε : ℝ) (lK2 onePlusLogAbsDiscriminant hLocPair8 : V.LocalHeight2) (N : ℕ+) : Prop :=
  HasModulus2 Δ.atlas K Δ.κ lK2 (factorialPNat e) N ∧ HasModulus2 Δ.atlas D Δ.h onePlusLogAbsDiscriminant (factorialPNat e) N ∧
    HasModulus2 Δ.atlas A Δ.a hLocPair8 (factorialPNat e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ Δ.vojtaExceptionalSet e →
      -Real.log (N : ℕ) ≤ hLocPair8.height2 P / finrank ℚ k)

def VojtaHeightInequality (lK2 onePlusLogAbsDiscriminant hLocPair8 : V.LocalHeight2) (S : Finset (IndexSet k)) (ε : ℝ) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.RationalPoint2 F) (err : ℝ) : Prop :=
  lK2.height2 P / finrank ℚ k + onePlusLogAbsDiscriminant.height2 P / finrank ℚ k ≤
    onePlusLogAbsDiscriminant.truncatedCount2 P S / finrank ℚ k + ε * (hLocPair8.height2 P / finrank ℚ k) + err

def vojtaWeilErrorTerm (S : Finset (IndexSet k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.logNorm2)
end

def logDiscPerDegree (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def effectiveHeightStatement (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K D A : V.Divisor2),
    K.IsCanonical2 → D.IsNormalCrossings2 → A.IsBig2 → (∃ g, Nonempty (VojtaTowerData K D A g)) ∧ ∀ (g : ℕ) (Δ : VojtaTowerData K D A g),
  (∀ e, IsClosed (Δ.vojtaExceptionalSet e) ∧ Δ.vojtaExceptionalSet e ≠ Set.univ) ∧ ∀ ε > (0 : ℝ), ∀ lK2 onePlusLogAbsDiscriminant hLocPair8 : V.LocalHeight2,
    (K.IsWeilFunction2 lK2 → D.IsWeilFunction2 onePlusLogAbsDiscriminant → A.IsWeilFunction2 hLocPair8 → ∃ N, Δ.IsVojtaModulus (G g) ε lK2 onePlusLogAbsDiscriminant hLocPair8 N) ∧
  ∀ N, Δ.IsVojtaModulus (G g) ε lK2 onePlusLogAbsDiscriminant hLocPair8 N →
    ∀ (S : Finset (IndexSet k)) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (B : ℕ),
      P.pt ∉ Δ.vojtaExceptionalSet (max (G g) B) →
      (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
        VojtaHeightInequality lK2 onePlusLogAbsDiscriminant hLocPair8 S ε P (logDiscPerDegree F + (B + vojtaWeilErrorTerm S ε N))) ∧
      (B = T g ⌊ε⁻¹⌋₊ → VojtaHeightInequality lK2 onePlusLogAbsDiscriminant hLocPair8 S ε P
        (2 ^ B * (B + vojtaWeilErrorTerm S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + logDiscPerDegree F)))

def uniformHeightStatement : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K D A : V.Divisor2),
    K.IsCanonical2 → D.IsNormalCrossings2 → A.IsBig2 → ∀ ε > (0 : ℝ),
  (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.support2 ∪ D.support2 ∪ A.support2 ⊆ Z ∧
    ∀ (S : Finset (IndexSet k)) (lK2 onePlusLogAbsDiscriminant hLocPair8 : V.LocalHeight2),
      K.IsWeilFunction2 lK2 → D.IsWeilFunction2 onePlusLogAbsDiscriminant → A.IsWeilFunction2 hLocPair8 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
      VojtaHeightInequality lK2 onePlusLogAbsDiscriminant hLocPair8 S ε P (logDiscPerDegree F + C)) ∧
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.support2 ∪ D.support2 ∪ A.support2 ⊆ Z ∧
    ∀ (S : Finset (IndexSet k)) (lK2 onePlusLogAbsDiscriminant hLocPair8 : V.LocalHeight2),
      K.IsWeilFunction2 lK2 → D.IsWeilFunction2 onePlusLogAbsDiscriminant → A.IsWeilFunction2 hLocPair8 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ Z →
      VojtaHeightInequality lK2 onePlusLogAbsDiscriminant hLocPair8 S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + logDiscPerDegree F))

end ArithmeticCore.VarietyHeights
