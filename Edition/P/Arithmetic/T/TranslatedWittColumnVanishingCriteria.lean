/- Reading edition
Defines universal and translated Witt matrices and formulates criteria for directional
degree bounds, vanishing modulo a submodule and filtered evaluation of column
coefficients.
-/

import P.Arithmetic.W.WittSubstitutionInterfaceStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def coefficientSubmodule2 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (𝔅 : Submodule K S) :
    Submodule K (MvPolynomial σ S) where
  carrier := {f | ∀ b, f.coeff b ∈ 𝔅}
  add_mem' ha hb b := by simpa using 𝔅.add_mem (ha b) (hb b)
  zero_mem' b := by simp
  smul_mem' a f hf b := by simpa using 𝔅.smul_mem a (hf b)

def universalWittMatrix (S ι κ : Type) [CommRing S] :
    Matrix ι κ (WittVector p (CoordPolynomial S fun _ : ι × κ => m + 1)) :=
  fun l k => wittVariables p (fun _ : ι × κ => m + 1) S (l, k)

def translatedColumnMatrix {R ι κ : Type} [CommRing R] [DecidableEq κ] (a : ι → ℕ) (k : κ)
    (ν : Matrix ι κ (WittVector p R)) : Matrix ι κ (WittVector p (CoordPolynomial R fun _ : ι => m + 1)) :=
  fun l k' => if k' = k then (a l : WittVector p _) + wittVariables p (fun _ : ι => m + 1) R l
    else WittVector.map C (ν l k')

end Defs

def UniversalColumnCoeffReduction : Prop := LinearSubstitutionCoeffFormula → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ d : ℕ)
  (K S ι κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (Q : JetCoeffIndex K (m + 1) ι) (x : CoordinateFamily p ι S) (𝔅 : Submodule K S)
  (I : WittMultiIndex fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ weightAtMost p _ K 1 d → ActiveKeysBounded p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (segmentPoint p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (CoordPolynomial S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            wittVariables p _ _ l) G =
        (segmentPoint p m (CoordinateFamily.map C (CoordinateFamily.map C x)) (translatedColumnMatrix p m a k (universalWittMatrix p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ coefficientSubmodule2 𝔅 →
        2 * Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → indexWeight p 1 γ + indexWeight p 1 b ≤ d

def DirectionalSlotDegreeBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : JetCoeffIndex K (m + 1) ι) (x : CoordinateFamily p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : WittMultiIndex fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → Preliminaries6 p m B T Q →
  (T + 1) * p ^ m ≤ slotDegree p I k →
    ∀ c ∈ ((segmentPoint p m (CoordinateFamily.map C x) (translatedColumnMatrix p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) c

def TranslatedWittVanishing : Prop := ShiftedGridVanishingCriterion → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : CoordPolynomial K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (CoordPolynomial K fun _ : ι => m + 1)) + wittVariables p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0

def TranslatedWittSubmoduleReduction : Prop := TranslatedWittVanishing → ShiftedGridVanishingCriterion → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : CoordPolynomial A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (CoordPolynomial A fun _ : ι => m + 1)) + wittVariables p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z

def ColumnEvaluationFiltrationBound : Prop := PeriodRepresentation.weightedSpanLawsStatement → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, WittWeightBound p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ coefficientSubmodule2 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → indexWeight p 1 γ + indexWeight p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * evalSpace p K (m + 1) w (c * d : ℕ)

end ArithmeticCore.FixedDegree2
