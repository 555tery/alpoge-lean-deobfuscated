/- Reading edition
Defines truncated Witt coordinate rings, weighted support spaces and their duals, together
with evaluation, addition, differentiation, translation and iterated Frobenius.
-/

module
public import Mathlib
public import Q.AdditionalResults.E.EvaluationNaturality

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

def CoordIndex {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (CoordIndex dep) := Subtype.instDecidableEq

theorem finite_wittCoordIdx {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (CoordIndex dep) :=
  Finite.of_injective (fun v : CoordIndex dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, hV⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (CoordIndex dep) := @Fintype.ofFinite _ (finite_wittCoordIdx dep)

abbrev CoordPolynomial (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (CoordIndex dep) K

abbrev WittMultiIndex {ι : Type} (dep : ι → ℕ) : Type := CoordIndex dep →₀ ℕ

abbrev CoordinateFamily (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def coordWeight (v : CoordIndex dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def indexWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * coordWeight p v) a

def slotDegree [DecidableEq ι] (a : WittMultiIndex dep) (l : ι) : ℕ := Finsupp.weight (fun v : CoordIndex dep =>
    if v.1.1 = l then p ^ v.1.2 else 0) a

section Lifts2
variable (K : Type) [CommRing K] (dep)

def weightAtMost (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | indexWeight p ω a ≤ γ}
def weightBelow (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | indexWeight p ω a < γ}
def weightAtLeast (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | γ ≤ indexWeight p ω a}
def weightAbove (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | γ < indexWeight p ω a}
def exactWeight (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | indexWeight p ω a = γ}

abbrev truncatedSpace (T : ℝ) : Submodule K (CoordPolynomial K dep) := weightBelow p dep K 1 T

abbrev TruncatedDual (T : ℝ) : Type := Module.Dual K (truncatedSpace p dep K T)

def truncatedAnnihilator (T : ℝ) (N : Submodule K (CoordPolynomial K dep)) : Submodule K (TruncatedDual p dep K T) :=
  (N.comap (truncatedSpace p dep K T).subtype).dualAnnihilator
end Lifts2

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : CoordinateFamily p ι S) : CoordPolynomial K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def CoordinateFamily.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : CoordinateFamily p ι S) : CoordinateFamily p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def wittVariables : CoordinateFamily p ι (CoordPolynomial K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : CoordIndex dep) else 0

variable (p dep) in
def wittAdditionPullback : CoordPolynomial K dep →ₐ[K] CoordPolynomial (CoordPolynomial K dep) dep :=
  ev K dep (CoordinateFamily.map (C : CoordPolynomial K dep →+* CoordPolynomial (CoordPolynomial K dep) dep)
      (wittVariables p dep K) + wittVariables p dep (CoordPolynomial K dep))

variable (p) in
def D (I : WittMultiIndex dep) : Module.End K (CoordPolynomial K dep) :=
  ((lcoeff (CoordPolynomial K dep) I).restrictScalars K).comp (wittAdditionPullback p dep K).toLinearMap

variable (dep) in
def translateWitt (y : CoordinateFamily p ι K) : CoordPolynomial K dep →ₐ[K] CoordPolynomial K dep :=
  ev K dep (CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y + wittVariables p dep K)

variable (dep) in
def translatedWeightAbove (y : CoordinateFamily p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (CoordPolynomial K dep) :=
  (weightAbove p dep K ω θ).comap (translateWitt dep K y).toLinearMap

variable (p) in
def integerWittPoint (y : ι → ℤ) : CoordinateFamily p ι K := fun l => (y l : WittVector p K)

def CoordinateFamily.iterateFrobenius2 {S : Type} [CommRing S] (i : ι → ℕ) (z : CoordinateFamily p ι S) : CoordinateFamily p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def indicatorWeight2 [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

def sevenSlotDepth (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def firstSixCoordinate {n : ℕ} (v : Fin 6 × Fin n) : CoordIndex (sevenSlotDepth n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [sevenSlotDepth, this]⟩

def lastSlotCoordinate (n : ℕ) : CoordIndex (sevenSlotDepth n) := ⟨(6, 0), by simp [sevenSlotDepth]⟩

end AuxiliaryTheory.CoordinateModels.WittPolynomials
