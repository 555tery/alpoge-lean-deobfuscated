/- Reading edition
Defines Hermitian domains from integral Lie structure constants, automorphic forms,
special sets, defect and atypical intersections, then formulates the associated
Zilber–Pink finiteness statement.
-/

import Mathlib

noncomputable section
namespace PureShimura2
open Matrix Complex

structure LieLattice2 (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : LieLattice2 n)

def ad (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def killingMatrix2 (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

def periodPoints2 : Set (Fin n → ℝ) :=
  {J | ad L ℝ J ^ 3 = - ad L ℝ J ∧ (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def hermitianDomain2 : Set (Fin n → ℝ) := connectedComponentIn (periodPoints2 L) J₀

def complexDimension2 : ℕ := (ad L ℝ J₀).rank / 2

abbrev Frame2 := Fin n → Fin (complexDimension2 L J₀) → ℂ

def IsAdaptedFrame2 (J : Fin n → ℝ) (B : Frame2 L J₀) : Prop :=
  J ∈ hermitianDomain2 L J₀ ∧ (ad L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧ (Matrix.of B).rank = complexDimension2 L J₀

def act2 (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ := (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def IsAut2 (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * ad L ℤ x = ad L ℤ (γ.1 *ᵥ x) * γ.1) ∧ act2 γ '' hermitianDomain2 L J₀ = hermitianDomain2 L J₀

def IsArithmeticSubgroup (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut2 L J₀ γ) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ, IsAut2 L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm2 (k : ℕ) (f : Frame2 L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, IsAdaptedFrame2 L J₀ J B}
  wt : ∀ J B, IsAdaptedFrame2 L J₀ J B → ∀ g : Matrix (Fin (complexDimension2 L J₀)) (Fin (complexDimension2 L J₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, IsAdaptedFrame2 L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, IsAdaptedFrame2 L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix2 L ℂ * Matrix.of B).det‖ ^ k ≤ C

def Closed2 (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (Frame2 L J₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm2 L J₀ Γ k f) ∧
    W = {J ∈ hermitianDomain2 L J₀ | ∀ f ∈ T, ∀ B, IsAdaptedFrame2 L J₀ J B → f B = 0}

def Subvariety2 (W : Set (Fin n → ℝ)) : Prop :=
  Closed2 L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, Closed2 L J₀ Γ A → Closed2 L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def chains2 (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧ ∀ i, Subvariety2 L J₀ Γ (c i) ∧ c i ⊆ W}

def dim (W : Set (Fin n → ℝ)) : ℕ := sSup (chains2 L J₀ Γ W)

def domain2 (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ hermitianDomain2 L J₀ | J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def IsSpecialSet (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    (domain2 L J₀ U).Nonempty ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain2 L J₀ U, J = act2 γ J'}

def sectionMassDefect (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, IsSpecialSet L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def Optimal2 (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety2 L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety2 L J₀ Γ W' → W ⊂ W' → W' ⊆ V → sectionMassDefect L J₀ Γ W < sectionMassDefect L J₀ Γ W'

def Atypical2 (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, IsSpecialSet L J₀ Γ T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety2 L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ W + dim L J₀ Γ S

def AtypFinite2 : Prop :=
  ∀ S V, IsSpecialSet L J₀ Γ S → Subvariety2 L J₀ Γ V → V ⊆ S → ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical2 L J₀ Γ S V Q) ∧ ∀ W, Atypical2 L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def FinitenessConditions : Prop :=
  (∀ J ∈ hermitianDomain2 L J₀, Subvariety2 L J₀ Γ {J' | ∃ γ ∈ Γ, J' = act2 γ J}) ∧
  (∀ S, IsSpecialSet L J₀ Γ S → Subvariety2 L J₀ Γ S) ∧
  IsGreatest (chains2 L J₀ Γ (hermitianDomain2 L J₀)) (complexDimension2 L J₀) ∧
  ∀ W, Subvariety2 L J₀ Γ W → ∃ S, IsLeast {S | IsSpecialSet L J₀ Γ S ∧ W ⊆ S} S

def ZilberPink2 : Prop :=
  ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ periodPoints2 L → IsArithmeticSubgroup L J₀ Γ →
      FinitenessConditions L J₀ Γ ∧ (∀ V, Subvariety2 L J₀ Γ V → {W | Optimal2 L J₀ Γ V W}.Finite) ∧ AtypFinite2 L J₀ Γ

end PureShimura2
