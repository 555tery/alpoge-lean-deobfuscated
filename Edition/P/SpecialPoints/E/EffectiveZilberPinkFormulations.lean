/- Reading edition
Defines quantitative Zilber–Pink statements using forms, projective coordinates and field
degrees, then combines coordinate existence and uniform estimates to obtain explicit
bounds.
-/

import P.PureShimura.L.LieDomainZilberPinkFormulation

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open PureShimura2 MvPolynomial

def slotDegree : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ slotDegree k x

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small2 (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def Index2 (s : ℕ) : Prop := (∀ γ ∈ Γ, IsAut2 L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsAut2 L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def Comp2 (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety2 L J₀ Γ Y ∧ Y ⊆ Z) W

def CutOutInWeight2 (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (Frame2 L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm2 L J₀ Γ k f) ∧
    V = {J ∈ hermitianDomain2 L J₀ | ∀ f ∈ T, ∀ B, IsAdaptedFrame2 L J₀ J B → f B = 0}

def HasComponentBounds (C : ℕ → ℕ) : Prop := ∀ V, Closed2 L J₀ Γ V → (∃ δ, CutOutInWeight2 L J₀ Γ δ V) ∧ ∀ δ, CutOutInWeight2 L J₀ Γ δ V →
  {W | Optimal2 L J₀ Γ V W}.Finite ∧ {W | Optimal2 L J₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, Optimal2 L J₀ Γ V W → ∃ Z, CutOutInWeight2 L J₀ Γ (C δ) Z ∧ Comp2 L J₀ Γ W Z

def level2 (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | IsAut2 L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def SizeAtMost2 {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → Frame2 L J₀ → ℂ)

def cone2 (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsAdaptedFrame2 L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

structure ImportedModel (M R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm2 L J₀ (level2 L J₀ M) k (θ i)) ∧
    ∀ j f, IsForm2 L J₀ (level2 L J₀ M) (k * j) f → ∀ x ∈ cone2 L J₀ θ (hermitianDomain2 L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IsAdaptedFrame2 L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone2 L J₀ θ (hermitianDomain2 L J₀)
  sep : ∀ J ∈ hermitianDomain2 L J₀, ∀ J' ∈ hermitianDomain2 L J₀, cone2 L J₀ θ {J} = cone2 L J₀ θ {J'} →
      ∃ γ ∈ level2 L J₀ M, J' = act2 γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost2 R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost2 R P) ∧ cone2 L J₀ θ (hermitianDomain2 L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def CutOutOverField2 (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ hermitianDomain2 L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone2 L J₀ θ {J}, eval x P = 0}

def FinitelyGeneratedOfDegree2 (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def ComplexityAtMost2 (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (ad L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain2 L J₀ U, J = act2 γ J'}

def FewOptimal2 (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | Optimal2 L J₀ Γ V W}.Finite ∧ ({W | Optimal2 L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal2 L J₀ Γ V W → (∃ Z, CutOutOverField2 L J₀ θ K ω Z ∧ Comp2 L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | IsSpecialSet L J₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost2 L J₀ Γ ω' S

def UniformCoordinateBounds (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), level2 L J₀ M ≤ Γ → Γ ≤ level2 L J₀ 1 → ∀ V, Closed2 L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree2 D K ∧ ζ ∈ K ∧ CutOutOverField2 L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree2 D K → ζ ∈ K → CutOutOverField2 L J₀ θ K δ V →
      FewOptimal2 L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def ackermannBound2 (s : ℕ) : ℕ := ack 20 (s + 9)
def SampleDomain (n κ δ e : ℕ) : ℕ := slotDegree (n ^ 2 + 99) (δ + e + κ)

def everyAtom (P : ∀ {n : ℕ} (_ : LieLattice2 n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ periodPoints2 L → Small2 L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

def Uniform3 : Prop := everyAtom fun L J₀ M _ => ∃ (R r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ), ∃ ζ C κ,
  ImportedModel L J₀ θ M R ζ ∧ UniformCoordinateBounds L J₀ θ M ζ C κ
def UniformPointCoordinateBounds : Prop := everyAtom fun {n} L J₀ M _ => ∃ (κ r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ), ∃ ζ,
  ImportedModel L J₀ θ M κ ζ ∧ UniformCoordinateBounds L J₀ θ M ζ (SampleDomain n κ) κ
def UniformExplicitBoundsForm : Prop := everyAtom fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ) ζ,
  ImportedModel L J₀ θ M s ζ → UniformCoordinateBounds L J₀ θ M ζ (SampleDomain n (ackermannBound2 s)) (ackermannBound2 s)
def BoundedCoordinatesExist : Prop := everyAtom fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ), ∃ ζ,
    ImportedModel L J₀ θ M (ackermannBound2 s) ζ
def CombinedExplicitBoundsForm : Prop := everyAtom fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ), ∃ ζ,
  ImportedModel L J₀ θ M (ackermannBound2 s) ζ ∧ UniformCoordinateBounds L J₀ θ M ζ (SampleDomain n (ackermannBound2
      (ackermannBound2 s))) (ackermannBound2 (ackermannBound2 s))
def AckermannComponentBoundsForm : Prop := ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ periodPoints2 L → Small2 L s → Index2 L J₀ Γ s → HasComponentBounds L J₀ Γ fun δ => ack 22 (δ + s + 1)
def QualitativeComponentBoundsForm : Prop := ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
  J₀ ∈ periodPoints2 L → IsArithmeticSubgroup L J₀ Γ → ∃ C, HasComponentBounds L J₀ Γ C

theorem le_ackermann_bound (s : ℕ) : s ≤ ackermannBound2 s := (Nat.le_add_right s 9).trans (lt_ack_right 20 _).le

theorem combine_explicit_coordinate_bounds (a : UniformExplicitBoundsForm) (b : BoundedCoordinatesExist) :
    CombinedExplicitBoundsForm := fun n L J₀ M s h₀ h₁ h₂ h₃ h₄ => by
  obtain ⟨r, θ, ζ, h⟩ := b n L J₀ M s h₀ h₁ h₂ h₃ h₄
  exact ⟨r, θ, ζ, h, a n L J₀ M (ackermannBound2 s) h₀ ⟨h₁.1.trans (le_ackermann_bound s), fun i j k =>
      (h₁.2 i j k).trans (by exact_mod_cast le_ackermann_bound s)⟩
    h₂ h₃ (h₄.trans (le_ackermann_bound s)) r θ ζ h⟩

end PureShimuraBounds2
