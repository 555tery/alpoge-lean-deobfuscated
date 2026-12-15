/- Reading edition
Defines projective logarithmic differential systems, compatible group laws, arithmetic
size conditions, and proposed height bounds and finite coset decompositions for their
points.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial IsDedekindDomain ArithmeticCore.Specialization16
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Homogeneous2 {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def Interior2 (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

def logValue2 (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

structure importedLogForms (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior2 Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  linearRelation2 : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior2 Λ x →
    ∀ a b, x b ≠ 0 → logValue2 M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), IsTangentData ρ x y → Interior2 Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 → logValue2 M (c a b) (Λ b) b x y = logValue2 M (c a b') (Λ b') b' x y

namespace importedLogForms
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : importedLogForms ρ)

def InChart2 (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

def value2 (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

def Spanning2 : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart2 o x →
    ∀ D : Derivation k L L, (∀ a, ω.value2 a o x D = 0) → ∀ l, D (x l) = 0

def Closed2 : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart2 o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.value2 a o x D') - D' (ω.value2 a o x D) = ω.value2 a o x (⁅D, D'⁆ : Derivation k L L)

def HasFullRankDifferentialModel {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) : Prop :=
  ∃ (o : Fin (r + 1)) (K : Type) (_ : Field K) (_ : Algebra E K) (ξ : Fin (r + 1) → K), ω.Λ o = ∅ ∧ z o ≠ 0 ∧
    ξ o = 1 ∧ IntermediateField.adjoin E (Set.range ξ) = ⊤ ∧ (∀ i, aeval ξ (map (algebraMap k E) (ρ i)) = 0) ∧
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → eval (fun l => z l / z o) q = 0) ∧
    0 < finrank K (KaehlerDifferential E K) ∧
    finrank E (Submodule.span E (Set.range fun a =>
      ∑ l, aeval ξ (map (algebraMap k E) (ω.c a o l)) • KaehlerDifferential.D E K (ξ l))) =
      finrank K (KaehlerDifferential E K)

def boundaryCount2 {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def RationalPoint2 (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ Interior2 ω.Λ P.rep}

def RationalPoint2.Has2 {ω : importedLogForms ρ} {L : Type} [Field L] [Algebra k L] (P : ω.RationalPoint2 L) (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

def RationalPoint2.On2 {ω : importedLogForms ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (P : ω.RationalPoint2 L)
    (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0

structure importedGroupLaw where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.RationalPoint2 L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.RationalPoint2 L) x y, P.Has2 x → Q.Has2 y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.RationalPoint2 L) x y, P.Has2 x → Q.Has2 y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 → ((group L).sub P Q).Has2 fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.RationalPoint2 L) x y z o o' chartIdx, P.Has2 x → Q.Has2 y →
    ((group L).sub P Q).Has2 z → ω.InChart2 o x → ω.InChart2 o' y → ω.InChart2 chartIdx z →
      ∀ a (D : Derivation k L L), ω.value2 a chartIdx z D = ω.value2 a o x D - ω.value2 a o' y D

def importedGroupLaw.RationalPoint2 {ω : importedLogForms ρ} (_ : ω.importedGroupLaw) (L : Type) [Field L] [Algebra k L] : Type := ω.RationalPoint2 L

instance {ω : importedLogForms ρ} (G : ω.importedGroupLaw) (L : Type) [Field L] [Algebra k L] : AddCommGroup (G.RationalPoint2 L) :=
  G.group L

end importedLogForms

def Sized2 (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, ArithmeticCore.V.Vojta.Bounded2 g q ∧ GeneratedCotangent2.specialise2 θ q = p

def DataOfSize2 (g : ℕ) [NumberField k] (θ : k) [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : importedLogForms ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ ArithmeticCore.V.Vojta.Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧ (∀ i, Sized2 g θ (ρ i)) ∧ ∀ a b l, Sized2 g θ (ω.c a b l)

def UniformHeightConductorBound (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ ω : importedLogForms ρ, ω.Spanning2 → ω.Closed2 →
    DataOfSize2 g θ ρ ω → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → Interior2 ω.Λ z → ¬ ω.HasFullRankDifferentialModel (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ A g * ω.boundaryCount2 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def UniformCosetOrHeightBound (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → DataOfSize2 g θ ρ ω → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ →
    Fintype.card ι + Fintype.card ι' ≤ g → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.RationalPoint2 E),
      P.Has2 (fun l => algebraMap F E (z l)) → P.On2 σ →
      (∃ H : AddSubgroup (G.RationalPoint2 E), Infinite H ∧ ∀ b ∈ H, (P + b).On2 σ) ∨
        logHeight z ≤ A g * ω.boundaryCount2 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def CosetOrHeightBound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) [Finite ι] [Finite ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → ∃ (A : ℝ) (B : ℕ → ℝ),
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.RationalPoint2 E),
      P.Has2 (fun l => algebraMap F E (z l)) → P.On2 σ →
      (∃ H : AddSubgroup (G.RationalPoint2 E), Infinite H ∧ ∀ b ∈ H, (P + b).On2 σ) ∨
        logHeight z ≤ A * ω.boundaryCount2 z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def FiniteCosetDecompositionFor (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 → ω.Closed2 → p ω.Λ →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), Homogeneous2 σ →
    ∀ Γ : AddSubgroup (G.RationalPoint2 E), Γ.FG →
      ∃ s : Finset (G.RationalPoint2 E × AddSubgroup (G.RationalPoint2 E)), ∀ P, (P ∈ Γ ∧ P.On2 σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

def OrdinaryFiniteCosetDecomposition : Prop := FiniteCosetDecompositionFor fun Λ => ∀ b, Λ b = ∅

def LogFiniteCosetDecomposition : Prop := FiniteCosetDecompositionFor fun _ => True

end ArithmeticResults.LogCotangent2
