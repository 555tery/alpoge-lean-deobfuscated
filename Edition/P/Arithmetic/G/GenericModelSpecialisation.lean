/- Reading edition
Defines when a generic model with integer parameters specialises to a concrete model, and
states that specialisation preserves evaluations and that finitely many bounded generic
models cover all small models.
-/

module
public import P.Arithmetic.H.HeightDescentFramework
public import P.Arithmetic.U.UniformArithmeticBoundTransfers

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Height4 MvPolynomial

def specializeParameters2 {γ ι : Type} (c : γ → ℤ) : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial (Empty ⊕ ι) ℤ :=
  eval₂Hom C (Sum.elim (fun g => C (c g)) fun i => X (.inr i))
structure IsModelSpecialization {γ Φ B : Type} {s : ℕ} (𝓖 : ImportedModel γ s Φ B) (c : γ → ℤ) (𝓜 : ImportedModel Empty s Φ B) : Prop where
  tree : 𝓖.inv = 𝓜.inv ∧ 𝓖.fr = 𝓜.fr ∧ 𝓖.root = 𝓜.root ∧ 𝓖.par = 𝓜.par ∧ 𝓖.pos = 𝓜.pos ∧ 𝓖.u = 𝓜.u ∧ 𝓖.u' = 𝓜.u' ∧ 𝓖.twistedBlock = 𝓜.twistedBlock
  poly : specializeParameters2 c 𝓖.dl = 𝓜.dl ∧ 𝓖.W.map (specializeParameters2 c) = 𝓜.W ∧ (∀ f, (𝓖.el f).map (specializeParameters2 c) = 𝓜.el f ∧
    (𝓖.mp f).map (specializeParameters2 c) = 𝓜.mp f) ∧ ∀ β, specializeParameters2 c (𝓖.P β) = 𝓜.P β
def SpecialisationTransfer : Prop := ∀ {γ Φ B : Type} {s : ℕ} (𝓖 : ImportedModel γ s Φ B) (c : γ → ℤ) (𝓜 : ImportedModel Empty s Φ B), IsModelSpecialization 𝓖 c 𝓜 →
  (𝓜.IsGradeExposed Empty.elim → 𝓖.IsGradeExposed c) ∧ (∀ (S : Type) [CommRing S] (t : Fin s → S), evalParameters c t 𝓖.dl = evalParameters Empty.elim t 𝓜.dl ∧
    𝓖.W.map (evalParameters c t) = 𝓜.W.map (evalParameters Empty.elim t) ∧ ∀ f, (𝓖.mp f).map (evalParameters c t) = (𝓜.mp f).map (evalParameters Empty.elim t)) ∧
  ∀ (L : Type) [Field L] [NumberField L] (t : Fin s → ℚ) (ϑ : L), 𝓖.val c t ϑ = 𝓜.val Empty.elim t ϑ
abbrev ModelCoefficientIndex (Φ B : Type) (s b : ℕ) := ((Bool ⊕ Φ × Bool) × Fin (b + 1) × (Fin s → Fin (b + 1))) ⊕ B × (Option (Fin s) → Fin (b + 1))
def FiniteGenericModelCover : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s b : ℕ), ∃ 𝒢 : Set (ImportedModel (ModelCoefficientIndex Φ B s b) s Φ B), 𝒢.Finite ∧
  (∀ 𝓖 ∈ 𝒢, BoundedModel ((s + 1) * b + 1) 𝓖) ∧ ∀ (X : ℕ) (𝓜 : ImportedModel Empty s Φ B), SmallModel3 X b 𝓜 →
    ∃ 𝓖 ∈ 𝒢, ∃ c, IsModelSpecialization 𝓖 c 𝓜 ∧ ∀ g, (c g).natAbs ≤ X ^ b

def GenericCoverReduction : Prop := SpecialisationTransfer → FiniteGenericModelCover → UniformTranslationBoundReduction

end ArithmeticCore.UniformSelection.PolyNorms
