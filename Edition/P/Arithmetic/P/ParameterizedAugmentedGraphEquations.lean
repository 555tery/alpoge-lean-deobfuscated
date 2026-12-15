/- Reading edition
Defines augmented graph equations with integer polynomial parameters, proves compatibility
with specialization and a size bound of 2g + 4, and verifies vanishing at solutions.
-/

import P.Arithmetic.W.WittChainTransferStatements
import P.NumberFields.A.AuxiliaryDeterminantParameterBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize)
open ArithmeticCore.V.Vojta (Bounded2)
open ArithmeticCore.V.Vojta.TransferCertificate.ClearedMonomialBounds (bounded_X bounded_sub)
open ArithmeticCore.V.Vojta.Size2.MonicRootAddMulBound (bounded_add2 bounded_mul26 bounded_mono92)
open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.HypersurfaceHeightBound (bounded_rename22)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds.AuxiliaryPolynomials2 (specialize_rename)
open ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.ClearedSubstitutionBounds (bounded_one)

variable {γ α β κ : Type}

def parametricAugmentedGraphEquations (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) : Option (β ⊕ κ) → MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ
  | some (.inl l) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | some (.inr i) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) (ρ i)
  | none => X (.inr (.inr true)) - (1 + X (.inr (.inr false)) * rename
              (Sum.map id (Sum.inl ∘ Sum.inl)) den)

theorem specialize_augmented_graph_equations {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (c : γ → R)
    (i : Option (β ⊕ κ)) :
    specialize c (parametricAugmentedGraphEquations den num ρ i) =
      augmentedGraphEquations (specialize c den) (fun l => specialize c (num l))
          (fun i => specialize c (ρ i)) i := by
  have hX : ∀ v : (α ⊕ β) ⊕ Bool, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have hAdd2 : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hBase4 : specialize c (1 : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = 1 := map_one _
  rcases i with _ | l | i
  · simp only [parametricAugmentedGraphEquations, augmentedGraphEquations, hsub, hAdd2, hmul, hBase4, hX, specialize_rename]
  · simp only [parametricAugmentedGraphEquations, augmentedGraphEquations, hsub, hmul, hX, specialize_rename]
  · simp only [parametricAugmentedGraphEquations, augmentedGraphEquations, specialize_rename]

theorem bounded_augmented_graph_equations (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) {g : ℕ} (hden : Bounded2 g den) (hnum : ∀ l, Bounded2 g (num l))
    (hρ : ∀ i, Bounded2 g (ρ i)) (i : Option (β ⊕ κ)) :
        Bounded2 (2 * g + 4) (parametricAugmentedGraphEquations den num ρ i) := by
  rcases i with _ | l | i
  · simp only [parametricAugmentedGraphEquations]
    have h1 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr false) : γ ⊕ ((α ⊕ β) ⊕ Bool)))
      (bounded_rename22 (Sum.map id (Sum.inl ∘ Sum.inl)) hden)
    have h2 := bounded_add2 (bounded_mono92 (Nat.zero_le (1 + g)) bounded_one) h1
    exact bounded_mono92 (by omega) (bounded_sub
        (bounded_mono92 (by omega : 1 ≤ 1 + g + 1) (bounded_X _)) h2)
  · simp only [parametricAugmentedGraphEquations]
    exact bounded_mono92 (by omega) (bounded_sub (bounded_mul26 (bounded_rename22 _ hden) (bounded_X _))
      (bounded_mono92 (by omega) (bounded_rename22 _ (hnum l))))
  · simp only [parametricAugmentedGraphEquations]
    exact bounded_mono92 (by omega) (bounded_rename22 _ (hρ i))

theorem eval_augmented_graph_equations_zero {R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) (x : (α ⊕ β) ⊕ Bool → R)
    (hw : ∀ l, eval (fun a => x (.inl (.inl a))) den * x (.inl (.inr l)) =
        eval (fun a => x (.inl (.inl a))) (num l))
    (hρ : ∀ i, eval (fun a => x (.inl (.inl a))) (ρ i) = 0)
    (hU : x (.inr true) = 1 + x (.inr false) * eval (fun a => x (.inl (.inl a))) den)
    (i : Option (β ⊕ κ)) :
    eval x (augmentedGraphEquations den num ρ i) = 0 := by
  have hr : ∀ P : MvPolynomial α R, eval x (rename (Sum.inl ∘ Sum.inl) P) =
      eval (fun a => x (.inl (.inl a))) P :=
    fun P => by rw [eval_rename]; rfl
  rcases i with _ | l | i
  · simp only [augmentedGraphEquations, map_sub, map_add, map_mul, map_one, eval_X, hr, hU, sub_self]
  · simp only [augmentedGraphEquations, map_sub, map_mul, eval_X, hr, hw, sub_self]
  · simp only [augmentedGraphEquations, hr, hρ]

end ArithmeticCore.FixedDegree2
