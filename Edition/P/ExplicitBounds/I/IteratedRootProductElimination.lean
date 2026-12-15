/- Reading edition
Iterates elimination of one root variable to express products over all root selections as
bounded polynomials in the remaining variables.
-/

import P.Vojta.R.RootVariationAndRigidityEstimates

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace Interpolation
open ArithmeticCore.V.ArithmeticRigidity.Interpolation
open MvPolynomial ArithmeticCore.V.Vojta

namespace RootProductElimination

def fourMulAddOneSq (g : ℕ) : ℕ := (4 * g + 1) ^ 2

theorem tagCoordMap_mono : Monotone fourMulAddOneSq := fun _ _ h => Nat.pow_le_pow_left (by omega) 2

theorem le_tagCoordMap (g : ℕ) : g ≤ fourMulAddOneSq g := by
  unfold fourMulAddOneSq
  nlinarith

theorem tagCoordMap_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : fourMulAddOneSq b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fourMulAddOneSq
  rcases Nat.lt_or_ge b 2 with h | h
  · interval_cases b <;> norm_num
  · calc (4 * b + 1) ^ 2 ≤ ((b + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      _ = (b + 2) ^ 4 := by ring
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_tagCoordMap_le_jump {G : ℕ → ℕ} (hG : Good G) {k g : ℕ} (hk : k ≤ g) :
    fourMulAddOneSq^[k] g ≤ diagonal3 G g := by
  have hIdLeG : id ≤ G := fun b => le_trans (le_tagCoordMap b) (tagCoordMap_le_growth hG b)
  have hKLeIterate : k ≤ G^[99] g := le_trans hk (Function.id_le_iterate_of_id_le hIdLeG 99 g)
  calc fourMulAddOneSq^[k] g ≤ G^[k] g := Monotone.iterate_le_of_le tagCoordMap_mono (tagCoordMap_le_growth hG) k g
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le hIdLeG hKLeIterate g
    _ = diagonal3 G g := rfl

theorem prod_fin_functions_cons {M : Type} [CommMonoid M] {d k : ℕ} (f : (Fin (k + 1) → Fin d) → M) :
    ∏ s, f s = ∏ s : Fin k → Fin d, ∏ a, f (Fin.cons a s) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Fin d) (fun p => f (Fin.cons p.1 p.2)) f
      (fun _ => rfl),
    Fintype.prod_prod_type, Finset.prod_comm]

theorem exists_iterated_root_product (additionLawsExistIff : PolynomialBoundProperties) (roots :
    Interpolation.SingleRootProductElimination) (k : ℕ) :
    ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ),
        d + k ≤ g → Bounded2 g H →
      ∃ R : MvPolynomial τ ℤ, Bounded2 (fourMulAddOneSq^[k] g) R ∧ ∀ (A : Type) [CommRing A]
          (z : Fin d → A) (y : τ → A),
        y ∘ u = Interpolation.constraintCoeffs z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H := by
  induction k with
  | zero =>
    intro g d τ u H _ hH
    refine ⟨rename (Sum.elim Fin.elim0 id) H,
        (additionLawsExistIff (Fin 0 ⊕ τ) τ g g H H).2.2.2.2.2.2.2.2.2.1 hH _, ?_⟩
    intro A _ z y _
    rw [Fintype.prod_unique, aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · exact i.elim0
    · rfl
  | succ k ih =>
    intro g d τ u H hdk hH
    let ρ : Fin (k + 1) ⊕ τ → Option (Fin k ⊕ τ) :=
      Sum.elim (Fin.cases none fun i => some (Sum.inl i)) fun t => some (Sum.inr t)
    obtain ⟨R₁, hR₁, hv₁⟩ := roots g d (Fin k ⊕ τ) (Sum.inr ∘ u) (rename ρ H)
      ((additionLawsExistIff (Fin (k + 1) ⊕ τ) (Option (Fin k ⊕ τ)) g g H H).2.2.2.2.2.2.2.2.2.1 hH ρ)
    have hR₁' : Bounded2 (fourMulAddOneSq g) R₁ :=
      (additionLawsExistIff (Fin k ⊕ τ) (Fin k ⊕ τ) _ _ R₁ R₁).1 (Nat.pow_le_pow_left (by omega) 2) hR₁
    obtain ⟨R, hR, hWitness⟩ := ih (fourMulAddOneSq g) d τ u R₁ (by have := le_tagCoordMap g; omega) hR₁'
    refine ⟨R, hR, ?_⟩
    intro A _ z y hy
    rw [hWitness A z y hy, prod_fin_functions_cons]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hv₁ A z (Sum.elim (z ∘ s) y) (by rw [← hy]; rfl)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · cases i using Fin.cases <;> rfl
    · rfl

end RootProductElimination

theorem root_product_elimination : Interpolation.RootProductElimination := by
  intro additionLawsExistIff roots G G' hGRelation g d k τ u H hdk hH
  obtain ⟨R, hR, hWitness⟩ := RootProductElimination.exists_iterated_root_product additionLawsExistIff roots k g d τ u H hdk hH
  refine ⟨R, (additionLawsExistIff τ τ _ _ R R).1 ?_ hR, hWitness⟩
  calc RootProductElimination.fourMulAddOneSq^[k] g ≤ diagonal3 G g :=
        RootProductElimination.iterate_tagCoordMap_le_jump hGRelation.1 (by omega)
    _ ≤ G' g := hGRelation.2 g

end ArithBounds.CountingFieldsBounds2.Interpolation
