/- Reading edition
Combines two successive expansions on a flat frame into a kernel approximation by a double
sum with separate bounds on each branch total.
-/

module

public import P.Auxiliary.B.BatchedBoxRepresentations

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ForwardStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

lemma expansion_precomp {D i u m : ℕ} {p : GadgetParams} {X X' A : Type} [Fintype A] {f : X → LaurentPoly} {f' : X → A → LaurentPoly}
    {n : X → A → Bool → ℕ} (h : batchedBoxRep D i p u m f f' n) (r : X' → X) :
    batchedBoxRep D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma admissible_scale_of_u_le {p : GadgetParams} {h u u' σ : ℕ} (H : p.AdmissibleScale h u σ) (e : u' ≤ u) : p.AdmissibleScale h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩

lemma card_function_eq_pow (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun (α := A) (β := B)

def boundedBranchTotals {PortIndex A : Type} [Fintype PortIndex] (n : A → Bool → ℕ) (σ : ℕ) (a : PortIndex →
    A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma kernel_approx_two_stage_product {Frame2 : Frame} {h i c u m m' σ : ℕ} {p : GadgetParams}
    {Z AuxIndex2 PortIndex X A₁ A₂ : Type} [Fintype Z] [Fintype AuxIndex2]
    [Fintype PortIndex] [Fintype A₁] [Fintype A₂] {f : X → LaurentPoly} {F₁ : X → A₁ → LaurentPoly} {G : X × A₁ → A₂ → LaurentPoly}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : batchedBoxRep Frame2.D i p u m f F₁ fun _ => n₁)
    (E₂ : batchedBoxRep Frame2.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : Frame2.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card PortIndex * (m' + m + u * (p.m + 2)) + Frame2.s ≤ h)
    (hp : p.AdmissibleScale h (card PortIndex * u) σ) (ρ : Z × AuxIndex2 × AuxIndex2 → PortIndex → X) :
    kernelApprox Frame2 h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : PortIndex → A₁, ∑ y₂ : PortIndex → A₂,
      indicator2 (boundedBranchTotals n₁ σ y₁ ∧ boundedBranchTotals n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hc' : c + (card PortIndex * m' + card PortIndex * m) + card PortIndex * u * (p.m + 2) + Frame2.s ≤ h := by
    rw [mul_add, mul_add, ← mul_assoc] at hc; omega
  have hFlatLeft : Frame2.Flat i (i + 1) h := hF.sub2 le_rfl (by omega) (by omega)
  have hFlatRight : Frame2.Flat (i + 1) (i + 1 + 1) h := hF.sub2 (by omega) (by omega) le_rfl
  have R₁ := (batchedBoxRep.abelianProd fun t : PortIndex => expansion_precomp E₁ fun x => ρ x t).rw (h :=
      h) (c := c) hFlatLeft (by omega) hp
  have hn : ∀ _ : Z × AuxIndex2 × AuxIndex2, ∑ y₁ : PortIndex → A₁, norm2 Frame2.D (indicator2
      (boundedBranchTotals n₁ σ y₁)) ≤ 2 ^ (card PortIndex * m') := fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => norm_indicator_le_one _).trans ?_
    rw [card_univ, card_function_eq_pow, nsmul_one, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂ := ((batchedBoxRep.abelianProd fun t : PortIndex => expansion_precomp E₂ fun x : PortIndex → X × A₁ => x t).weighted_sum2
    (fun _ y₁ => indicator2 (boundedBranchTotals n₁ σ y₁)) (fun x y₁ t => (ρ x t, y₁ t)) (fun _ _ => (IsSign.indicator2 _).f670928) hn).rw
    (h := h) (c := c) hFlatRight hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc, indicator_mul, and_comm]
  rfl

end
end AuxiliaryTheory.SignedSumProduct.ForwardStep
