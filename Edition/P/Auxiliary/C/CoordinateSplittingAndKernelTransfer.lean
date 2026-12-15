/- Reading edition
Bounds sums over binary arrays, factors equality indicators across disjoint coordinates,
and preserves the kernel transfer condition under reindexing and admissible scaling.
-/

module

public import P.Auxiliary.C.ControlledApproximationOfKernelChains
public import P.Auxiliary.L.LocalCircuitsWithAdvice
import P.Auxiliary.W.WeightedPushforwardsAndRankBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

lemma depends_on_one_coord_comp2 {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : DependsOnOneCoord f)
    (hg : ∀ i, DependsOnOneCoord (g · i)) :
    DependsOnOneCoord fun x => f (g x) :=
  let ⟨i, φ, e⟩ := hf
  let ⟨j, ψ, e'⟩ := hg i
  ⟨j, φ ∘ ψ, fun x => (e _).trans (congrArg φ (e' x))⟩

lemma hasFamilySizeWithAdvice.of_trivial_valuation [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (BinaryVector T →
    ι → F) → LaurentPoly} (H : @hasFamilySizeWithAdvice Val.empty2 _ _ _ s α Φ) :
    hasFamilySizeWithAdvice s α Φ := hasFamilySizeWithAdvice.lift' (V := Val.empty2) (fun t => Empty.elim t) H

lemma card_binary_address_array (T : ℕ) (A : Type) [Fintype A] : card (BinaryVector T → A → F) = 2 ^ (card A * 2 ^ T) := by
  simp [pow_mul]

lemma sum_norm_binary_array_le {D T m : ℕ} {A : Type} [Fintype A] {f : (BinaryVector T → A → F) → LaurentPoly}
    (hf : ∀ u, norm2 D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, norm2 D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  rw [add_comm, add_mul]
  exact sum_norm_le_of_card_bound (card_binary_address_array T A).le hf

def splitArrayEquiv (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma array_eq_indicator_split {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (indicator2 (a = b) : LaurentPoly) = indicator2 ((splitArrayEquiv X S S' a).1 = (splitArrayEquiv X S S' b).1) *
      indicator2 ((splitArrayEquiv X S S' a).2 = (splitArrayEquiv X S S' b).2) := by
  rw [indicator_mul, ← Prod.ext_iff, (splitArrayEquiv X S S').apply_eq_iff_eq]

lemma shifted_coordinate_equality [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    hasSizeWithAdvice (card S) 0 fun x : BinaryVector T → κ → F => indicator2 ((fun g s => x g (l s)) = fun g s => x g (r s)) :=
  (hasFamilySizeWithAdvice.compare_of_coordinate_dependence (indicator_forall fun s : S =>
      atom_relation (.coord3 (l s)) (.coord3 (r s)) (.coord3 (r s)) fun a b _ => a = b)).mono
    (by simp) le_rfl fun _ x => by simp only [prod_boolIndicator, funext_iff]

namespace kernelApprox
variable {Frame2 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → LaurentPoly}

lemma tensorPow_regroup (H : kernelApprox Frame2 h i k c Φ Φ') (T' : Type) [Fintype T'] :
    kernelApprox Frame2 h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * indicator2 (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * indicator2 (a.2 = b.2) :=
  ((weighted_sum2 (m := 0) (A := Unit) H (fun _ (a b : T') _ => indicator2 (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (IsSign.indicator2 _).f670928) fun _ _ _ => by simpa using norm_indicator_le_one _).reindex_endpoints
        (.prodComm T T')).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma reindex_mul_scalar (H : kernelApprox Frame2 h i k c Φ Φ') (r : Z' → Z) {M : Z' → LaurentPoly} (hM : ∀ z, IsSign (M z)) :
    kernelApprox Frame2 h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z :=
  ((weighted_sum2 (m := 0) (A := Unit) H (fun z (_ _ : Unit) _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).f670928) fun z _ _ => by simpa using (hM z).norm_from_zero_le).reindex_endpoints
        (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end kernelApprox

end
end AuxiliaryTheory.SignedSumProduct
