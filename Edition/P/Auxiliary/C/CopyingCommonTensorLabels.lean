/- Reading edition
Bounds the weighted value increase from copying a label shared on the tensor support to
another vertex, using compatibility with tensor powers.
-/

module

public import P.Auxiliary.W.WeightedTensorValuationByMultiplicity
public import P.Auxiliary.S.SubsetTaggedTensorConstructions

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MultiplicitySlices
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem restricts_copy_common_label (hS : S.Nonempty) (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    RatRestricts T (copyColorToTag S q c T) := by
  obtain ⟨u₀, huMem⟩ := hS
  let G : M → (∀ v, X v) → ℚ := fun m x => if ∀ u ∈ S, c u (x u) = m then T x else 0
  have h : T = fun x => ∑ m, 1 * G m x := by
    funext x
    rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => ?_) fun h => (h (mem_univ _)).elim, one_mul]
    · by_cases hx : T x = 0
      · simp only [G, hx, ite_self]
      · exact (ite_eq_left fun u hu => hc _ hx u hu u₀ huMem).symm
    · rw [one_mul]
      exact ite_eq_right fun h => hm (h u₀ huMem).symm
  have h' : RatRestricts T (controlledTensor q G) := h ▸ RatRestricts.linear_combination2 q (fun _ _ => 1) G
  exact h'

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem tensor_pow_copy_common_label (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : scale2 n (copyColorToTag S q c T) z =
    copyColorToTag S q (fun v a i => c v (a i)) (scale2 n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [copyColorToTag, scale2, Fintype.prod_ite_zero, funext_iff]
  exact ite_congr (propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩) (fun _ => rfl) fun _ => rfl

omit [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V] [Fintype M] [DecidableEq M] in
theorem common_label_on_tensor_pow_support (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {n : ℕ} {x : ∀ v, Fin n → X v}
    (hx : scale2 n T x ≠ 0) : ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
  fun u hu v hvMem => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hvMem

variable (F : TensorValuation P)

theorem weighted_val_copy_color_le (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (ofFlat F y).weightedValue (copyColorToTag S q c T) (fun v a => wt v a.1) ≤ (ofFlat F y).weightedValue T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  refine WeightedValuationBounds.weighted_val_le_of_slice_bounds _ ((restricts_copy_common_label hS hc
      q).ne_zero_of_ne_zero h0) _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a : X v × M, wt v a.1 * τ v a
  have hres : RatRestricts (coordinateSubmodule (fun _ a => a) (copyColorToTag S q c T) n τ)
      (copyColorToTag S q (fun v a i => c v (a i)) (cut2 T wt n b)) := by
    refine rat_restricts_of_masked_comap (fun v a => HasMultiplicity a (τ v)) (fun _ a => (fun i => (a i).1, fun i => (a i).2))
      (fun z hz => ?_) fun z hz => (of_multiplicity_slice_ne_zero hz).1
    have hz' : ∀ v, ∑ i, wt v (z v i).1 = b v := fun v => (hz v).sum_weights_eq fun a => wt v a.1
    rw [multiplicity_slice_apply, ite_eq_left hz, tensor_pow_copy_common_label]
    simp only [copyColorToTag, cut2, hz', implies_true, ite_true]
  have hResNeZero : cut2 T wt n b ≠ 0 := fun h1 => hres.ne_zero_of_ne_zero hτ (by
    funext z
    simp only [h1, copyColorToTag, Pi.zero_apply, ite_self])
  have h1 := (ofFlat F y).weight_slice_val_add_sum_le h0 wt hResNeZero
  have h2 := (F.upper_companion hres y).trans (F.val_colorConstraint_le (cut2 T wt n b) y S hS (fun v a i => c v (a i))
    (fun x hx => common_label_on_tensor_pow_support hc (ite_ne_right_iff.1 hx).2) q)
  have h3 : frequencyWeight (fun v (a : X v × M) => wt v a.1) τ = ∑ v, b v := rfl
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  simp only [ofFlat_val] at h1 ⊢
  linarith

end AuxiliaryTheory.PlanarValuation.MultiplicitySlices
