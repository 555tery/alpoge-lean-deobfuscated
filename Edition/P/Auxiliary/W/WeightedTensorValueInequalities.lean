/- Reading edition
Establishes weighted value inequalities for tensor products, nonzero rational scaling,
compatible polynomial degenerations, and regrouping vertices with weights summed over
fibers.
-/

module

public import P.Auxiliary.W.WeightedTensorValuationByMultiplicity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MultiplicitySlices
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  (F : TensorValuation P)

theorem add_weighted_value_le_tensor {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (ofFlat F y).weightedValue S ws + (ofFlat F y).weightedValue T wt ≤
      (ofFlat F y).weightedValue (tensor2 S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine le_of_mul_le_add_log
    (C := F.g y * ∑ v, (Fintype.card (X v) : ℝ) + F.g y * ∑ v, (Fintype.card (Y v) : ℝ)) fun n => ?_
  obtain ⟨σ, hσ, h1⟩ := (ofFlat F y).exists_typeClass_lower_bound (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, h2⟩ := (ofFlat F y).exists_typeClass_lower_bound (fun _ a => a) wt hT n
  have h3 := (ofFlat F y).val_add_weight_le_tensor_pow (tensor_ne_zero hS hT) (fun v a => ws v a.1 + wt v a.2) (tensor_ne_zero hσ hτ)
    (fun v a => HasMultiplicity a.1 (σ v) ∧ HasMultiplicity a.2 (τ v)) (fun _ a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp only [tensor2, multiplicity_slice_apply, scale2]
      rw [ite_eq_left fun v => (hz v).1, ite_eq_left fun v => (hz v).2, prod_mul_distrib])
    (fun z hz v => ⟨(of_multiplicity_slice_ne_zero (left_ne_zero_of_mul hz)).1 v, (of_multiplicity_slice_ne_zero
        (right_ne_zero_of_mul hz)).1 v⟩)
    (w := frequencyWeight ws σ + frequencyWeight wt τ) fun z hz => by
      rw [← weight_sum_of_slice_ne_zero (left_ne_zero_of_mul hz), ← weight_sum_of_slice_ne_zero (right_ne_zero_of_mul hz)]
      simp only [sum_add_distrib, le_refl]
  rw [ofFlat_val, F.mul _ _ y hσ hτ] at h3
  simp only [ofFlat_val, ofFlat_G] at h1 h2
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem multiplicity_slice_smul (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    coordinateSubmodule (fun _ a => a) (c • T) n τ = c ^ n • coordinateSubmodule (fun _ a => a) T n τ := by
  funext z
  simp only [multiplicity_slice_apply, scale2, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_fin, mul_ite, mul_zero]

theorem weighted_value_le_smul {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) :
    (ofFlat F y).weightedValue T wt ≤ (ofFlat F y).weightedValue (c • T) wt := by
  refine (ofFlat F y).weighted_val_le_of_slice_bounds hT wt fun n τ h => ?_
  have h1 := (ofFlat F y).val_typeClass_add_le (fun _ a => a) wt (c • T) n τ
    (by rw [multiplicity_slice_smul]; exact smul_ne_zero (pow_ne_zero n hc) h)
  rwa [multiplicity_slice_smul, ofFlat_val, F.smul (pow_ne_zero n hc)] at h1

theorem exists_common_poly_denominator {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) : ∃ (q : ℚ) (B : ι → Polynomial ℤ),
    q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hb' using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i), ?_, fun i => ?_⟩
  · exact prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero (hb i))
  · have h : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i)).map (Int.castRingHom ℚ) =
        Polynomial.C (b i : ℚ) * A i := by
      rw [Polynomial.C_mul', Int.cast_smul_eq_zsmul]
      exact hb' i
    rw [Polynomial.map_mul, h, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, ← prod_erase_mul _ _ (mem_univ i)]
    simp

theorem weighted_val_le_of_degeneration {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : DegeneratesWith A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (ofFlat F y).weightedValue S ws ≤ (ofFlat F y).weightedValue T wt := by
  obtain ⟨q, B, hq, hB⟩ := exists_common_poly_denominator fun p : Σ v, X v × Y v => A p.1 p.2.1 p.2.2
  have hc : q ^ Fintype.card V ≠ 0 := pow_ne_zero _ hq
  refine (weighted_value_le_smul F hc h0 y ws).trans ((ofFlat F y).weighted_le_of_poly_map (A := fun v a b => B ⟨v, a, b⟩) (e := e)
    (fun x i hi => ?_) (smul_ne_zero hc h0) fun x z hz hB' => hw x z hz fun v hWitness => hB' v ?_)
  · simp only [hB, prod_mul_distrib, prod_const, card_univ, mul_assoc, ← mul_sum, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, h x i hi, mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hB, Polynomial.map_zero]
    simp [hWitness]

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] in
theorem sum_sum_fiberwise_eq {n : ℕ} (f : V → Fin n → ℝ) : ∑ v', ∑ i, ∑ v with h v = v', f v i = ∑ v, ∑ i, f v i := by
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun i _ => sum_fiberwise univ h fun v => f v i

theorem weighted_value_le_push (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) : (ofFlat F (y ∘ h)).weightedValue T wt ≤
    (ofFlat F y).weightedValue (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (ofFlat F (y ∘ h)).weighted_val_le_of_slice_bounds h0 wt fun n τ hτ => ?_
  rw [ofFlat_val, ← F.push' h, ← ofFlat_val]
  refine (ofFlat F y).val_add_weight_le_tensor_pow (push_ne_zero h0 h) _ (push_ne_zero hτ h)
    (fun v' a => ∀ v, h v = v' → HasMultiplicity (a v) (τ v)) (fun _ a i v => a v i) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · simp only [push, multiplicity_slice_apply, scale2]
    rw [ite_eq_left fun v => hz (h v) v rfl]
  · rintro _ v rfl
    exact (of_multiplicity_slice_ne_zero hz).1 v
  · rw [← weight_sum_of_slice_ne_zero hz wt, ← sum_sum_fiberwise_eq h]
    refine (sum_congr rfl fun v' _ => sum_congr rfl fun i _ => sum_congr rfl fun v hWitness => ?_).le
    rw [(mem_filter.1 hWitness).2]

theorem weighted_value_push_le (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (ofFlat F y).weightedValue (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤ (ofFlat F (y ∘ h)).weightedValue T wt := by
  refine (ofFlat F y).weighted_val_le_of_slice_bounds (push_ne_zero h0 h) _ fun n τ hτ => ?_
  set c : V → ℝ := fun v => ∑ a : ∀ v, X v, wt v (a v) * τ (h v) a with hc
  have hres : RatRestricts (coordinateSubmodule (fun _ a => a) (push h T) n τ) (push h (cut2 T wt n c)) := by
    refine rat_restricts_of_masked_comap (fun v' a => HasMultiplicity a (τ v')) (fun _ a v i => a i v) (fun z hz => ?_)
      fun z hz => (of_multiplicity_slice_ne_zero hz).1
    simp only [push, multiplicity_slice_apply, cut2, scale2]
    rw [ite_eq_left hz, ite_eq_left fun v => (hz (h v)).sum_weights_eq fun a => wt v (a v)]
  have hResultNeZero : cut2 T wt n c ≠ 0 := fun h1 => hres.ne_zero_of_ne_zero hτ (by rw [h1]; rfl)
  have h1 := (ofFlat F (y ∘ h)).weight_slice_val_add_sum_le h0 wt hResultNeZero
  have h2 := F.upper_companion hres y
  have h3 : frequencyWeight (fun v' (a : ∀ v, X v) => ∑ v with h v = v', wt v (a v)) τ = ∑ v, c v := by
    rw [frequencyWeight, ← sum_fiberwise univ h c]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v hWitness => by simp only [hc, (mem_filter.1 hWitness).2]
  rw [F.push'] at h2
  simp only [ofFlat_val] at h1 ⊢
  linarith

end push
end AuxiliaryTheory.PlanarValuation.MultiplicitySlices
