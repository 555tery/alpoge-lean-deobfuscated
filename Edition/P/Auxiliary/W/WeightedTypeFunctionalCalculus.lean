/- Reading edition
Builds functionals from flats and studies their weighted type-class suprema, proving
tensor, power, pullback and domination inequalities and log-sum-exp bounds for sums of
tensors.
-/

module

public import P.Auxiliary.W.WeightedValuationsFromFrequencyProfiles
import P.Auxiliary.W.WeightedValuationBoundsByAmplification

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

section ofFlat
variable (F : TensorValuation P) (y : V → P)

theorem val_unit_tensor {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V)
    (h0 : T ≠ 0) : F.val (mkLabeled (tensor2 T (diagonalIndicator (A := M) S)) y) =
      F.val (mkLabeled T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ y h0 (diagonal_ne_zero S), F.val_uniform]

def ofFlat : WeightedValuationBounds V where
  val T := F.val (mkLabeled T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.g_nonneg2 _
  le_bound _ := F.g_mono_of_range_subset (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.upper_companion h0
  product2 hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.val_sum_le_log_card T y h h0
  val_le_of_degenerates_with h _ := F.val_le_of_degenerates_with h y
  unit := val_unit_tensor F y

@[simp] theorem ofFlat_val (T : (∀ v, X v) → ℚ) : (ofFlat F y).val T = F.val (mkLabeled T y) := rfl
@[simp] theorem ofFlat_G : (ofFlat F y).G = F.g y := rfl
@[simp] theorem ofFlat_g (S : Finset V) : (ofFlat F y).g S = F.g fun v : S => y v := rfl
end ofFlat

namespace WeightedValuationBounds
variable (φ : WeightedValuationBounds V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem val_typeClass_add_le (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (h : coordinateSubmodule c T n τ ≠ 0) :
    φ.val (coordinateSubmodule c T n τ) + frequencyWeight β τ ≤ n * φ.weightedValue T fun v a => β v (c v a) :=
  φ.val_add_le_mul_weighted_value ((WeightedDegeneration.refl2 _ _).coordinateSubmodule c β) h

theorem weighted_zero_eq_val {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.weightedValue T 0 = φ.val T := by
  refine le_antisymm (φ.weighted_value_le h0 fun n τ h => by simpa [frequencyWeight] using φ.val_slice_le_mul_val h) ?_
  simpa using φ.masked_pullback_le_weighted_value (T := T) (wt := 0) (w := 0) (n := 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [scale2]) (by simp) (by simp) h0

theorem weighted_le_add_of_le {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt otherWeight2 : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, otherWeight2 v (x v) + c) : φ.weightedValue T wt ≤ φ.weightedValue T otherWeight2 + c := by
  refine φ.weighted_value_le h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw : frequencyWeight wt τ ≤ frequencyWeight otherWeight2 τ + n * c := by
    rw [frequency_weight_eq_sum wt (counts_eq_of_slice_ne_zero hz), frequency_weight_eq_sum otherWeight2
        (counts_eq_of_slice_ne_zero hz), sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun v i => otherWeight2 v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (pow_ne_zero_of_slice_ne_zero hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.val_typeClass_add_le (fun _ a => a) otherWeight2 T n τ hp]

private theorem weighted_le_of_dominates {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (h : WeightedDegeneration S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) :
        φ.weightedValue S ws ≤ φ.weightedValue T wt := by
  refine φ.weighted_value_le h0 fun n τ hp => φ.val_add_le_mul_weighted_value (WeightedDegeneration.coordinateSubmodule
      (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.scale2 n

theorem weighted_le_of_int_map {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = localApply (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.weightedValue S ws ≤ φ.weightedValue T wt :=
  φ.weighted_le_of_dominates (.of_local_vertex_factors A h hw) h0

theorem weighted_le_of_poly_map {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}
    (h : IntDegeneratesWith A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.weightedValue S ws ≤ φ.weightedValue T wt :=
  φ.weighted_le_of_dominates ⟨A, e, h, hw⟩ h0

theorem weighted_le_of_pullback {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.weightedValue S ws ≤ φ.weightedValue T wt :=
  φ.weighted_le_of_dominates ((WeightedDegeneration.refl2 _ _).comap2 f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0

theorem weighted_tensor_le {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.weightedValue (tensor2 S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.weightedValue S ws +
        φ.weightedValue T wt := by
  refine φ.weighted_value_le (tensor_ne_zero hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := counts_eq_of_slice_ne_zero hz
  set τ : ∀ v, X v → ℕ := fun v => left_independent_input_proof Prod.fst (z v)
  set τ' : ∀ v, Y v → ℕ := fun v => left_independent_input_proof Prod.snd (z v)
  have hsplit (x : ∀ v, Fin n → X v × Y v) (hx : ∀ v, left_independent_input_proof (fun a => a) (x v) = σ v) :
      coordinateSubmodule (fun _ a => a) (tensor2 S T) n σ x =
        coordinateSubmodule (fun _ a => a) S n τ (fun v i => (x v i).1) * coordinateSubmodule (fun _ a =>
            a) T n τ' fun v i => (x v i).2 := by
    rw [slice_eq_pow_of_counts_eq _ _ hx, slice_eq_pow_of_counts_eq, slice_eq_pow_of_counts_eq]
    · exact prod_mul_distrib
    · exact fun v => count_eq_of_identity_count_eq Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => count_eq_of_identity_count_eq Prod.fst ((hx v).trans (hσ v).symm)
  have hFactorsNeZero := mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1 : coordinateSubmodule (fun _ a => a) S n τ ≠ 0 := Function.ne_iff.2 ⟨_, hFactorsNeZero.1⟩
  have h2 : coordinateSubmodule (fun _ a => a) T n τ' ≠ 0 := Function.ne_iff.2 ⟨_, hFactorsNeZero.2⟩
  have hres : IntRestricts (coordinateSubmodule (fun _ a => a) (tensor2 S T) n σ)
      (tensor2 (coordinateSubmodule (fun _ a => a) S n τ) (coordinateSubmodule (fun _ a => a) T n τ')) :=
    int_restricts_of_masked_pullback (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (fun v a =>
        left_independent_input_proof (fun a => a) a = σ v) hsplit
      fun _ => slice_eq_zero_of_counts_ne _ _
  have hPhiBound := (φ.mono hres hp).trans (φ.product2 h1 h2)
  have hw : frequencyWeight (fun v a => ws v a.1 + wt v a.2) σ = frequencyWeight ws τ + frequencyWeight wt τ' := by
    rw [frequency_weight_eq_sum _ hσ, frequency_weight_eq_sum ws (counts_eq_of_slice_ne_zero hFactorsNeZero.1),
        frequency_weight_eq_sum wt (counts_eq_of_slice_ne_zero hFactorsNeZero.2)]
    simp only [sum_add_distrib]
  linarith [φ.val_typeClass_add_le (fun _ a => a) ws S n τ h1, φ.val_typeClass_add_le (fun _ a => a) wt T n τ' h2]

theorem weighted_tensorPow {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.weightedValue (scale2 n T) (fun v a => ∑ i, wt v (a i)) = n * φ.weightedValue T wt := by
  refine le_antisymm (φ.weighted_value_le (tensorPow_ne_zero h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.val_add_le_mul_weighted_value (WeightedDegeneration.coordinateSubmodule (fun _ a => a) _ ?_) hp
    exact (WeightedDegeneration.refl2 _ _).comap2 (fun v => flattenEquiv (X v) m n) (fun _ _ => True) (fun z _ =>
        (tensor_pow_flatten T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (sum_flatten2 (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have := φ.weighted_zero_eq_val (tensorPow_ne_zero h0 0)
      rw [φ.val_tensor_pow_zero] at this
      simpa [Pi.zero_def] using this.ge
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.weighted_value_le h0 fun m τ hp => ?_
    rw [← mul_div_assoc, le_div_iff₀' hn', mul_add, ← φ.pow n hp]
    refine φ.masked_pullback_le_weighted_value (fun _ a j i => a i j) (fun v a =>
        ∀ i, left_independent_input_proof (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (tensorPow_ne_zero hp n)
    · exact (prod_congr rfl fun i _ => slice_eq_pow_of_counts_eq _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i, hi⟩ := not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (slice_eq_zero_of_counts_ne _ T hi)
    · refine le_of_eq ?_
      calc (n : ℝ) * frequencyWeight wt τ = ∑ _i : Fin n, frequencyWeight wt τ := by simp
        _ = ∑ i, ∑ v, ∑ j, wt v (x v i j) := sum_congr rfl fun i _ => frequency_weight_eq_sum wt fun v => hx v i
        _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem weighted_mono_of_typeClass (ψ : WeightedValuationBounds V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, coordinateSubmodule (fun _ a => a) T n τ ≠ 0 →
      φ.val (coordinateSubmodule (fun _ a => a) T n τ) ≤ ψ.val (coordinateSubmodule (fun _ a => a) T n τ)) :
    φ.weightedValue T wt ≤ ψ.weightedValue T wt :=
  φ.weighted_value_le h0 fun n τ hp => by linarith [h n τ hp, ψ.val_typeClass_add_le (fun _ a => a) wt T n τ hp]

private theorem weighted_bigTensor_le {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u : Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.weightedValue (bigTensor fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.weightedValue (T (u i)) wt := by
  induction n with
  | zero =>
    have h0 : (bigTensor fun i => T (u i)) ≠ 0 := bigTensor_ne_zero hu
    have h1 : (bigTensor fun i => T (u i)) = scale2 0 (0 : (∀ v, X v) → ℚ) := funext fun _ => by simp [bigTensor, scale2]
    have h2 := φ.weighted_zero_eq_val h0
    rw [h1, φ.val_tensor_pow_zero] at h2
    simpa [h1, Pi.zero_def] using h2.le
  | succ n ih =>
    have ht : ∀ i : Fin n, T (u i.succ) ≠ 0 := fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.weighted_tensor_le (hu 0) (bigTensor_ne_zero ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.weighted_le_of_pullback (fun _ a => (a 0, fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (bigTensor_ne_zero hu)
      fun v a => (Fin.sum_univ_succ _).le

private theorem exists_typeClass_decomposition {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      coordinateSubmodule (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + frequencyWeight wt τ ≤ ∑ i, φ.weightedValue (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, left_independent_input_proof (fun a => a) (z v) = τ v then bigTensor (fun i => T (u i)) z else 0,
    funext fun z => ?_, fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [slice_eq_pow_of_counts_eq _ _ hz, scale2, bigTensor, Finset.sum_apply, Fintype.prod_sum]
    · simp [slice_eq_zero_of_counts_ne _ _ hz]
  · have hT (i : Fin n) : T (u i) ≠ 0 := fun h => hu <| funext fun z => by
      simp [bigTensor, prod_eq_zero (f := fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT, le_trans ?_ (φ.weighted_bigTensor_le T wt u hT)⟩
    rw [← one_mul (φ.weightedValue _ _), ← Nat.cast_one (R := ℝ)]
    exact φ.masked_pullback_le_weighted_value (fun _ a _ => a) (fun v a => left_independent_input_proof (fun a => a) a = τ v)
      (fun x hx => by simp [scale2, hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [frequency_weight_eq_sum wt hx]) hu

theorem weighted_sum_le_add_log_card {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.weightedValue (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.weightedValue (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  classical
  refine φ.weighted_value_le hs fun n τ hp => ?_
  obtain ⟨W, hW, hle⟩ := φ.exists_typeClass_decomposition T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - frequencyWeight wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
    linarith
  · have h1 : ∑ i, φ.weightedValue (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [(hle u hu).2]

private theorem val_sum_le_logSumExp_classes {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K) := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u / G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hcard : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w)
    (fun u hu => by linarith [h u hu, hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) := by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u / G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)], sum_const, nsmul_eq_mul, card_univ]
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]

private theorem weighted_sum_le_logSumExp {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.weightedValue (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.weightedValue (T m) wt / G)) := by
  classical
  refine HasLogSliceBound.weighted_value_le (C := φ.G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hle⟩ := φ.exists_typeClass_decomposition T wt n τ
  rw [hW] at hp ⊢
  have h1 := φ.val_sum_le_logSumExp_classes W (K := M → Fin (n + 1)) (fun u m => ⟨left_independent_input_proof (fun a =>
      a) u m, count_lt_length_succ ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2 : ∑ u : Fin n → M, Real.exp ((∑ i, φ.weightedValue (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.weightedValue (T m) wt / G)) ^ n := by
      simp only [sum_div, Real.exp_sum, Fintype.sum_pow]
    simp only [h2, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc : left_independent_input_proof (fun a => a) u = left_independent_input_proof (fun a => a) u' :=
      funext fun m => congrArg Fin.val (congrFun h m)
    rw [sum_eq_sum_mul_count (fun a => a) u fun m => φ.weightedValue (T m) wt,
      sum_eq_sum_mul_count (fun a => a) u' fun m => φ.weightedValue (T m) wt, hc]

theorem exp_weighted_sum_le {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.weightedValue (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.weightedValue (T m) wt / G) := by
  classical
  have hmem (m : M) : m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0 := by simp
  have hT : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m := by rw [← sum_subtype _ hmem, sum_filter_ne_zero]
  have h1 := φ.weighted_sum_le_logSumExp (fun m : {m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.weightedValue (T m) wt / G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, (hmem m₀).2 hm₀⟩)).1 h1

theorem exists_typeClass_lower_bound (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ) :
    ∃ τ, coordinateSubmodule c T n τ ≠ 0 ∧ n * (φ.weightedValue T fun v a =>
        β v (c v a)) ≤ φ.val (coordinateSubmodule c T n τ) + frequencyWeight β τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), coordinateSubmodule c T n (fun v l => τ v l) ≠ 0 :=
      sum_slices_eq_tensor_pow c T n ▸ tensorPow_ne_zero h0 n
  obtain ⟨τ₀, -, hSummandNeZero⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) => coordinateSubmodule c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (coordinateSubmodule c T n fun v l => τ v l) + frequencyWeight β fun v l => τ v l) ⟨τ₀, by simpa using hSummandNeZero⟩
  refine ⟨_, (mem_filter.1 hτ).2, ?_⟩
  rw [← φ.weighted_tensorPow h0, ← log_card_frequency_profiles, ← sum_slices_eq_tensor_pow c T n]
  refine φ.weighted_sum_le_add_log_card _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.weighted_zero_eq_val hσ]
  exact φ.weighted_le_add_of_le hσ fun z hz => by simp [frequency_weight_eq_sum β (counts_eq_of_slice_ne_zero hz)]

end WeightedValuationBounds
end AuxiliaryTheory.PlanarValuation
