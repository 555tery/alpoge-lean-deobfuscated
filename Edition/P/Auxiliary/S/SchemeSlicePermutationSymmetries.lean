/- Reading edition
Constructs coordinate permutations preserving scheme slices and proves transitivity on
each distinguished coordinate support by permuting tensor factors and word positions.
-/

module

public import P.Auxiliary.S.SchemeTensorSliceSupport
public import P.Auxiliary.T.TensorReplicationAndFlatValuationBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeSliceEstimates

def tensorStabilizer {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) : Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def stabilizerProjection {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) : tensorStabilizer T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (tensorStabilizer T).subtype

theorem slice_invariant_of_perm_and_maps {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ∀ v, X v → X v) (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) : coordinateSubmodule c T n τ (fun v k => e k v (z v (σ k))) = coordinateSubmodule c T n τ z := by
  have hReindexEq (v : V) : left_independent_input_proof (c v) (fun k => e k v (z v (σ k))) =
      left_independent_input_proof (c v) (z v) := by
    rw [← counts_comp_perm (c v) (z v) σ]
    exact funext fun _ => count_eq_of_iff fun k => by rw [hc]
  by_cases h : ∀ v, left_independent_input_proof (c v) (z v) = τ v
  · rw [slice_eq_pow_of_counts_eq _ _ h, slice_eq_pow_of_counts_eq _ _ fun v => (hReindexEq v).trans (h v), scale2, scale2,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [slice_eq_zero_of_counts_ne _ _ h, slice_eq_zero_of_counts_ne _ _ fun h' => h fun v => (hReindexEq v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : Scheme2 BinaryIndex ρ κ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

def permuteWordPositions (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (SchemeAlphabet ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem permute_word_positions_assignment (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : CMFieldProperties2 I j)
    (v : SchemeVertex E) :
    permuteWordPositions g (schemeAssignment s I E j r i ω v) = schemeAssignment s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem scheme_tensor_permute_positions (g : Equiv.Perm (Fin (2 ^ j))) (z : SchemeVertex E → SchemeAlphabet ρ κ I j) :
    schemeTensor s I E j (fun v => permuteWordPositions g (z v)) = schemeTensor s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h : z = schemeAssignment s I E j r i ω ↔ (fun v => permuteWordPositions g (z v)) = schemeAssignment s I E j r i (g • ω) := by
    simp only [funext_iff, ← permute_word_positions_assignment, Equiv.apply_eq_iff_eq]
  by_cases hz : z = schemeAssignment s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (Fin n → SchemeAlphabet ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => permuteWordPositions (g k))

theorem move_mem_tensor_stabilizer (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ tensorStabilizer (typeModel s I E j n τ) :=
  slice_invariant_of_perm_and_maps σ (fun k _ => permuteWordPositions (g k)) (fun k =>
      scheme_tensor_permute_positions (g k)) fun _ _ _ => rfl

omit [Fintype ρ] [Fintype κ] in
theorem move_assignment_word (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) (r : Fin n → ρ) (i : Fin n → κ)
    (ω : Fin n → CMFieldProperties2 I j) (v : SchemeVertex E) : move σ g (int_matrix_ext_of_mod_mul_vec s E r i ω v) =
      int_matrix_ext_of_mod_mul_vec s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => permute_word_positions_assignment ..

theorem exists_move_of_type_model_ne_zero (b : Bool) {x x' : SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j}
    (hx : typeModel s I E j n τ x ≠ 0)
    (hx' : typeModel s I E j n τ x' ≠ 0) : ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := exists_admissible_of_apply_ne_zero hx
  obtain ⟨r', i', ω', ho', rfl⟩ := exists_admissible_of_apply_ne_zero hx'
  obtain ⟨σ, hσ⟩ := exists_perm_of_counts_eq ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (move_assignment_word ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [stepIndex] at hk <;> simp only [int_matrix_ext_of_mod_mul_vec, schemeAssignment, hg, hk]

omit [Fintype ρ] [Fintype κ] in
theorem column_assignment_eq_imp {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties2 I j}
    (h : int_matrix_ext_of_mod_mul_vec s E r i ω (.inl false) = int_matrix_ext_of_mod_mul_vec s E r' i' ω' (.inl false)) :
        i = i' ∧ ω = ω' := by
  simp only [funext_iff, int_matrix_ext_of_mod_mul_vec, schemeAssignment, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => CMFieldProperties2.class_word_bot_injective (funext (h k).2)⟩

omit [Fintype ρ] [Fintype κ] in
theorem row_assignment_eq_imp {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties2 I j}
    (h : int_matrix_ext_of_mod_mul_vec s E r i ω (.inl true) = int_matrix_ext_of_mod_mul_vec s E r' i' ω' (.inl true)) :
        r = r' ∧ ω = ω' := by
  simp only [funext_iff, int_matrix_ext_of_mod_mul_vec, schemeAssignment, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => CMFieldProperties2.class_word_bot_injective (funext (h k).2)⟩

theorem dyadic_scale_pos (j : ℕ) : 0 < dyadicScale j := Real.sqrt_pos.2 (by positivity)

theorem scheme_labels_eq_scaled_labels (E : Finset ℝ) (j : ℕ) (L : ℝ) : schemeLabels E j L =
    trapezoidPositions (fun e : E => e * dyadicScale j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem scheme_slice_symmetry_of_monotone (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (hMNonneg5 : 0 ≤ M) (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h : typeModel s I E j n τ ≠ 0) : ChainedSymmetricConfig (typeModel s I E j n τ) (fun e : E => e * dyadicScale j) (M * dyadicScale j)
      (tensorStabilizer (typeModel s I E j n τ)) (stabilizerProjection _) where
  ne := h
  hYNonneg3 := mul_nonneg hMNonneg5 (dyadic_scale_pos j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (dyadic_scale_pos j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (dyadic_scale_pos j).le⟩
  reindex_pullback x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := exists_admissible_of_apply_ne_zero hx
    obtain ⟨r', i', ω', -, rfl⟩ := exists_admissible_of_apply_ne_zero hx'
    obtain ⟨rfl, rfl⟩ := column_assignment_eq_imp ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := exists_admissible_of_apply_ne_zero hx
    obtain ⟨r', i', ω', -, rfl⟩ := exists_admissible_of_apply_ne_zero hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi : i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [int_matrix_ext_of_mod_mul_vec, schemeAssignment, ← hi]
    rw [CMFieldProperties2.class_word_eq_of_le (hmono _ (le_of_mul_le_mul_right hee (dyadic_scale_pos j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := exists_move_of_type_model_ne_zero b hx hx'
    ⟨⟨_, move_mem_tensor_stabilizer σ g⟩, hg⟩

end AuxiliaryTheory.PlanarValuation.SchemeSliceEstimates
