/- Reading edition
Characterizes nonzero entries of scheme tensors and their multiplicity slices by
assignments with prescribed counts, and proves integrality from explicit entry formulas.
-/

module

public import P.Auxiliary.S.SchemeTypeModels
public import P.Auxiliary.J.JointWordCountsAndEntropyBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeSliceEstimates
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : Scheme2 BinaryIndex ρ κ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem scheme_labels_injective {r r' : ρ} {i i' : κ} {ω ω' : CMFieldProperties2 I j}
    (h : schemeAssignment s I E j r i ω = schemeAssignment s I E j r' i' ω') : r = r' ∧ i = i' ∧ ω = ω' := by
  have ho := congrFun h (.inl false)
  have ht := congrFun h (.inl true)
  simp only [schemeAssignment, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at ho ht
  exact ⟨ht.1, ho.1, CMFieldProperties2.class_word_bot_injective ho.2⟩

theorem scheme_tensor_assignment (r : ρ) (i : κ) (ω : CMFieldProperties2 I j) : schemeTensor s I E j
    (schemeAssignment s I E j r i ω) = s.v r i := by
  rw [schemeTensor, sum_eq_single r, sum_eq_single i, sum_eq_single ω, ite_eq_left rfl]
  · exact fun ω' _ h => ite_eq_right fun e => h (scheme_labels_injective e).2.2.symm
  · simp
  · exact fun i' _ h => sum_eq_zero fun _ _ => ite_eq_right fun e => h (scheme_labels_injective e).2.1.symm
  · simp
  · exact fun r' _ h => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      ite_eq_right fun e => h (scheme_labels_injective e).1.symm
  · simp

theorem exists_assignment_of_ne_zero {z : SchemeVertex E → SchemeAlphabet ρ κ I j} (h : schemeTensor s I E j z ≠ 0) :
    ∃ r i ω, z = schemeAssignment s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨r, i, ω, by simpa using h3⟩

theorem scheme_tensor_integral : Integral (schemeTensor s I E j) := fun z => by
  rcases eq_or_ne (schemeTensor s I E j z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, rfl, -⟩ := exists_assignment_of_ne_zero h
    exact ⟨s.v r i, scheme_tensor_assignment r i ω⟩

def stepIndex (r : ρ) (i : κ) : SchemeVertex E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

omit [Fintype ρ] [Fintype κ] in
theorem scheme_assignment_fst (r : ρ) (i : κ) (ω : CMFieldProperties2 I j) (v : SchemeVertex E) :
    (schemeAssignment s I E j r i ω v).1 = stepIndex r i v := by
  rcases v with (_ | _) | _ <;> rfl

def int_matrix_ext_of_mod_mul_vec (s : Scheme2 BinaryIndex ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n →
    κ) (ω : Fin n → CMFieldProperties2 I j) (v : SchemeVertex E)
    (k : Fin n) : SchemeAlphabet ρ κ I j :=
  schemeAssignment s I E j (r k) (i k) (ω k) v

structure AdmissibleIndexWords (s : Scheme2 BinaryIndex ρ κ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) : Prop where
  type : ∀ v, left_independent_input_proof (fun a => a) (fun k => stepIndex (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem assignment_word_counts (ω : Fin n → CMFieldProperties2 I j) (v : SchemeVertex E) :
    left_independent_input_proof (fun a => a.1) (int_matrix_ext_of_mod_mul_vec s E r i ω v) =
        left_independent_input_proof (fun a => a) fun k => stepIndex (r k) (i k) v :=
  funext fun _ => count_eq_of_iff fun k => by rw [int_matrix_ext_of_mod_mul_vec, scheme_assignment_fst]

theorem AdmissibleIndexWords.slice_apply_eq_prod (h : AdmissibleIndexWords s τ r i) (ω : Fin n → CMFieldProperties2 I j) :
    typeModel s I E j n τ (int_matrix_ext_of_mod_mul_vec s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) := by
  rw [typeModel, slice_eq_pow_of_counts_eq _ _ fun v => (assignment_word_counts ω v).trans (h.type v)]
  exact prod_congr rfl fun k _ => scheme_tensor_assignment (r k) (i k) (ω k)

theorem AdmissibleIndexWords.slice_apply_ne_zero (h : AdmissibleIndexWords s τ r i) (ω : Fin n → CMFieldProperties2 I j) :
    typeModel s I E j n τ (int_matrix_ext_of_mod_mul_vec s E r i ω) ≠ 0 := by
  rw [h.slice_apply_eq_prod]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem exists_admissible_of_apply_ne_zero {z : SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j} (h : typeModel s I E j n τ z ≠ 0) :
    ∃ r i ω, AdmissibleIndexWords s τ r i ∧ z = int_matrix_ext_of_mod_mul_vec s E r i ω := by
  choose r i ω hz hWitness using fun k =>
    exists_assignment_of_ne_zero (prod_ne_zero_iff.1 (pow_ne_zero_of_slice_ne_zero h) k (mem_univ k))
  obtain rfl : z = int_matrix_ext_of_mod_mul_vec s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (assignment_word_counts ω v).symm.trans (counts_eq_of_slice_ne_zero h v), hWitness⟩, rfl⟩

theorem exists_admissible_of_slice_ne_zero (h : typeModel s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → CMFieldProperties2 I j), AdmissibleIndexWords s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := exists_admissible_of_apply_ne_zero hz
  exact ⟨r, i, ω, ho⟩

theorem scheme_slice_integral : Integral (typeModel s I E j n τ) := fun z => by
  rcases eq_or_ne (typeModel s I E j n τ z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, ho, rfl⟩ := exists_admissible_of_apply_ne_zero h
    exact ⟨∏ k, s.v (r k) (i k), by rw [ho.slice_apply_eq_prod, Int.cast_prod]⟩

omit [Fintype ρ] [Fintype κ] in
theorem AdmissibleIndexWords.mapVector (h : AdmissibleIndexWords s τ r i) : left_independent_input_proof (fun a => a) i = colCount τ := by
  funext c
  rw [colCount, ← h.type]
  exact count_eq_of_iff fun _ => Sum.inl_injective.eq_iff.symm

omit [Fintype ρ] [Fintype κ] in
theorem AdmissibleIndexWords.row (h : AdmissibleIndexWords s τ r i) : left_independent_input_proof (fun a =>
    a) r = trueRowMultiplicity τ := by
  funext c
  rw [trueRowMultiplicity, ← h.type]
  exact count_eq_of_iff fun _ => Sum.inr_injective.eq_iff.symm

end AuxiliaryTheory.PlanarValuation.SchemeSliceEstimates
