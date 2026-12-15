/- Reading edition
Establishes scaling, admissibility, and finitary-GL transport properties for coordinate
vectors and dual forms, and defines the projective-line reflection matrix relating
projective vectors and projective forms up to nonzero scalars.
-/

module

public import P.PrimeCoordinates.F.FinitaryLinearActionsAndDuality

@[expose] public section

open Filter
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PairCompatibility
variable {p : ℕ} [Fact p.Prime]

theorem e_zero_add_e_one_ne_zero : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordForm2 p 0) h
theorem vectorToForm_e_zero_add_e_one : vectorToForm (e p 0 + e p 1) = coordForm2 p 0 +
    coordForm2 p 1 := by rw [vectorToForm_add, vectorToForm_e, vectorToForm_e]
theorem admissible_coordForm_zero_add_one : IsAdmissibleForm p (coordForm2 p 0 + coordForm2 p 1) := by
  rw [← vectorToForm_e_zero_add_e_one]; exact admissible_vectorToForm e_zero_add_e_one_ne_zero
theorem formToVector_coordForm_zero_add_one : formToVector (coordForm2 p 0 + coordForm2 p 1) = e p 0 + e p 1 := by
  rw [← vectorToForm_e_zero_add_e_one, formToVector_vectorToForm e_zero_add_e_one_ne_zero]
theorem admissible_smul_iff2 {c : ZMod p} (hc : c ≠ 0) {φ : CoordDual p} : IsAdmissibleForm p (c • φ) ↔ IsAdmissibleForm p φ :=
  ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem formToVector_smul {c : ZMod p} (hc : c ≠ 0) {φ : CoordDual p} (h : IsAdmissibleForm p φ) : formToVector (c • φ) =
    c • formToVector φ := by
  conv_lhs => rw [← vectorToForm_formToVector h, ← vectorToForm_smul]
  exact formToVector_vectorToForm (smul_ne_zero hc (formToVector_ne_zero h))
theorem embedForm_smul (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : CoordDual p) : embedForm ι (c • φ) = c • embedForm ι φ := rfl

theorem exists_coordForm_ne_zero {v : CoordSpace p} (hWitness : v ≠ 0) : ∃ i, coordForm2 p i v ≠ 0 := Finsupp.ne_iff.1 hWitness
theorem exists_eval_ne_zero_of_admissible2 {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) : ∃ v, φ v ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem exists_gl_map_basis_and_normalized_dual {v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (h : φ v ≠ 0) :
    ∃ g : finitaryGL p, g.1 (e p 0) = v ∧ dualAction g (coordForm2 p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_partition_chain_coordinates (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ h]
  exact ⟨g, hg 0⟩

theorem exists_renaming_transport (ι : ℕ ↪ ℕ) : ∃ g : finitaryGL p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = embedVector ι v) ∧
    ∀ φ ∈ [coordForm2 p 0, coordForm2 p 1, coordForm2 p 0 + coordForm2 p 1], dualAction g φ = embedForm ι φ := by
  obtain ⟨c, hWitness, hφ, -⟩ := exists_eventually_reindex_sequence (p := p) ι
  obtain ⟨n, h⟩ := (((hWitness (e p 0)).and ((hWitness (e p 1)).and (hWitness (e p 0 + e p 1)))).and
    ((hφ _ (admissible_coordForm 0)).and ((hφ _ (admissible_coordForm 1)).and (hφ _ admissible_coordForm_zero_add_one)))).exists
  exact ⟨c n, by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using h⟩

def coordinateTransform (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)

theorem reflect_smul_infty : coordinateTransform p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [coordinateTransform]
theorem reflect_smul_zero : coordinateTransform p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_ite]; simp [coordinateTransform]
theorem reflect_smul_coe_ne_zero {s : ZMod p} (hs : s ≠ 0) : coordinateTransform p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  rw [OnePoint.smul_some_eq_ite]; simp [coordinateTransform, hs, div_eq_mul_inv]

theorem projectiveVector_reflect_form_duality (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ vectorToForm (projectiveVector s) = c • projectiveForm2 (coordinateTransform p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ projectiveForm2 s = vectorToForm (c • projectiveVector (coordinateTransform p • s)) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [reflect_smul_infty]
    exact ⟨⟨-1, by simp, by simp [projectiveVector, projectiveForm2]⟩, 1, one_ne_zero, by simp [projectiveVector, projectiveForm2]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · rw [reflect_smul_zero]
      exact ⟨⟨1, one_ne_zero, by simp [projectiveVector, projectiveForm2]⟩, -1, by simp,
        by rw [vectorToForm_smul]; simp [projectiveVector, projectiveForm2]⟩
    · rw [reflect_smul_coe_ne_zero hs]
      refine ⟨⟨-s, by simpa, ?_⟩, s, hs, ?_⟩
      · simp [projectiveVector, projectiveForm2, vectorToForm_add, vectorToForm_smul, smul_sub, smul_smul, hs]
      · rw [vectorToForm_smul]
        simp only [projectiveVector, projectiveForm2, vectorToForm_add, vectorToForm_smul, vectorToForm_e, smul_add, smul_smul, mul_neg,
          mul_inv_cancel₀ hs]
        rw [neg_one_smul, sub_eq_add_neg]

end AuxiliaryTheory.PrimeCoordinates.PairCompatibility
