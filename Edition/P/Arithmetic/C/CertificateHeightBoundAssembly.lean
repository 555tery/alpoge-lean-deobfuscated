/- Reading edition
Compares the height of a vector padded by one with that of a covering coordinate vector
and combines this with the bound hypotheses to prove the certificate height bound
statement.
-/

import P.Arithmetic.C.CertificateQuotientAndAlgebraicSizes

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial NumberField Module Height StatementData V.SchemeSetting2 V.Vojta

namespace CertificateHeightBoundStep

theorem val_eq_aeval_val_X (hL : SignedPolynomialCorrectness) {R : Type} [CommRing R] (p : SearchProcedure2) (z : ℕ → R) :
    p.val z = aeval z (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hL p p).2.2.2.2.2.1 R z

theorem logHeight_cons_one_le {F : Type} [Field F] [NumberField F] {N M : ℕ} (y : Fin N → F)
    (y' : Fin (M + 1) → F) (h0 : y' 0 = 1) (h : ∀ k, y k = 0 ∨ ∃ j, y k = y' j) :
    logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := by
  have h1 : ∀ k, ∃ o : Fin (M + 1) ⊕ Fin 1, y k = Sum.elim y' (0 : Fin 1 → F) o := fun k =>
    (h k).elim (fun e => ⟨.inr 0, by simp [e]⟩) fun ⟨j, e⟩ => ⟨.inl j, by simp [e]⟩
  choose φ hφ using h1
  have e : (Fin.cons 1 y : Fin (N + 1) → F) =
      Sum.elim y' (0 : Fin 1 → F) ∘ (Fin.cons (Sum.inl 0) φ : Fin (N + 1) → Fin (M + 1) ⊕ Fin 1) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [h0]
    · simp [hφ]
  rw [e]
  exact (logHeight_comp_le _ _).trans (logHeight_sumElim_zero_eq y').le

end CertificateHeightBoundStep

open CertificateHeightBoundStep in
theorem certificate_height_bound_proof : CertificateHeightBoundStep := by
  intro hL hB hC hLAuxiliary2 hHeightSum
  refine ⟨certificateSize, primrec_instance_size_bound.to_comp, fun G hG N T c η x s hT hg hWitness hbelow hs => ?_⟩
  have hAtomCount2 : certificateSize (T, c) ≤ s := hs
  simp only [certificateSize] at hAtomCount2
  have hlen := hWeightPos hWitness
  by_cases hD : c.1.val (selectCoordinates T x) = 0
  · exact Or.inl (exceptional_of_denominator_zero hC hB hWitness (by omega) hD)
  by_cases hR : IsExceptionalOn (G s + s) T x
  · exact Or.inl hR
  right
  obtain ⟨⟨δ, hδ⟩, -⟩ := hHeightSum (coordField c N T η) T.length (etaElem hWitness hT) (selected_params_transcendence_basis hWitness hT hL hg)
  choose T' hT' using exists_coord_eq_etaElem hWitness hT δ hg
  intro F _ _ i y hy
  let intToComplex : ℕ → ℂ := prepend (1 / c.1.val (selectCoordinates T η)) (selectCoordinates (List.range N) η)
  let finiteBlockFiltration : ℕ → F := prepend (1 / c.1.val (selectCoordinates T (extendByZero12 y))) (extendByZero12 y)
  have hStepError := transfer_aeval_eq hWitness hT hbelow hD i hy
  let y' : Fin ((pair2 hWitness δ).M + 1) → F := fun j => (c.2.1.getD j []).val finiteBlockFiltration
  have hCoord : ∀ j, aeval intToComplex (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = c.coord2 N T η j := fun j =>
    (val_eq_aeval_val_X hL _ intToComplex).symm
  have hy' : ∀ j : Fin ((pair2 hWitness δ).M + 1), aeval finiteBlockFiltration (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = y' j := fun j =>
    (val_eq_aeval_val_X hL _ finiteBlockFiltration).symm
  have hX : ∀ k < N, aeval intToComplex (X (k + 1) : MvPolynomial ℕ ℤ) = η k := fun k hk => by
    simp [intToComplex, representativeOrZero_range, hk]
  have hXPoly : ∀ k (hk : k < N), aeval finiteBlockFiltration (X (k + 1) : MvPolynomial ℕ ℤ) = y ⟨k, hk⟩ := fun k hk => by
    simp [finiteBlockFiltration, extendByZero12, hk]
  have hQs : ∀ b : Fin ((pair2 hWitness δ).M + 1), size (c.2.2.1.getD b []) ≤ s := fun b =>
    (map_getD_le_sum _ [] size rfl b).trans (by omega)
  have formHeight2 : ∀ k : ℕ, size (c.2.2.2.2.1.getD k ([], [])).1 + size (c.2.2.2.2.1.getD k ([], [])).2 ≤
      (c.2.2.2.2.1.map fun u => size u.1 + size u.2).sum := fun k =>
    map_getD_le_sum _ ([], []) (fun u => size u.1 + size u.2) rfl k
  have hBControl := hG s (pair2 hWitness δ) T' c.2.2.2.1 (fun k => fieldFormValue c N T η k)
    (by show c.2.1.length - 1 + 1 ≤ s; omega)
    (by convert algebraic_independent_selected_params hWitness hT hg using 1; funext l; exact hT' l)
    (fun b => alg_of_size_coord_over_base hWitness hT δ T' hT' hL hC hB b (hQs b))
    (fun _ => bounded_one hB s)
    (by show c.2.2.2.1 + (T.length + 1) ≤ s; omega)
    (fun k => quot_of_size_cert_entry_div_pow hWitness hT δ hδ T' hT' hC hB hg k (by have := formHeight2 k; omega)
      (by have := formHeight2 k; omega))
    ⟨0, rfl⟩
    (fun k => is_log_form_of_certificate hWitness hT δ hδ hL hLAuxiliary2 k.2)
    (by simpa [Fin.val_succ] using algebraic_independent_form_ratios hWitness hT hL hg)
    F y' ?_
  · rcases hBControl with hE | hH
    · refine absurd ?_ hR
      have hu : ∀ l, i ((y' ∘ T') l) = x (T.get l) := by
        intro l
        have hl : T.get l < N := hT _ (List.get_mem _ _)
        have e := hStepError (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD (T' l) [])) (X (T.get l + 1))
          (by rw [hCoord, hX _ hl]; exact congrArg Subtype.val (hT' l))
        rw [hy', hXPoly _ hl] at e
        show i (y' (T' l)) = _
        rw [e, hy]
      obtain ⟨H, hHNonneg, hb, h0⟩ := exceptional_of_embedded_tuple i (y' ∘ T') hu hE
      exact ⟨H, hHNonneg, bounded_mono224 hB (by omega) hb, h0⟩
    · have h0 : y' 0 = 1 := by
        have e := hStepError (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD 0 [])) 1
          (by rw [hCoord, map_one]; exact hWitness.2.1)
        rw [map_one] at e
        rw [← hy' 0]
        simp only [Fin.val_zero]
        exact e
      have hk : ∀ k, y k = 0 ∨ ∃ j, y k = y' j := by
        intro k
        rcases hWitness.2.2.2.2.1 k k.2 with h | ⟨j, hj, h⟩
        · left
          have e := hStepError (X (k + 1)) 0 (by rw [hX _ k.2, map_zero]; exact h)
          rw [map_zero, hXPoly _ k.2] at e
          exact e
        · right
          have hj' : j < (pair2 hWitness δ).M + 1 := by show j < c.2.1.length - 1 + 1; omega
          refine ⟨⟨j, hj'⟩, ?_⟩
          have e := hStepError (X (k + 1)) (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j []))
            (by rw [hX _ k.2, hCoord]; exact h)
          rw [hXPoly _ k.2] at e
          exact e.trans (hy' ⟨j, hj'⟩)
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      have h3 := (div_le_iff₀ hd).1 hH
      calc logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := logHeight_cons_one_le y y' h0 hk
        _ ≤ G (s + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := h3
        _ = _ := by push_cast; ring
  · intro f hf
    have h1 : aeval intToComplex (aeval (fun j : Fin ((pair2 hWitness δ).M + 1) =>
        SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) f) = 0 := by
      rw [aeval_aeval11]
      simp only [hCoord]
      have h4 := congrArg (coordFieldSubtype c N T η) hf
      rw [map_zero, ringHom_map_aeval] at h4
      exact h4
    have h2 := transfer hWitness hT hbelow hD i hy _ h1
    rw [aeval_aeval11] at h2
    convert h2 using 3
    funext j
    exact (hy' j).symm

end ArithmeticCore.SearchHeights2
