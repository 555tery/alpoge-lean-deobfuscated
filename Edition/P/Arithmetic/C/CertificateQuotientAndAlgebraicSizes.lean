/- Reading edition
Establishes quotient-size and algebraic-size bounds for coordinates and scaled rational
expressions constructed from a certificate over an algebraically independent coordinate
tuple.
-/

import P.Arithmetic.C.CertificateChartsAndLogForms

noncomputable section

namespace ArithmeticCore.SearchHeights2.CertificateHeightBoundStep

open MvPolynomial V.SchemeSetting2 V.Vojta Module StatementData

variable {c : Certificate} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (hWitness : c.IsValidCertificate N T η) (hT : ∀ i ∈ T, i < N)
  (δ : Basis (Fin T.length) (coordField c N T η) (Derivation ℚ (coordField c N T η) (coordField c N T η)))
  (hδ : ∀ l a, δ l (etaElem hWitness hT a) = if l = a then 1 else 0)

include hWitness hT in
theorem exists_coord_eq_etaElem (hg : SelectedAlgebraicIndependent T η) (l : Fin T.length) :
    ∃ j : Fin ((pair2 hWitness δ).M + 1), coordElem c N T η j = etaElem hWitness hT l := by
  have hNonzero : etaElem hWitness hT l ≠ 0 := (algebraic_independent_selected_params hWitness hT hg).ne_zero l
  rcases hWitness.2.2.2.2.1 (T.get l) (hT _ (List.get_mem _ _)) with h | ⟨j, hj, h⟩
  · exact absurd (Subtype.ext h) hNonzero
  · refine ⟨⟨j, ?_⟩, Subtype.ext h.symm⟩
    show j < c.2.1.length - 1 + 1
    have := hWeightPos hWitness
    omega

variable (T' : Fin T.length → Fin ((pair2 hWitness δ).M + 1)) (hT' : ∀ l, coordElem c N T η (T' l) = etaElem hWitness hT l)

include hδ hT' in
theorem logJacobian_eq_prod_inv : (pair2 hWitness δ).logJacobian2 ((pair2 hWitness δ).x ∘ T') = ∏ l, (etaElem hWitness hT l)⁻¹ := by
  rw [Pair.logJacobian2, ← Matrix.det_diagonal]
  congr 1
  ext a l
  simp only [Function.comp_apply, hT', Matrix.of_apply, Matrix.diagonal_apply]
  rw [hδ]
  by_cases h : a = l
  · subst h
    simp
  · simp [h, Ne.symm h]

include hT' in
theorem quot_of_size_poly_ratio_div_pow (hC : PolyFamilyClosure) (hB : PolynomialBoundProperties) (hg : SelectedAlgebraicIndependent T η) (A B : SearchProcedure2) (m : ℕ) {g : ℕ}
    (hA : size A + T.length * m ≤ g) (hBs : size B ≤ g) :
    QuotOfSize2 g (pair2 hWitness δ).x (A.val (coordElem c N T η) / B.val (coordElem c N T η) / (∏ l, (etaElem hWitness hT l)⁻¹) ^ m) := by
  let vA : ℕ → MvPolynomial (Fin ((pair2 hWitness δ).M + 1)) ℤ := fun j =>
    if h : j < (pair2 hWitness δ).M + 1 then X ⟨j, h⟩ else 0
  have hvAux7 : ∀ p : SearchProcedure2, aeval (pair2 hWitness δ).x (p.val vA) = p.val (coordElem c N T η) := by
    intro p
    rw [← AlgHom.coe_toRingHom, ringHom_map_val]
    congr 1
    funext j
    by_cases h : j < (pair2 hWitness δ).M + 1
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, AlgHom.coe_toRingHom, aeval_X]
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, map_zero]
      have h2 : ¬ j < c.2.1.length - 1 + 1 := h
      have := hWeightPos hWitness
      exact (field_coord_eq_zero_of_ge c N T η (by omega)).symm
  have hvACases : ∀ k, vA k = 0 ∨ ∃ t, vA k = X t := fun k => by
    by_cases h : k < (pair2 hWitness δ).M + 1
    · exact Or.inr ⟨⟨k, h⟩, by simp only [vA, h, ↓reduceDIte]⟩
    · exact Or.inl (by simp only [vA, h, ↓reduceDIte])
  have hNonzero : ∀ l, etaElem hWitness hT l ≠ 0 := (algebraic_independent_selected_params hWitness hT hg).ne_zero
  by_cases hB0 : B.val (coordElem c N T η) = 0
  · refine ⟨0, 1, (hB _ (Fin 1) g g 0 0).2.1, bounded_one hB g, by simp, ?_⟩
    simp [hB0]
  · refine ⟨A.val vA * ∏ l, X (T' l) ^ m, B.val vA, ?_, bounded_mono224 hB hBs (hC.bounded B vA hvACases), ?_, ?_⟩
    · have h3 := bounded_mul66 hB (hC.bounded A vA hvACases) (bounded_prod_X_pow hB Finset.univ T' m)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      exact bounded_mono224 hB hA h3
    · rwa [hvAux7]
    · rw [map_mul, hvAux7, hvAux7, map_prod]
      simp only [map_pow, aeval_X, hT']
      rw [Finset.prod_inv_distrib, inv_pow, div_inv_eq_mul, Finset.prod_pow]
      field_simp

include hδ hT' in
theorem quot_of_size_cert_entry_div_pow (hC : PolyFamilyClosure) (hB : PolynomialBoundProperties) (hg : SelectedAlgebraicIndependent T η) {g : ℕ} (i : ℕ)
    (hA : size (c.2.2.2.2.1.getD i ([], [])).1 + T.length * c.2.2.2.1 ≤ g)
    (hBs : size (c.2.2.2.2.1.getD i ([], [])).2 ≤ g) :
    QuotOfSize2 g (pair2 hWitness δ).x (fieldFormValue c N T η i / (pair2 hWitness δ).logJacobian2 ((pair2 hWitness δ).x ∘ T') ^ c.2.2.2.1) := by
  rw [logJacobian_eq_prod_inv hWitness hT δ hδ T' hT']
  exact quot_of_size_poly_ratio_div_pow hWitness hT δ T' hT' hC hB hg _ _ _ hA hBs

include hT' in
theorem alg_of_size_coord_over_base (hL : SignedPolynomialCorrectness) (hC : PolyFamilyClosure) (hB : PolynomialBoundProperties) {g : ℕ} (b : Fin ((pair2 hWitness δ).M + 1))
    (hQ : size (c.2.2.1.getD b []) ≤ g) : AlgOfSize2 g ((pair2 hWitness δ).x ∘ T') ((pair2 hWitness δ).x b) := by
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := hWeightPos hWitness
    omega
  obtain ⟨-, hs0, hs1⟩ := hWitness.2.2.2.1 b hb
  let varMap : ℕ → MvPolynomial (Option (Fin T.length)) ℤ :=
    prepend (X none) fun k => if h : k < T.length then X (some ⟨k, h⟩) else 0
  have hQEval2 : ∀ k, varMap k = 0 ∨ ∃ t, varMap k = X t := by
    intro k
    cases k with
    | zero => exact Or.inr ⟨none, rfl⟩
    | succ k =>
      by_cases h : k < T.length
      · exact Or.inr ⟨some ⟨k, h⟩, by simp [varMap, h]⟩
      · exact Or.inl (by simp [varMap, h])
  let ψ : MvPolynomial (Option (Fin T.length)) ℤ →+* coordField c N T η :=
    ((aeval fun o : Option (Fin T.length) => o.elim ((pair2 hWitness δ).x b) ((pair2 hWitness δ).x ∘ T') :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] coordField c N T η) : _ →+* _)
  have hRealization : ψ ∘ varMap = prepend (coordElem c N T η b) (etaElemOrZero hWitness hT) := by
    funext k
    cases k with
    | zero => simp [ψ, varMap]
    | succ k =>
      by_cases h : k < T.length
      · simp [ψ, varMap, h, etaElemOrZero, hT']
      · simp [ψ, varMap, h, etaElemOrZero]
  let φ : MvPolynomial (Option (Fin T.length)) ℤ →+* Polynomial (coordField c N T η) :=
    ((aeval fun o : Option (Fin T.length) => o.elim Polynomial.X fun l => Polynomial.C (etaElem hWitness hT l) :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] Polynomial (coordField c N T η)) : _ →+* _)
  have hφ : φ ∘ varMap = prepend Polynomial.X fun k => Polynomial.C (etaElemOrZero hWitness hT k) := by
    funext k
    cases k with
    | zero => simp [φ, varMap]
    | succ k =>
      by_cases h : k < T.length
      · simp [φ, varMap, h, etaElemOrZero]
      · simp [φ, varMap, h, etaElemOrZero]
  refine ⟨(c.2.2.1.getD b []).val varMap, fun h0 => poly_ne_zero_of_pderiv_ne_zero hL (c.2.2.1.getD b []) (coordElem c N T η b) (etaElemOrZero hWitness hT) ?_ ?_,
    bounded_mono224 hB hQ (hC.bounded _ varMap hQEval2), ?_⟩
  · intro e
    apply hs1
    rw [← embedding_field_coord, ← embedding_val_prepend_params hWitness hT, e, map_zero]
  · have h3 := ringHom_map_val φ varMap (c.2.2.1.getD b [])
    rw [h0, map_zero, hφ] at h3
    exact h3.symm
  · have h3 := ringHom_map_val ψ varMap (c.2.2.1.getD b [])
    rw [hRealization] at h3
    exact h3.trans (coordFieldSubtype_injective c N T η ((embedding_val_prepend_params hWitness hT _ _).trans (hs0.trans (map_zero _).symm)))

end ArithmeticCore.SearchHeights2.CertificateHeightBoundStep
