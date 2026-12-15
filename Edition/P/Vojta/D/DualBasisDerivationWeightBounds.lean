/- Reading edition
Shows that iterated derivations and dual-basis derivations applied to weighted elements of
a locally realizable germ stay weighted, with level increases controlled by powers of the
endpoint cut weight.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.Complete2 ArithmeticCore.UniformSelection.PolyNorms

namespace CoordinateDerivativeSetAssembly

private lemma small_mono11 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b')
    (hP : Small2 X b P) : Small2 X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

private lemma locally_realizable_of_level_add_weight_le {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.Admissible4 a X L k) (hL : L ≤ L') (hle : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) :
    𝒢.Admissible4 a X L' k' := by
  obtain ⟨hs, hLimitEq, hX, hH⟩ := h
  refine ⟨hs, hLimitEq.trans hL, hX, fun H hHNonneg hOff2 => hH H hHNonneg (small_mono11 (by omega) ?_ hOff2)⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hle)

private lemma endpointCutWeight_four_eq_sq (a : ℕ) : endpointCutWeight a 4 = endpointCutWeight a 2 * endpointCutWeight a 2 := by
  unfold endpointCutWeight; ring

private lemma add_two_le_endpointCutWeight_two (a : ℕ) : a + 2 ≤ endpointCutWeight a 2 := by
  unfold endpointCutWeight
  calc a + 2 ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _

private lemma weightedSimplex_iteratedDeriv {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : GermBasicProperties)
    {a X L : ℕ} (hX : 2 ≤ X) (hr : 𝒢.Admissible4 a X L 4) {ι : Type} (v : ι → Derivation ℚ 𝒢.K 𝒢.K)
    (hWitness : ∀ l i, 𝒢.weightedSimplex X (L + 2 * endpointCutWeight a 2) (v l (𝒢.T i))) {h : 𝒢.K} (hh : 𝒢.weightedSimplex X L h)
    (Λ : List ι) (hΛ : Λ.length < a) :
    𝒢.weightedSimplex X (L + (Λ.length + 2) * endpointCutWeight a 2) (iterDeriv v Λ h) := by
  induction Λ with
  | nil =>
    exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by simp) hh
  | cons l Λ ih =>
    simp only [List.length_cons] at hΛ ⊢
    have hc := add_two_le_endpointCutWeight_two a
    set c := endpointCutWeight a 2 with hcEq
    have hk : Λ.length + 3 ≤ c := by omega
    have hStageBound : 𝒢.Admissible4 a X (L + (Λ.length + 2) * c) 2 := by
      refine locally_realizable_of_level_add_weight_le hr (by omega) ?_
      rw [endpointCutWeight_four_eq_sq, ← hcEq]
      have : (Λ.length + 3) * c ≤ c * c := Nat.mul_le_mul_right c hk
      nlinarith
    have hEvalEq : ∀ i, 𝒢.weightedSimplex X (L + (Λ.length + 2) * c) (v l (𝒢.T i)) := fun i =>
      (hR F 𝒢 a X (L + 2 * c)).1 _ _ _ (by omega) le_rfl
        (by nlinarith) (hWitness l i)
    have := (hR F 𝒢 a X (L + (Λ.length + 2) * c)).2.2.2.2.2.1 _ (v l) hStageBound
      (ih (by omega)) hEvalEq
    have heq : L + (Λ.length + 2) * c + c = L + (Λ.length + 1 + 2) * c := by ring
    rw [heq] at this
    exact this

private lemma weightedSimplex_dualBasisDeriv_coord {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : GermBasicProperties)
    (hChainRule5 : PerturbationStabilityStatement) {a X L s : ℕ} (hX : 2 ≤ X) (hr : 𝒢.Admissible4 a X L 4) {t : Fin s → 𝒢.K}
    (ht : ∀ j, 𝒢.weightedSimplex X L (t j)) (I : Fin 𝒢.s → Fin s) (l i : Fin 𝒢.s) :
    𝒢.weightedSimplex X (L + 2 * endpointCutWeight a 2) (dualDerivation2 𝒢.D (t ∘ I) l (𝒢.T i)) := by
  have hc := add_two_le_endpointCutWeight_two a
  have hR5 : 𝒢.Admissible4 a X L 2 := locally_realizable_of_level_add_weight_le hr le_rfl (by
    rw [endpointCutWeight_four_eq_sq]; nlinarith)
  have hLocalAux6 : 𝒢.Admissible4 a X (L + endpointCutWeight a 2) 2 := locally_realizable_of_level_add_weight_le hr (by omega) (by
    rw [endpointCutWeight_four_eq_sq]; nlinarith)
  have hD := ((hR F 𝒢 a X L).2.1 hX).1.2
  set M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b k => 𝒢.D b ((t ∘ I) k) with hM
  have hEntryBound : ∀ b k, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (M b k) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 _ (𝒢.D b) hR5 (ht (I k)) fun i => hD b i
  have hinv := ((hChainRule5 F 𝒢 a X (L + endpointCutWeight a 2) hLocalAux6).2.1 (Fin 𝒢.s) M
    (by rw [Fintype.card_fin]; exact hr.1) hEntryBound).2.1 l i
  have hVal2 : dualDerivation2 𝒢.D (t ∘ I) l (𝒢.T i) = M⁻¹ l i := by
    rw [dualDerivation2, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp only [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, 𝒢.dual, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hM]
  rw [hVal2, show L + 2 * endpointCutWeight a 2 = L + endpointCutWeight a 2 + endpointCutWeight a 2 by ring]
  exact hinv

private lemma add_mul_even_pow_le_succ_pow (a : ℕ) : a + a * (a + 1) ^ (2 * a) ≤ (a + 1) ^ (2 * a + 1) := by
  have h : a ≤ (a + 1) ^ (2 * a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact (Nat.le_succ a).trans (Nat.le_self_pow (by omega) _)
  rw [pow_succ]
  nlinarith

end CoordinateDerivativeSetAssembly

open CoordinateDerivativeSetAssembly in
theorem dual_basis_iterated_weight_bound : CoordinateDerivativeSetAssembly := by
  intro hR hChainRule5 F _ _ 𝒢 a X L s t h hr hs ht hh
  classical
  have hX : 2 ≤ X := hr.2.2.1
  have hna : 𝒢.s ≤ a := hr.1
  let g : (Σ k : Fin 𝒢.s, (Fin 𝒢.s → Fin s) × (Fin k → Fin 𝒢.s)) → 𝒢.K :=
    fun p => iterDeriv (dualDerivation2 𝒢.D (t ∘ p.2.1)) (List.ofFn p.2.2) h
  have hsub : coordinateDerivativeSet 𝒢.D t h ⊆
      ↑(Finset.univ.image t ∪ Finset.univ.image g) := by
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · simp
    · refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨⟨Λ.length, hΛ⟩, I, Λ.get⟩, Finset.mem_univ _, ?_⟩))
      simp only [g, List.ofFn_get]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_sigma]
    refine le_trans (add_le_add hs (Finset.sum_le_card_nsmul _ _ ((a + 1) ^ (2 * a)) ?_))
      ?_
    · intro k _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hna))
        ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega)))
    · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (add_le_add le_rfl (Nat.mul_le_mul_right _ hna)).trans (add_mul_even_pow_le_succ_pow a)
  · have hc := add_two_le_endpointCutWeight_two a
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by omega) (ht j)
    · have := weightedSimplex_iteratedDeriv hR hX hr _ (weightedSimplex_dualBasisDeriv_coord hR hChainRule5 hX hr ht I) hh Λ (by omega)
      refine (hR F 𝒢 a X _).1 _ _ _ (by omega) le_rfl ?_ this
      rw [endpointCutWeight_four_eq_sq]
      have : (Λ.length + 2) * endpointCutWeight a 2 ≤ endpointCutWeight a 2 * endpointCutWeight a 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega

end ArithmeticCore.V.AtlasAssembly
