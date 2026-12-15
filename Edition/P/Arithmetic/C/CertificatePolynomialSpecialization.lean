/- Reading edition
Encodes a selected denominator as a polynomial, handles exceptional specializations, and
transfers polynomial identities involving its reciprocal to a finite tuple extended by
zero.
-/

import P.Arithmetic.P.PrimitiveRecursiveCertificateSize

noncomputable section

namespace ArithmeticCore.SearchHeights2.CertificateHeightBoundStep

open MvPolynomial V.SchemeSetting2 V.Vojta Height

theorem ringHom_map_aeval {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval w P) = aeval (f ∘ w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

def selectedDenominatorPoly (T : List ℕ) (D : SearchProcedure2) : MvPolynomial ℕ ℤ := D.val (selectCoordinates T X)

theorem aeval_selected_denominator_poly {E : Type} [CommRing E] (T : List ℕ) (D : SearchProcedure2) (w : ℕ → E) :
    aeval w (selectedDenominatorPoly T D) = D.val (selectCoordinates T w) := by
  have hX : ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) ∘ X = w :=
    funext fun i => aeval_X w i
  have h := ringHom_map_val ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) (selectCoordinates T X) D
  rw [comp_representative_or_zero _ (map_zero _), hX] at h
  exact h

def extendByZero12 {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) (l : ℕ) : F := if h : l < N then y ⟨l, h⟩ else 0

theorem representative_range_zero_extension {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) : selectCoordinates (List.range N) (extendByZero12 y) = extendByZero12 y := by
  funext l
  rw [representativeOrZero_range]
  split_ifs with h
  · rfl
  · simp [extendByZero12, h]

variable {c : Certificate} {N : ℕ} {T : List ℕ} {η x : ℕ → ℂ}

theorem embedding_comp_zero_extension {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j) :
    i ∘ extendByZero12 y = selectCoordinates (List.range N) x := by
  funext l
  rw [Function.comp_apply, representativeOrZero_range, extendByZero12]
  split_ifs with h
  · exact hy _
  · exact map_zero i

theorem exceptional_of_embedded_tuple {e : ℕ} {F : Type} [Field F] (i : F →+* ℂ) (u : Fin T.length → F)
    (hu : ∀ l, i (u l) = x (T.get l)) (h : Exceptional2 e u) : IsExceptionalOn e T x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := congrArg i h0
  rw [ringHom_map_aeval, map_zero] at h1
  rw [← h1]
  congr 2
  funext l
  exact (hu l).symm

theorem exceptional_of_denominator_zero (hC : PolyFamilyClosure) (hB : PolynomialBoundProperties) (hWitness : c.IsValidCertificate N T η) {e : ℕ}
    (he : size c.1 ≤ e) (hD : c.1.val (selectCoordinates T x) = 0) : IsExceptionalOn e T x := by
  let v : ℕ → MvPolynomial (Fin T.length) ℤ := fun k => if h : k < T.length then X ⟨k, h⟩ else 0
  have hv' : ∀ w : ℕ → ℂ, c.1.val (selectCoordinates T w) = aeval (fun l => w (T.get l)) (c.1.val v) := by
    intro w
    rw [← AlgHom.coe_toRingHom, ringHom_map_val]
    congr 1
    funext k
    by_cases h : k < T.length
    · simp [v, h, representativeOrZero_of_lt_length _ _ h]
    · simp [v, h, representative_or_zero_eq_zero_of_ge _ _ (not_lt.1 h)]
  refine ⟨c.1.val v, fun h0 => hWitness.1 ?_, bounded_mono224 hB he (hC.bounded c.1 v fun k => ?_), ?_⟩
  · rw [hv' η, h0, map_zero]
  · by_cases h : k < T.length
    · exact Or.inr ⟨⟨k, h⟩, by simp [v, h]⟩
    · exact Or.inl (by simp [v, h])
  · rw [← hv' x]
    exact hD

variable (hWitness : c.IsValidCertificate N T η) (hT : ∀ i ∈ T, i < N) (hbelow : PrefixSpecialises N η x)
  (hD : c.1.val (selectCoordinates T x) ≠ 0) {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j)

include hWitness hT hbelow hD hy in
theorem transfer (Φ : MvPolynomial ℕ ℤ)
    (h : aeval (prepend (1 / c.1.val (selectCoordinates T η)) (selectCoordinates (List.range N) η)) Φ = 0) :
    aeval (prepend (1 / c.1.val (selectCoordinates T (extendByZero12 y))) (extendByZero12 y)) Φ = 0 := by
  obtain ⟨k, Ψ, hΨ⟩ := exists_clear_inverse_denominator (selectedDenominatorPoly T c.1) Φ
  have hη : aeval (selectCoordinates (List.range N) η) (selectedDenominatorPoly T c.1) = c.1.val (selectCoordinates T η) := by
    rw [aeval_selected_denominator_poly, representative_or_zero_range_restrict hT]
  have h1 := hΨ ℂ (selectCoordinates (List.range N) η) (by rw [hη]; exact hWitness.1)
  rw [hη, ← one_div, h, zero_mul] at h1
  let auxMap : MvPolynomial (Fin N) ℤ := aeval (fun l => if h : l < N then X ⟨l, h⟩ else 0) Ψ
  have hTransform2 : ∀ w : ℕ → ℂ, aeval (fun j : Fin N => w j) auxMap = aeval (selectCoordinates (List.range N) w) Ψ := by
    intro w
    rw [aeval_aeval11]
    congr 2
    funext l
    rw [representativeOrZero_range]
    split_ifs <;> simp
  have h2 : aeval (selectCoordinates (List.range N) x) Ψ = 0 := by
    rw [← hTransform2]
    exact hbelow auxMap (by rw [hTransform2]; exact h1.symm)
  have hd : c.1.val (selectCoordinates T (extendByZero12 y)) ≠ 0 := by
    intro e
    apply hD
    have h5 := congrArg i e
    rw [map_zero, ringHom_map_val, comp_representative_or_zero _ (map_zero _), embedding_comp_zero_extension i hy, representative_or_zero_range_restrict hT] at h5
    exact h5
  have h3 : aeval (extendByZero12 y) Ψ = 0 := by
    apply i.injective
    rw [ringHom_map_aeval, embedding_comp_zero_extension i hy, h2, map_zero]
  have hDetNe6 : aeval (extendByZero12 y) (selectedDenominatorPoly T c.1) = c.1.val (selectCoordinates T (extendByZero12 y)) := aeval_selected_denominator_poly _ _ _
  have h4 := hΨ F (extendByZero12 y) (by rw [hDetNe6]; exact hd)
  rw [hDetNe6, h3, ← one_div] at h4
  exact (mul_eq_zero.1 h4).resolve_right (pow_ne_zero _ hd)

include hWitness hT hbelow hD hy in
theorem transfer_aeval_eq (Φ₁ Φ₂ : MvPolynomial ℕ ℤ)
    (h : aeval (prepend (1 / c.1.val (selectCoordinates T η)) (selectCoordinates (List.range N) η)) Φ₁ =
      aeval (prepend (1 / c.1.val (selectCoordinates T η)) (selectCoordinates (List.range N) η)) Φ₂) :
    aeval (prepend (1 / c.1.val (selectCoordinates T (extendByZero12 y))) (extendByZero12 y)) Φ₁ = aeval (prepend (1 / c.1.val (selectCoordinates T (extendByZero12 y))) (extendByZero12 y)) Φ₂ := by
  have := transfer hWitness hT hbelow hD i hy (Φ₁ - Φ₂) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

end ArithmeticCore.SearchHeights2.CertificateHeightBoundStep
