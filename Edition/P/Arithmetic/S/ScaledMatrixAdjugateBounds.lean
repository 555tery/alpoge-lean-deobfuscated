/- Reading edition
Combines bounds for formal triangular adjugates and scaled place matrix entries to obtain
a polynomial size bound of (g + 2)⁴.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2

private theorem bounded_mono158 (hL : PolynomialBoundProperties) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem bounded_one_of_variable (hL : PolynomialBoundProperties) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : Bounded2 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz

private theorem bounded_intCast (hL : PolynomialBoundProperties) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]

private theorem bounded_neg2 (hL : PolynomialBoundProperties) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP

private theorem bounded_add2 (hL : PolynomialBoundProperties) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem bounded_mul37 (hL : PolynomialBoundProperties) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow (hL : PolynomialBoundProperties) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem bounded_sum_and_prod (hL : PolynomialBoundProperties) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf

private theorem bounded_det (hL : PolynomialBoundProperties) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM

variable {s r : ℕ} {φ : Type}

private theorem bounded_formal_triangular_entry (hL : PolynomialBoundProperties) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : Bounded2 1 (triangular (γ := γ) j f q) := by
  apply bounded_one_of_variable hL
  unfold triangular
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)

private theorem bounded_tangent_entry (hL : PolynomialBoundProperties) (𝓛 : RationalPolynomialData (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    Bounded2 ((s + r) * (1 + (s + r))) ((triangularMatrix (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := bounded_det hL (g := 1) ((triangularMatrix (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply bounded_one_of_variable hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact bounded_formal_triangular_entry hL j f (a, b))
  simpa using h

private theorem bounded_scaled_place_matrix_entry (hL : PolynomialBoundProperties) {g : ℕ} (P : Wiring s r φ)
    (𝓛 : RationalPolynomialData (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : Bounded2 (g + 2) (scaledWiringMatrix P 𝓛 j f l k) := by
  have hu : Bounded2 1 (exists_uniform_multiplier_of_lifts (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    bounded_one_of_variable hL (Or.inl ⟨_, rfl⟩)
  have hWitness : Bounded2 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply bounded_one_of_variable hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : Bounded2 1 (P.eventual_base_mem (genericRepresentatives (γ := 𝓛.γ)) j l k) := by
    apply bounded_one_of_variable hL
    unfold Wiring.eventual_base_mem
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := bounded_mul37 hL (bounded_mul37 hL hu (bounded_pow hL hWitness (P.σ j k))) hF
  refine bounded_mono158 hL ?_ h
  have := hσ j k
  omega

theorem scaled_adjugate_product_bound : ShapeCoordinateNumeratorBound := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, hShapeDegree, hGSpec15, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (hGSpec15 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : Bounded2 (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((scaledWiringMatrix P 𝓛 j f * (triangularMatrix 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (bounded_sum_and_prod hL Finset.univ _ (fun k _ =>
      bounded_mul37 hL (bounded_scaled_place_matrix_entry hL P 𝓛 hσ j f l k) (bounded_tangent_entry hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : Bounded2 g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply bounded_intCast hL
    have h1 := (hShapeDegree f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : Bounded2 1 (kindOneTerm (γ := 𝓛.γ) P j f i) := by
    apply bounded_one_of_variable hL
    unfold kindOneTerm
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : Bounded2 ((s + r) * 1) (∏ i' : Fin (s + r), triangular (γ := 𝓛.γ) j f (i', i')) := by
    have h := (bounded_sum_and_prod hL Finset.univ _ (fun i' _ =>
      bounded_formal_triangular_entry (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := bounded_mul37 hL (bounded_mul37 hL he hy) hd
  have hB' : Bounded2 (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := bounded_mono158 hL (by omega) hB
  have hsub := bounded_add2 hL hA (bounded_neg2 hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine bounded_mono158 hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end ArithmeticCore.FixedDegree2
