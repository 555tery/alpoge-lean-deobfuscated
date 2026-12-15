/- Reading edition
Counts section inputs and stage factors, then combines polynomial product and determinant
estimates to bound cleared numerators and scaled matrix expressions.
-/

import P.Arithmetic.C.ClearedStageSectionPolynomials

namespace ArithmeticCore.FixedDegree2
open Fintype (card)
open ClearedStageSections (SectionInputIndex)

namespace SectionInputCardBound

theorem card_section_input_index (s r : ℕ) (φ : Type) [Fintype φ] :
    card (SectionInputIndex s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [SectionInputIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem succ_mul_sq_add_self_le_cube {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem add_mul_add_three_le_cube {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end SectionInputCardBound

theorem section_input_card_bound : SectionInputCardBound := by
  intro s r φ _
  rw [SectionInputCardBound.card_section_input_index]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := SectionInputCardBound.succ_mul_sq_add_self_le_cube (n := s + r) hs
  have h2 := SectionInputCardBound.add_mul_add_three_le_cube (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

theorem bounded_mul_prod_sub_powers : ComplementaryPowerProductBound := by
  intro hL σ ι _ F a N B b k ha hF
  have hPowBound8 : ∀ i, Bounded2 (N * B) (F i ^ (N - k i)) := fun i =>
    (hL σ σ ((N - k i) * B) (N * B) (F i ^ (N - k i)) 0).1
      (Nat.mul_le_mul_right B (Nat.sub_le N (k i)))
      ((hL σ σ B 0 (F i) 0).2.2.2.2.2.2.2.1 (hF i) (N - k i))
  have hProdBound : Bounded2 (card ι * (N * B)) (∏ i, F i ^ (N - k i)) := by
    have h := ((hL σ ι (N * B) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun i => F i ^ (N - k i)) fun i _ => hPowBound8 i).2
    simpa [Finset.card_univ] using h
  exact (hL σ σ b (card ι * (N * B)) a (∏ i, F i ^ (N - k i))).2.2.2.2.2.2.1 ha hProdBound

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections
open Fintype (card)

namespace StageFactorPolynomialBound

variable {σ : Type}

theorem bounded_mono161 (hL : PolynomialBoundProperties) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

theorem bounded_zero (hL : PolynomialBoundProperties) (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem bounded_X (hL : PolynomialBoundProperties) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem bounded_by_one (hL : PolynomialBoundProperties) : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem bounded_pderiv (hL : PolynomialBoundProperties) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename37 {τ : Type} (hL : PolynomialBoundProperties) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P)
    (f : σ → τ) : Bounded2 g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded_det (hL : PolynomialBoundProperties) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem bounded_wiring_matrix_entry2 (hL : PolynomialBoundProperties) {s r : ℕ} {φ γ : Type} (P : Wiring s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded2 1 (P.eventual_base_mem (genericRepresentatives (γ := γ) (φ := φ)) j l k) := by
  unfold Wiring.eventual_base_mem
  split_ifs
  · exact bounded_X hL _
  · exact bounded_by_one hL
  · exact bounded_zero hL 1

theorem bounded_stage_matrix_det2 (hL : PolynomialBoundProperties) {s r : ℕ} {φ γ : Type} (P : Wiring s r φ) (j : ℕ) :
    Bounded2 ((s + r) * (1 + (s + r))) (stageMinorDet (γ := γ) (φ := φ) P j) :=
  bounded_det hL _ fun _ _ => bounded_wiring_matrix_entry2 hL P j _ _

theorem bounded_renamed_jacobian_det2 (hL : PolynomialBoundProperties) {s r g : ℕ} {φ : Type} (𝓛 : RationalPolynomialData (Fin s) r)
    (h : 𝓛.Size2 g) : Bounded2 (r * (2 * g + r)) (jacobianDetPoly (φ := φ) 𝓛) := by
  unfold jacobianDetPoly jacobianDet9
  refine bounded_rename37 hL (bounded_det hL _ fun i j => ?_) _
  exact bounded_pderiv hL (bounded_rename37 hL (h.2.2 i) _) _

end StageFactorPolynomialBound

open StageFactorPolynomialBound in
theorem stage_factor_polynomial_bound : StageFactorPolynomialBound := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact bounded_mono161 hL h1 (bounded_X hL _)
  · exact bounded_mono161 hL h1 (bounded_X hL _)
  · exact bounded_mono161 hL h1 (by simpa [stageFactorPoly, size] using bounded_X hL _)
  · refine bounded_mono161 hL ?_ (bounded_stage_matrix_det2 hL P j)
    nlinarith
  · refine bounded_mono161 hL h1 ?_
    show Bounded2 1 (triangular _ _ _)
    simpa [triangular] using bounded_X hL _
  · refine bounded_mono161 hL ?_ (bounded_renamed_jacobian_det2 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections
open Fintype (card)

namespace ClearedNumeratorBound

theorem stage_factor_card_le_cube {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (FactorIndex s r φ) ≤ (g + 2) ^ 3 := by
  simp only [FactorIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem bounded_cleared_numerator_add (hL : PolynomialBoundProperties) (hF : ComplementaryPowerProductBound) (hU : StageFactorPolynomialBound)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : Wiring s r φ} {𝓛 : RationalPolynomialData (Fin s) r}
    (hP : StageParameterHypotheses D W T θ e t g P 𝓛) (k : FactorIndex s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : Bounded2 b a) : Bounded2 (b + 9 * (g + 2) ^ 7) (scaledPoly P 𝓛 g k a) := by
  have hc : card (FactorIndex s r φ) ≤ (g + 2) ^ 3 :=
    stage_factor_card_le_cube (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (stageFactorPoly P 𝓛) a (denominatorExponent4 g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (FactorIndex s r φ) * (denominatorExponent4 g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (denominatorExponent4 g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have hArith : (g + 2) ^ 3 * (denominatorExponent4 g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [denominatorExponent4]; ring
  omega

theorem ten_mul_pow_seven_le_pow_twenty (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end ClearedNumeratorBound

open ClearedNumeratorBound in
theorem cleared_numerator_bound : ClearedNumeratorBound := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have hAux := ten_mul_pow_seven_le_pow_twenty g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : Bounded2 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ SectionInputIndex s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := bounded_cleared_numerator_add hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : scaledPoly P 𝓛 g (fun _ => 0) 1 = boundaryFactor P 𝓛 g := by
      simp [scaledPoly, boundaryFactor]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := bounded_cleared_numerator_add hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections

namespace ShapeMonomialBound

variable {σ : Type}

private lemma mono (hL : PolynomialBoundProperties) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma bounded_X9 (hL : PolynomialBoundProperties) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma bounded_zero9 (hL : PolynomialBoundProperties) (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma bounded_one10 (hL : PolynomialBoundProperties) (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma bounded_X_pow3 (hL : PolynomialBoundProperties) (i : σ) (k : ℕ) :
    Bounded2 k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (bounded_X9 hL i) k

private lemma bounded_X_mul_X_pow (hL : PolynomialBoundProperties) (i i' : σ) (k : ℕ) :
    Bounded2 (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (bounded_X9 hL i) (bounded_X_pow3 hL i' k)

end ShapeMonomialBound

open ShapeMonomialBound in
theorem shape_monomial_bound : ShapeMonomialBound := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, Bounded2 ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (bounded_X9 hL i)
  have h0 : Bounded2 ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := bounded_zero9 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact bounded_one10 hL _
  · unfold triangular
    split_ifs
    · exact hX _
    · exact h0
  · unfold kindOneTerm
    split_ifs
    · exact hX _
    · exact h0
  · unfold shiftedCoordPoly coord2 exists_uniform_multiplier_of_lifts
    have := hW f l
    exact mono hL (by omega) (bounded_X_mul_X_pow hL _ _ _)
  · unfold inverseUnitPoly exists_uniform_multiplier_of_lifts
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (bounded_X_pow3 hL _ _)
  · unfold leadingCoordPowerPoly coord2
    exact mono hL (by split_ifs <;> omega) (bounded_X_pow3 hL _ _)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections

private theorem bounded_mono161 (hL : PolynomialBoundProperties) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem bounded_by_one (hL : PolynomialBoundProperties) {σ : Type} {P : MvPolynomial σ ℤ}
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
  apply bounded_by_one hL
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
      · apply bounded_by_one hL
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
    bounded_by_one hL (Or.inl ⟨_, rfl⟩)
  have hWitness : Bounded2 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply bounded_by_one hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : Bounded2 1 (P.eventual_base_mem (genericRepresentatives (γ := 𝓛.γ)) j l k) := by
    apply bounded_by_one hL
    unfold Wiring.eventual_base_mem
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := bounded_mul37 hL (bounded_mul37 hL hu (bounded_pow hL hWitness (P.σ j k))) hF
  refine bounded_mono161 hL ?_ h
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
    apply bounded_by_one hL
    unfold kindOneTerm
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : Bounded2 ((s + r) * 1) (∏ i' : Fin (s + r), triangular (γ := 𝓛.γ) j f (i', i')) := by
    have h := (bounded_sum_and_prod hL Finset.univ _ (fun i' _ =>
      bounded_formal_triangular_entry (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := bounded_mul37 hL (bounded_mul37 hL he hy) hd
  have hB' : Bounded2 (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := bounded_mono161 hL (by omega) hB
  have hsub := bounded_add2 hL hA (bounded_neg2 hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine bounded_mono161 hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end ArithmeticCore.FixedDegree2

end
