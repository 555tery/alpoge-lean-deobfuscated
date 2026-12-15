/- Reading edition
Replaces zero coordinates by ones and sets corresponding polynomial variables to zero
while preserving evaluation, specialization, normalized heights and valuation comparisons.
-/

import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

noncomputable section

namespace ArithmeticCore.HeightTransfer2.ZeroCoordinateReplacement

open MvPolynomial NumberField Height StatementData V.Vojta Module Classical

variable {K : Type} [Field K] {M : ℕ} (x : Fin (M + 1) → K)

def replaceZeroCoords {R : Type} [One R] (y : Fin (M + 1) → R) (b : Fin (M + 1)) : R := if x b = 0 then 1 else y b

def zeroCoordSubstitution : MvPolynomial (Fin (M + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (M + 1)) ℤ :=
  aeval fun b => if x b = 0 then 0 else X b

variable {x}

theorem fill_eq_self_of_ne_zero {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b ≠ 0) : replaceZeroCoords x y b = y b :=
  if_neg h

theorem fill_eq_one_of_eq_zero {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b = 0) : replaceZeroCoords x y b = 1 :=
  if_pos h

theorem replace_zero_coords_self_ne_zero (b : Fin (M + 1)) : replaceZeroCoords x x b ≠ 0 := by
  unfold replaceZeroCoords
  split_ifs with h
  exacts [one_ne_zero, h]

theorem exists_nonzero_coord_eq_fill (hx : x 0 = 1) (b : Fin (M + 1)) :
    ∃ c, x c ≠ 0 ∧ ∀ (R : Type) [One R] (y : Fin (M + 1) → R), y 0 = 1 → replaceZeroCoords x y b = y c := by
  by_cases h : x b = 0
  · exact ⟨0, hx ▸ one_ne_zero, fun _ _ y hy => (fill_eq_one_of_eq_zero y h).trans hy.symm⟩
  · exact ⟨b, h, fun _ _ y _ => fill_eq_self_of_ne_zero y h⟩

theorem aeval_zeroed_of_agree {R : Type} [CommRing R] {y z : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (hz : ∀ b, x b ≠ 0 → z b = y b) (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval z (zeroCoordSubstitution x p) = aeval y p := by
  rw [zeroCoordSubstitution, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext b
  split_ifs with hb
  · rw [map_zero, h b hb]
  · rw [aeval_X, hz b hb]

theorem aeval_fill_zeroed {R : Type} [CommRing R] {y : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval (replaceZeroCoords x y) (zeroCoordSubstitution x p) = aeval y p :=
  aeval_zeroed_of_agree h (fun _ hb => fill_eq_self_of_ne_zero y hb) p

theorem zeroed_is_homogeneous {p : MvPolynomial (Fin (M + 1)) ℤ} {e : ℕ} (h : p.IsHomogeneous e) :
    (zeroCoordSubstitution x p).IsHomogeneous e := by
  have := h.aeval (n := 1) (fun b => if x b = 0 then (0 : MvPolynomial (Fin (M + 1)) ℤ) else X b) fun b => by
    split_ifs
    exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]
  rwa [one_mul] at this

theorem bounded_zero_coord_substitution {p : MvPolynomial (Fin (M + 1)) ℤ} {g : ℕ} (h : Bounded2 g p) : Bounded2 (g + g * 1) (zeroCoordSubstitution x p) :=
  (polynomial_bound_properties2 _ _ g 1 p 0).2.2.2.2.2.2.2.2.2.2.2.1 h _ fun b => by
    split_ifs
    exacts [(polynomial_bound_properties2 _ Unit 1 1 0 0).2.1, (polynomial_bound_properties2 _ Unit 1 1 0 0).2.2.1 b]

variable {F : Type} [Field F] {y : Fin (M + 1) → F}

theorem specialises_coord_eq_zero (h : Specialises2 x y) (b : Fin (M + 1)) (hb : x b = 0) : y b = 0 := by
  simpa using h (X b) (by simpa using hb)

theorem specialises_first_coord_eq_one (h : Specialises2 x y) (hx : x 0 = 1) : y 0 = 1 := by
  have := h (X 0 - 1) (by simp [hx])
  simpa [sub_eq_zero] using this

theorem chartGenerators_specialise_at_point (h : Specialises2 x y) : Specialises2 (replaceZeroCoords x x) (replaceZeroCoords x y) := fun f hf => by
  have key : ∀ (R : Type) [CommRing R] (z : Fin (M + 1) → R),
      aeval z (aeval (replaceZeroCoords x (X : _ → MvPolynomial (Fin (M + 1)) ℤ)) f) = aeval (replaceZeroCoords x z) f := fun R _ z => by
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext b
    unfold replaceZeroCoords
    split_ifs <;> simp
  rw [← key] at hf ⊢
  exact h _ hf

theorem log_height_fill_eq [NumberField F] (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) :
    logHeight (replaceZeroCoords x y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : replaceZeroCoords x y = y ∘ fun b => if x b = 0 then 0 else b := funext fun b => by
      simp only [replaceZeroCoords, Function.comp]
      split_ifs <;> simp [hy]
    rw [this]
    exact logHeight_comp_le _ _
  · have : y = Matrix.vecCons 0 (replaceZeroCoords x y) ∘ fun b => if x b = 0 then 0 else b.succ := funext fun b => by
      simp only [Function.comp]
      split_ifs with hb
      · simp [h₀ b hb]
      · simp [fill_eq_self_of_ne_zero y hb]
    calc logHeight y = _ := congrArg logHeight this
      _ ≤ _ := logHeight_comp_le _ _
      _ = _ := logHeight_cons_zero _

theorem exists_lt_valuation_fill_pow_iff {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (hx : x 0 = 1)
    (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) (a : Γ) (e : ℕ) :
    (∃ b, a < v (replaceZeroCoords x y b) ^ e) ↔ ∃ b, a < v (y b) ^ e := by
  refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨b, hb.trans_le (pow_le_pow_left' ?_ e)⟩⟩
  · obtain ⟨c, -, hc⟩ := exists_nonzero_coord_eq_fill hx b
    exact ⟨c, by rwa [hc F y hy] at hb⟩
  · by_cases h : x b = 0
    · simp [h₀ b h]
    · rw [fill_eq_self_of_ne_zero y h]

abbrev pair2 [CharZero K] (hx : x 0 = 1) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) {n r : ℕ}
    (D : Basis (Fin n) K (Derivation ℚ K K)) {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
    (hB : ∀ j, (B j).IsHomogeneous (e j)) (ne : ∃ j, aeval x (B j) ≠ 0) : Pair where
  K := K
  M := M
  x := replaceZeroCoords x x
  x_zero := (fill_eq_self_of_ne_zero x (hx ▸ one_ne_zero)).trans hx
  x_ne := replace_zero_coords_self_ne_zero
  auxProof := by
    refine top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨b, rfl⟩
    by_cases h : x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, fill_eq_self_of_ne_zero x h⟩
  n := n
  shiftDerivation := D
  r := r
  g j := zeroCoordSubstitution x (B j)
  deg := e
  homogeneous j := zeroed_is_homogeneous (hB j)
  proper := ne.imp fun j hj => by rwa [aeval_fill_zeroed fun _ h => h]

theorem chart2 (hx : x 0 = 1) (O : ValuationSubring K) (b : Fin (M + 1)) (h : ∀ i, replaceZeroCoords x x i / replaceZeroCoords x x b ∈ O) :
    ∃ c, x c ≠ 0 ∧ replaceZeroCoords x x b = x c ∧ (∀ i, x i / x c ∈ O) ∧
      ∀ p, aeval (fun i => replaceZeroCoords x x i / replaceZeroCoords x x b) (zeroCoordSubstitution x p) = aeval (fun i => x i / x c) p := by
  obtain ⟨c, hc, e⟩ := exists_nonzero_coord_eq_fill hx b
  replace e := e K x hx
  refine ⟨c, hc, e, fun i => ?_, aeval_zeroed_of_agree (fun i hi => by rw [hi, zero_div]) fun i hi => by rw [fill_eq_self_of_ne_zero x hi, e]⟩
  by_cases hi : x i = 0
  · rw [hi, zero_div]
    exact zero_mem _
  · simpa only [fill_eq_self_of_ne_zero x hi, e] using h i

end ArithmeticCore.HeightTransfer2.ZeroCoordinateReplacement
