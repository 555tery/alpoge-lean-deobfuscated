/- Reading edition
Shows that strict pairing gaps and related valuation comparisons transfer between
valuations that agree on a finite set of test elements, and records smallness of two in
every direction.
-/

import P.Arithmetic.B.BoundedProductsAndPairMaximumWitnesses
import P.Arithmetic.S.SeventhPowerOrderAndBlockReduction

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_order_div3 {w : Valuation F Γ} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (w (a / b)) =
    secondaryOrder (w a) - secondaryOrder (w b) := by
  have := valuation_order_mul29 (a := w (a / b)) (b := w b) (by simp [ha, hb]) (by simpa)
  rw [← map_mul, div_mul_cancel₀ _ hb] at this; omega

theorem max_valuation_comp_perm (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  obtain ⟨n, hn⟩ := exists_coordinate_eq_sup2 w u
  rw [← hn, ← (valuation_eq_max_iff (u := u ∘ σ) (i := σ.symm n)).2 fun j => by simpa using valuation_eq_max_iff.1 hn (σ j)]; simp

theorem complementPairing_lt_iff_coords {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) :
    o153732 D w (u ∘ σ) < f670928 D w u ↔ ∃ k l, w (weightedLogDerivSeventhPower D u (σ 0) (σ 1) 0) <
        w (weightedLogDerivSeventhPower D u k l 0) ∧
      w (weightedLogDerivSeventhPower D u (σ 2) (σ 3) 0) < w (weightedLogDerivSeventhPower D u k l 0) := by
  obtain ⟨n, hn⟩ := exists_coordinate_eq_sup2 w u
  have c0 : 0 < w ((u 0 / u n) ^ 2) := zero_lt_iff.2 (by simp [hu])
  have e : ∀ i j, pp D w u i j = w (weightedLogDerivSeventhPower D u i j 0) * w ((u 0 / u n) ^ 2) := fun i j => by
    rw [pp_eq_valuation_of_maximal_coord hn, ← map_mul]; congr 1; unfold weightedLogDerivSeventhPower; field_simp [hu 0, hu n]
  have p : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := fun i j => by unfold pp; rw [max_valuation_comp_perm]; rfl
  unfold o153732 f670928
  rw [Finset.lt_sup_iff, p, p]
  simp only [max_lt_iff, e, mul_lt_mul_iff_left₀ c0, Finset.mem_univ, true_and, Prod.exists]

theorem pairing_gap_transfer_dir {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DirectionalValuationSystem 2 K F D)
    (d : S.Dir) (σ : Equiv.Perm (Fin 4))
    (h : o153732 D S.projectedUnitValuation (u ∘ σ) < f670928 D S.projectedUnitValuation u) : o153732 D (S.w d)
        (u ∘ σ) < f670928 D (S.w d) u :=
  have ⟨k, l, a, b⟩ := (complementPairing_lt_iff_coords hu _ σ).1 h
  (complementPairing_lt_iff_coords hu _ σ).2 ⟨k, l, DirectionalValuationSystem.direction_lt_of_base_lt9 S d a,
      DirectionalValuationSystem.direction_lt_of_base_lt9 S d b⟩

theorem valuation_le_iff_of_agree {L : List F} {w w' : Valuation F Γ} (t : ∀ g ∈ boundedLaurentProducts 400 L,
    (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F}
    (ha : a ∈ boundedLaurentProducts 200 L) (hb : b ∈ boundedLaurentProducts 200 L) : w a ≤ w b ↔ w' a ≤ w' b := by
  rcases eq_or_ne b 0 with rfl | prodB
  · simp
  have := t _ (bounded_products_mul (inv_ne_zero prodB) (bounded_products_inv hb) ha)
  rwa [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
    div_le_one₀ (zero_lt_iff.2 (by simpa))] at this

theorem pairing_gap_iff_of_agree {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w w' : Valuation F Γ} {δ : F → F}
    (t : ∀ g ∈ pairing_radical_bound D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) (σ : Equiv.Perm (Fin 4)) :
    o153732 D w (u ∘ σ) < f670928 D w u ↔ o153732 D w' (u ∘ σ) < f670928 D w' u := by
  have m := fun i j => mem_bounded_products_mono (M := 200) (by norm_num) (weighted_log_deriv_mem_bounded_products (D := D) δ hu i j 0)
  simp only [complementPairing_lt_iff_coords hu, ← not_le, valuation_le_iff_of_agree t (m _ _) (m _ _)]

theorem nu_le_max_sub (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E E' : F) :
    nu2 w (u ∘ σ) E ≤ max (nu2 w (u ∘ σ) (E - E')) (nu2 w (u ∘ σ) E') := by
  have := w.map_add (E - E') E'
  rw [sub_add_cancel] at this
  simp only [nu_comp_perm_eq]
  rcases le_max_iff.1 this with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem two_small_all_dirs [CharZero K] (S : DirectionalValuationSystem 2 K F D) : S.projectedUnitValuation 2 < 1 ∧ ∀ d, S.w d 2 < 1 :=
  have s0 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  ⟨s0, fun d => by simpa using DirectionalValuationSystem.direction_lt_of_base_lt9 S d (g := 2) (h := 1) (by simpa using s0)⟩

theorem active_keys_bounded_base_and_direction [IsAlgClosed K] [CharZero K] (hL : Loc) (hE :
    ComparisonSetRepresentations) {u : Fin 4 → F} (s : NondegenerateSolution D u) (S :
    DirectionalValuationSystem 2 K F D) {q0 q}
    (b : ∃ t, IsDerivativeControlParameter2 S t) (h0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
        (h : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (ty : FlatWithActiveSet u S q ∅)
    (d : S.Dir) : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u ∧ ActiveKeysBounded D (S.w d) (S.δ d) (q d) u := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := two_small_all_dirs S
  have hyPolar := hS K F D u s _ _ _ s0 S.alpha_grade_zero_projection h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have scaleChain : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have form : ∀ σ : Equiv.Perm (Fin 4), ∃ (τ : Equiv.Perm (Fin 4)) (E : F), τ 0 = 0 ∧
      IsAdmissibleAuxiliaryValue D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ τ) E ∧ ∃ Y, secondaryOrder Y = 0 ∧ nu2 (S.w d) (u ∘ σ) E ≤ Y ∧
        Y < pairingGrowth D S.projectedUnitValuation S.δ0 u := fun σ => by
    obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧ IsAdmissibleAuxiliaryValue D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
    obtain ⟨Y, y⟩ := (ty.2 (σ 0) d).2 (Set.notMem_empty _)
    rw [to_absolute_value_apply, dif_pos h', nu_comp_perm_eq, h'.choose_spec.1, ← nu_comp_perm_eq] at y
    exact ⟨σ⁻¹ * h'.choose.1, _, by simp [h'.choose_spec.1], by convert h'.choose_spec.2 using 1; ext; simp, Y, y⟩
  have firstStandardForm : pairingGrowth D (S.w d) (S.δ d) u = pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.projectedUnitValuation _ S.δ0 q0).1 fun _ _ => Iff.rfl
    exact eq_of_dim_eq_of_valuation_order_eq4 sd.1 hyPolar.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans (by rw [g1, S.real2]))
  constructor <;> intro σ E hEPrime <;> obtain ⟨τ, E', t0, i', Y, hYOrder, one_le_y, y2⟩ := form σ <;>
    refine (nu_le_max_sub _ u σ E E').trans_lt (max_lt ?_ ?_)
  · exact (hA K F D _ (s.comp_perm σ) S _ _ b h0 h d τ E E' t0 hEPrime i').trans_lt (by rw [hyPolar.2.1]; exact scaleChain s0 hyPolar.1)
  · refine lt_of_le_of_lt ?_ y2
    unfold nu2 at one_le_y ⊢
    rw [← map_pow] at one_le_y ⊢
    generalize (_ : F) ^ 7 = G at one_le_y ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have approxPoint : Y ≠ 0 := fun z => n (by simpa [z] using one_le_y)
    rw [le_iff_dim_lt_or_eq_and_order_ge2 (by simpa) approxPoint] at one_le_y ⊢
    rw [S.size] at one_le_y
    exact one_le_y.imp_right fun c => ⟨c.1, by rw [hYOrder, S.real2]⟩
  · exact (((hN K F D _ (s.comp_perm σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E hEPrime).2 τ E' t0 i').trans_lt
      (by rw [sd.2.1]; exact scaleChain (s2 d) sd.1)
  · exact one_le_y.trans_lt (firstStandardForm ▸ y2)

theorem boundary_order_zero {S : DirectionalValuationSystem 2 K F D} {q : F → F} {B : Set F} {d : S.Dir} (h :
    HasStableBoundarySubalgebra S q B d) {a : F} (ha : a ∈ B) :
    secondaryOrder (S.w d a) = 0 := by
  obtain ⟨R, h1, h2⟩ := h
  rcases eq_or_ne a 0 with rfl | n
  · simp [secondaryOrder]
  have := valuation_order_div3 (w := S.w d) one_ne_zero n
  rw [map_one, valuation_order_one5, one_div] at this
  have := (h2 _ (h1 a ha).1).2.2.2; have := (h2 _ (h1 a ha).2).2.2.2
  omega

end ArithmeticCore.DiophantineExamples
