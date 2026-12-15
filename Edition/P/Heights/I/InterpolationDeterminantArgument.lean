/- Reading edition
Develops spans of degree e monomials in point coordinates, closure under products, and a
nonzero-product property derived from primality of vanishing. Also proves numerical
inequalities and a matrix factorization used for interpolation.
-/

import Mathlib
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights2.P.InterpolationDeterminantArgument
open Set Module Matrix

theorem exists_radius_separating_two_large_sets {T : Type} (W : Set T) (hW : W.Finite) (φ : T → ℂ) (N : Set T → Prop) (mono : ∀ A B, A ⊆ B → N B → N A) (emp : N ∅)
    (pt : ∀ c ∈ W, N {w ∈ W | φ w = φ c}) (cast_val_of_dvd : ∀ s : Option (Fin 8 × Fin 8) → Set T, (∀ i, N (s i)) → ¬ W ⊆ ⋃ i, s i) :
    ∃ c ∈ W, ∃ ρ > (0 : ℝ), ¬ N {w ∈ W | 2 * ρ ≤ ‖φ w - φ c‖} ∧ ¬ N {w ∈ W | ‖φ w - φ c‖ ≤ ρ} := by
  let P : Set (T × T) := {p ∈ W ×ˢ W | ¬ N {w ∈ W | ‖φ w - φ p.1‖ ≤ ‖φ p.2 - φ p.1‖}}
  have hPairExists : ∀ Y ⊆ W, ¬ N Y → ∃ c ∈ Y, ∃ w ∈ Y, (c, w) ∈ P := fun Y hY h => by
    obtain ⟨c, hc⟩ : Y.Nonempty := nonempty_iff_ne_empty.2 fun e => h (e ▸ emp)
    obtain ⟨w, hw, hwMax⟩ := exists_max_image Y (fun w => ‖φ w - φ c‖) (hW.subset hY) ⟨c, hc⟩
    exact ⟨c, hc, w, hw, ⟨hY hc, hY hw⟩, fun h' => h (mono _ _ (fun y hy => by exact ⟨hY hy, hwMax y hy⟩) h')⟩
  obtain ⟨c0, -, hwCases, -, h0⟩ := hPairExists W subset_rfl fun h => cast_val_of_dvd (fun _ => W) (fun _ => h) (subset_iUnion (fun _ => W) none)
  obtain ⟨⟨c, w⟩, ⟨⟨hc, -⟩, hp⟩, hMinPair⟩ := exists_min_image P (fun p => ‖φ p.2 - φ p.1‖) ((hW.prod hW).subset fun p hp => hp.1) ⟨_, h0⟩
  dsimp only at hc hp hMinPair
  generalize ‖φ w - φ c‖ = ρ at hp hMinPair
  have hRhoPos16 : 0 < ρ := by
    by_contra h
    exact hp (mono _ _ (fun y hy => by exact ⟨hy.1, sub_eq_zero.1 (norm_le_zero_iff.1 (hy.2.trans (not_lt.1 h)))⟩) (pt c hc))
  refine ⟨c, hc, ρ, hRhoPos16, fun h => cast_val_of_dvd (fun o => o.elim {w ∈ W | 2 * ρ ≤ ‖φ w - φ c‖} fun i =>
    {w ∈ W | ⌊2 * (φ w - φ c).re / ρ⌋ + 4 = (i.1 : ℕ) ∧ ⌊2 * (φ w - φ c).im / ρ⌋ + 4 = (i.2 : ℕ)}) ?_ fun y hy => ?_, hp⟩
  · rintro (_ | i)
    · exact h
    by_contra h'
    obtain ⟨c', a, w', b, m⟩ := hPairExists _ (fun y hy => hy.1) h'
    have key : ∀ u v : ℝ, ⌊2 * u / ρ⌋ + 4 = ⌊2 * v / ρ⌋ + 4 → |u - v| < ρ / 2 := fun u v e => by
      have := Int.abs_sub_lt_one_of_floor_eq_floor (add_right_cancel e)
      rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_two, abs_of_pos hRhoPos16, div_lt_one hRhoPos16] at this
      linarith
    have hFirstLe6 := key _ _ (b.2.1.trans a.2.1.symm)
    have hSecondLe5 := key _ _ (b.2.2.trans a.2.2.symm)
    rw [← Complex.sub_re, sub_sub_sub_cancel_right] at hFirstLe6
    rw [← Complex.sub_im, sub_sub_sub_cancel_right] at hSecondLe5
    linarith [hMinPair _ m, Complex.norm_le_abs_re_add_abs_im (φ w' - φ c')]
  · by_cases h2 : 2 * ρ ≤ ‖φ y - φ c‖
    · exact mem_iUnion.2 ⟨none, hy, h2⟩
    have key : ∀ u : ℝ, |u| < 2 * ρ → ∃ i : Fin 8, ⌊2 * u / ρ⌋ + 4 = (i : ℕ) := fun u hu => by
      rw [abs_lt] at hu
      have a : -4 ≤ ⌊2 * u / ρ⌋ := Int.le_floor.2 (by rw [le_div_iff₀ hRhoPos16]; push_cast; linarith)
      have b : ⌊2 * u / ρ⌋ < 4 := Int.floor_lt.2 (by rw [div_lt_iff₀ hRhoPos16]; push_cast; linarith)
      exact ⟨⟨(⌊2 * u / ρ⌋ + 4).toNat, by omega⟩, by simp only; omega⟩
    obtain ⟨i, hi⟩ := key _ ((Complex.abs_re_le_norm _).trans_lt (not_le.1 h2))
    obtain ⟨j, hj⟩ := key _ ((Complex.abs_im_le_norm _).trans_lt (not_le.1 h2))
    exact mem_iUnion.2 ⟨some (i, j), hy, hi, hj⟩

theorem exists_interpolation_parameters (R C Z : ℕ) (hR : 1 ≤ R) (hC : R + 65536 ≤ C) (hDataZ : 2 ≤ Z) : ∃ ν J A : ℕ, 48 * Z ^ 2 * (C + 2) < A ∧ J * A ≤ 4 ^ ν ∧
    (C * 4 ^ ν + J * 1 * (A * 4 ^ ν) + 1) ^ R < 2 ^ J ∧ ∀ K ≤ C * 4 ^ ν + J * 1 * (A * 4 ^ ν), (2 ^ ν * (2 * (1 + 65 * K) + 1) ^ R) ^ 2 ≤ Z ^ C ^ 4 := by
  obtain ⟨A, hA⟩ : ∃ A, A = 48 * Z ^ 2 * (C + 2) + 1 := ⟨_, rfl⟩
  have hOneLeZSq : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ (by omega)
  have a1 : C ≤ A := by nlinarith
  have a2 : A ≤ Z ^ 2 * (49 * C) := by nlinarith
  have x0 : A ≤ 7 * R * A := Nat.le_mul_of_pos_left _ (by omega)
  have n1 := Nat.lt_pow_succ_log_self (show 1 < 2 by omega) (7 * R * A)
  have hPowLogLe : 2 ^ (Nat.log 2 (7 * R * A)).succ ≤ 7 * R * A * 2 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
  generalize (Nat.log 2 (7 * R * A)).succ = ν at n1 hPowLogLe
  have hLtTwoPow : ν < 2 ^ ν := Nat.lt_two_pow_self
  have hFourPow : 4 ^ ν = 2 ^ ν * 2 ^ ν := mul_pow 2 2 ν
  have hPowLt : ((2 ^ ν) ^ 6) ^ R < 2 ^ (6 * ν * R + 1) := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by nlinarith)
  refine ⟨ν, 6 * ν * R + 1, A, by omega, ?_⟩
  rw [hFourPow]
  generalize 2 ^ ν = n at n1 hPowLogLe hLtTwoPow hPowLt
  have hExpLe : 6 * ν * R + 1 ≤ n * (7 * R) := by nlinarith
  generalize 6 * ν * R + 1 = J at hExpLe hPowLt
  have hJALe : J * A ≤ n * n := (Nat.mul_le_mul_right A hExpLe).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left n n1.le)
  have c1 : C ≤ n := by omega
  have c2 : n ≤ n * n := Nat.le_mul_self n
  have hFirstLe6 : C * (n * n) + J * 1 * (A * (n * n)) + 1 ≤ n ^ 6 := by
    rw [show n ^ 6 = n * n * (n * n * (n * n)) by ring, mul_one, ← mul_assoc J]
    have hCLe : C ≤ n * n := by omega
    have hThreeLe : 3 ≤ n * n := by omega
    generalize n * n = s at *
    have := Nat.mul_le_mul_right s hJALe
    have := Nat.mul_le_mul_right s hCLe
    have := Nat.mul_le_mul_right (s * s) hThreeLe
    nlinarith
  refine ⟨hJALe, (Nat.pow_le_pow_left hFirstLe6 R).trans_lt hPowLt, fun K hK => ?_⟩
  have hSecondLe5 : 2 * (1 + 65 * K) + 1 ≤ n ^ 7 := by
    have := Nat.mul_le_mul_right (n ^ 6) (show 130 ≤ n by omega)
    rw [pow_succ']
    omega
  have hnLe : n ≤ Z ^ (2 + 686 * C ^ 2) := by
    have hProdLe : 7 * R * A ≤ 7 * C * (Z ^ 2 * (49 * C)) := Nat.mul_le_mul (by omega) a2
    have hExpLePow : 686 * C ^ 2 ≤ Z ^ (686 * C ^ 2) := (Nat.lt_pow_self (by omega)).le
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left _ hExpLePow)
    nlinarith
  calc _ ≤ (n * (n ^ 7) ^ R) ^ 2 := by gcongr
    _ = n ^ (14 * R + 2) := by ring
    _ ≤ (Z ^ (2 + 686 * C ^ 2)) ^ (14 * R + 2) := Nat.pow_le_pow_left hnLe _
    _ ≤ _ := by
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by omega) ((Nat.mul_le_mul (show 2 + 686 * C ^ 2 ≤ 700 * C ^ 2 by nlinarith) (show 14 * R + 2 ≤ 14 * C by omega)).trans ?_)
      have := Nat.mul_le_mul_right (C ^ 3) (show 9800 ≤ C by omega)
      nlinarith

theorem fin {r r' A s C Z J : ℕ} {ρ D D' H w : ℝ} (hRhoPos16 : 0 < ρ) (hrPos9 : 0 < r') (r1 : r ≤ 2 * r') (r2 : r < 2 ^ J) (hIndexJ : J * A ≤ s) (s0 : 0 < s) (hDataZ : 2 ≤ Z)
    (hA : 48 * Z ^ 2 * (C + 2) < A) (hH : H ≤ (s + C * s) * (2 * Z)) (hD : D ≤ Z * (r * H + r * Real.log r)) (hD' : D' ≤ Z * (r * H + r * Real.log r))
    (hwCases : w = 1 ∨ w = (r ^ (2 * r) : ℕ)) (h : Real.log (((2 * ρ) ^ (A * s)) ^ r') - Real.log ((ρ ^ (A * s)) ^ r') ≤ D + D' + 2 * Real.log w) : False := by
  have hLogTwoGt := Real.log_two_gt_d9
  have hLogTwoLt := Real.log_two_lt_d9
  have hLogRNonneg := Real.log_natCast_nonneg r
  have j : (J : ℝ) ≤ s := by exact_mod_cast (Nat.le_mul_of_pos_right J (by omega)).trans hIndexJ
  have l1 : Real.log r ≤ s := by
    rcases r.eq_zero_or_pos with h0 | h0
    · simp [h0]
    have : Real.log r ≤ Real.log (2 ^ J) := Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast r2.le)
    rw [Real.log_pow] at this
    nlinarith [Nat.cast_nonneg (α := ℝ) J]
  have lw : Real.log w ≤ 2 * r * Real.log r := by
    rcases hwCases with rfl | rfl
    · rw [Real.log_one]
      positivity
    · rw [Nat.cast_pow, Real.log_pow]
      push_cast
      rfl
  simp only [Real.log_pow, Real.log_mul two_ne_zero hRhoPos16.ne', Nat.cast_mul] at h
  have z : (2 : ℝ) ≤ Z := by exact_mod_cast hDataZ
  have a : (48 * Z ^ 2 * (C + 2) : ℝ) < A := by exact_mod_cast hA
  have b : (r : ℝ) ≤ 2 * r' := by exact_mod_cast r1
  have p : (0 : ℝ) < r' * s := by positivity
  have t1 : r * Real.log r ≤ 2 * r' * s := mul_le_mul b l1 hLogRNonneg (by positivity)
  have t2 : r * H ≤ 2 * r' * ((s + C * s) * (2 * Z)) := (mul_le_mul_of_nonneg_left hH (by positivity)).trans (mul_le_mul_of_nonneg_right b (by positivity))
  have hScaledSumLe := mul_le_mul_of_nonneg_left (add_le_add t2 t1) (show (0 : ℝ) ≤ Z by positivity)
  have hMulLt := mul_lt_mul_of_pos_right a p
  have hLogTermNonneg : (0 : ℝ) ≤ A * (r' * s) * (Real.log 2 - 1 / 2) := mul_nonneg (by positivity) (by linarith)
  have hZSqTermNonneg : (0 : ℝ) ≤ Z ^ 2 * C * (r' * s) := by positivity
  have hZProdNonneg : (0 : ℝ) ≤ (Z - 1) * Z * (r' * s) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) p.le
  have t8 : (0 : ℝ) ≤ (Z - 1) * (r' * s) := mul_nonneg (by linarith) p.le
  nlinarith

theorem pow_four_le_tower_factorial {C : ℕ} (h : 4 ≤ C) : C ^ 4 ≤ (C ^ C ^ C ^ C ^ C).factorial :=
  (Nat.pow_le_pow_right (show 0 < C by omega) (h.trans (Nat.le_self_pow (pow_ne_zero _ (show C ≠ 0 by omega)) C))).trans (Nat.self_le_factorial _)

theorem pairing5 {J : Type} (I : Finset J) (f g : J → ℝ) {a b : ℝ} (ha : 0 ≤ a) (h : ∀ i, a ≤ f i) (h0 : ∀ i, 0 ≤ g i) (h' : ∀ i, g i ≤ b) :
    a ^ I.card ≤ ∏ i ∈ I, f i ∧ ∏ i ∈ I, g i ≤ b ^ I.card := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, pow_succ', pow_succ']
    exact ⟨mul_le_mul (h i) ih.1 (by positivity) (ha.trans (h i)), mul_le_mul (h' i) ih.2 (Finset.prod_nonneg fun j _ => h0 j) ((h0 i).trans (h' i))⟩

theorem exists_embedding_absval_algClosure : ∃ (φ : AlgebraicClosure ℚ →+* ℂ) (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ), ∀ z, v z = ‖φ z‖ := by
  have := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom, NumberField.place _, NumberField.place_apply _⟩

variable {K ι Z : Type} [Field K]
theorem hGramZero2 (y : Z → ι → K) (h : ∀ P : MvPolynomial ι K, (∀ a (c : K), P.eval (c • y a) = 0) → P.IsHomogeneous 1 → P = 0) {i j : ι} (n : i ≠ j) (c : K) :
    (fun z => y z j - c * y z i) ≠ 0 := fun e => by
  classical
  have h1 : (MvPolynomial.X j : MvPolynomial ι K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K j
  have h2 : (MvPolynomial.X i : MvPolynomial ι K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K i
  have h3 := h1.add (h2.C_mul (-c))
  have ev : ∀ p : ι → K, MvPolynomial.eval p (MvPolynomial.X j + MvPolynomial.C (-c) * MvPolynomial.X i) = p j + -c * p i := fun p => by
    rw [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_C]
  generalize MvPolynomial.X j + MvPolynomial.C (-c) * MvPolynomial.X i = P at h3 ev
  have h4 : P = 0 := h P (fun a d => by
    have : y a j - c * y a i = 0 := congrFun e a
    rw [ev, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linear_combination d * this) h3
  have h5 := ev (Pi.single j 1)
  rw [h4, map_zero, Pi.single_eq_same, Pi.single_eq_of_ne n, mul_zero, add_zero] at h5
  exact zero_ne_one h5
theorem finrank_span_comp_le {J Z' : Type} [Finite J] (f : J → Z → K) (σ : Z' → Z) :
    finrank K (Submodule.span K (range fun j z => f j (σ z))) ≤ finrank K (Submodule.span K (range f)) := by
  have := Module.Finite.span_of_finite K (finite_range f)
  have e : Submodule.span K (range fun j z => f j (σ z)) = (Submodule.span K (range f)).map (LinearMap.funLeft K K σ) := by
    rw [Submodule.map_span, ← range_comp]
    rfl
  rw [e]
  exact Submodule.finrank_map_le _ _

abbrev homogeneousMonomialSpan (e : ℕ) (y : Z → ι → K) : Submodule K (Z → K) := .span K (range fun (w : Fin e → ι) z => ∏ s, y z (w s))
variable {y : Z → ι → K}
theorem mul_mem_monomialSpan_add {a b : ℕ} {g g' : Z → K} (h : g ∈ homogeneousMonomialSpan a y) (h' : g' ∈ homogeneousMonomialSpan b y) : g * g' ∈ homogeneousMonomialSpan (a + b) y := by
  have : homogeneousMonomialSpan a y * homogeneousMonomialSpan b y ≤ homogeneousMonomialSpan (a + b) y := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩
    exact ⟨Fin.append w w', funext fun z => by simp [Fin.prod_univ_add]⟩
  exact this (Submodule.mul_mem_mul h h')
theorem coord_mem_monomialSpan_one (i : ι) : (fun z => y z i) ∈ homogeneousMonomialSpan 1 y := Submodule.subset_span ⟨fun _ => i, by simp⟩
theorem exists_poly_of_mem_monomialSpan {e : ℕ} {g : Z → K} (h : g ∈ homogeneousMonomialSpan e y) : ∃ P : MvPolynomial ι K, ∀ z (c : K), P.eval (c • y z) = c ^ e * g z := by
  induction h using Submodule.span_induction with
  | mem g h => obtain ⟨w, rfl⟩ := h; exact ⟨∏ s, .X (w s), by simp [Finset.prod_mul_distrib]⟩
  | zero => exact ⟨0, by simp⟩
  | add g g' _ _ a b => exact a.elim fun P p => b.elim fun P' p' => ⟨P + P', by simp [p, p', mul_add]⟩
  | smul c g _ a => exact a.elim fun P p => ⟨.C c * P, fun z d => by simp [p, mul_left_comm]⟩
def spanProductsNonzero (y : Z → ι → K) : Prop := ∀ a b, ∀ g ∈ homogeneousMonomialSpan a y, ∀ g' ∈ homogeneousMonomialSpan b y, g ≠ 0 → g' ≠ 0 → g * g' ≠ 0
theorem span_products_nonzero_of_prime_vanishing (exists_torsion_mul_eval_ne_zero : ∀ P P' : MvPolynomial ι K, (∀ a (c : K), (P * P').eval (c • y a) = 0) → (∀ a (c : K), P.eval (c • y a) = 0) ∨ ∀ a (c : K), P'.eval (c • y a) = 0) :
    spanProductsNonzero y := by
  intro a b g h g' h' n n' e
  obtain ⟨P, p⟩ := exists_poly_of_mem_monomialSpan h
  obtain ⟨P', p'⟩ := exists_poly_of_mem_monomialSpan h'
  rcases exists_torsion_mul_eval_ne_zero P P' fun z c => by rw [map_mul, p, p', mul_mul_mul_comm, show g z * g' z = 0 from congrFun e z, mul_zero] with k | k
  · exact n (funext fun z => by simpa using (p z 1).symm.trans (k z 1))
  · exact n' (funext fun z => by simpa using (p' z 1).symm.trans (k z 1))
theorem mul_prod_mem_and_ne_zero (d : spanProductsNonzero y) {I : Type} {a e : ℕ} {θ : Z → K} (h : θ ∈ homogeneousMonomialSpan a y) (s : Finset I) (g : I → Z → K) (hg : ∀ i, g i ∈ homogeneousMonomialSpan e y) :
    θ * ∏ i ∈ s, g i ∈ homogeneousMonomialSpan (a + s.card * e) y ∧ (θ ≠ 0 → (∀ i, g i ≠ 0) → θ * ∏ i ∈ s, g i ≠ 0) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, mul_one, Finset.card_empty, zero_mul]
    exact ⟨h, fun a _ => a⟩
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.card_cons, add_mul, one_mul, ← add_assoc, mul_comm (g i), ← mul_assoc]
    exact ⟨mul_mem_monomialSpan_add ih.1 (hg i), fun a b => d _ _ _ ih.1 _ (hg i) (ih.2 a b) (b i)⟩
theorem mul_pow_mem_and_ne_zero (d : spanProductsNonzero y) {a : ℕ} {η θ : Z → K} (h : η ∈ homogeneousMonomialSpan a y) (h' : θ ∈ homogeneousMonomialSpan 1 y) (m : ℕ) : η * θ ^ m ∈ homogeneousMonomialSpan (a + m) y ∧ (η ≠ 0 → θ ≠ 0 → η * θ ^ m ≠ 0) := by
  have := mul_prod_mem_and_ne_zero d h (Finset.range m) (fun _ => θ) fun _ => h'
  rw [Finset.prod_const, Finset.card_range, mul_one] at this
  exact ⟨this.1, fun a b => this.2 a fun _ => b⟩

theorem exists_matrices_for_eval_ratio_pow [Finite ι] (d : spanProductsNonzero y) {k m r : ℕ} (f : Fin r → Z → K) (B : Set Z) {ξ θ : Z → K} (hξ : ξ ∈ homogeneousMonomialSpan 1 y) (hθ : θ ∈ homogeneousMonomialSpan 1 y) (hThetaNe5 : θ ≠ 0)
    (sp : ∀ g ∈ homogeneousMonomialSpan (k + m) y, ∃ c : Fin r → K, ∀ w ∈ B, g w = ∑ l, c l * f l w) (gen : ∀ g ∈ homogeneousMonomialSpan (k + m) y, (∀ w ∈ B, g w = 0) → g = 0) :
    ∃ S T : Matrix (Fin r) (Fin (finrank K (homogeneousMonomialSpan k y))) K, Function.Injective T.mulVec ∧ ∀ z : Fin r → Z, (∀ i, z i ∈ B ∧ θ (z i) ≠ 0) →
      (of fun i l => f l (z i)) * S = diagonal (fun i => (ξ (z i) / θ (z i)) ^ m) * (of fun i l => f l (z i)) * T := by
  have : Module.Finite K (homogeneousMonomialSpan k y) := Module.Finite.span_of_finite K (finite_range _)
  let η := Module.finBasis K (homogeneousMonomialSpan k y)
  choose S hS using fun l => sp _ (mul_pow_mem_and_ne_zero d (η l).2 hξ m).1
  choose T hT using fun l => sp _ (mul_pow_mem_and_ne_zero d (η l).2 hθ m).1
  refine ⟨(of S)ᵀ, (of T)ᵀ, (injective_iff_map_eq_zero (of T)ᵀ.mulVecLin).2 fun u hu => ?_, fun z hz => ?_⟩
  · have p := mul_pow_mem_and_ne_zero d (∑ l, u l • η l).2 hθ m
    refine funext (Fintype.linearIndependent_iff.1 η.linearIndependent u (Subtype.ext (by_contra fun n => p.2 n hThetaNe5 (gen _ p.1 fun w hw => ?_))))
    have e : ∀ q, ∑ l, T l q * u l = 0 := congrFun hu
    have : ∑ l, u l * ((η l : Z → K) * θ ^ m) w = ∑ q, (∑ l, T l q * u l) * f q w := by
      simp only [hT _ w hw, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ => by ring
    simpa [e, Finset.sum_mul, mul_assoc] using this
  · ext i l
    have e : ∀ S : Fin (finrank K (homogeneousMonomialSpan k y)) → Fin r → K, ((of fun i l => f l (z i)) * (of S)ᵀ) i l = ∑ q, S l q * f q (z i) := fun S => by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    have := (hz i).2
    rw [Matrix.mul_assoc, diagonal_mul, e, e, ← hS l _ (hz i).1, ← hT l _ (hz i).1, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, div_pow]
    field_simp
end CanonicalHeights2.P.InterpolationDeterminantArgument
