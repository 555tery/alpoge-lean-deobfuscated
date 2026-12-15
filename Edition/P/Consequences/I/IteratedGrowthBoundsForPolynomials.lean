/- Reading edition
Tracks degree and coefficient height bounds through polynomial arithmetic, finite
products, determinants, adjugates and exact division using explicit numbers of growth
function iterations.
-/

module
public import P.Consequences.P.PolynomialTraceAndQuotientGrowth
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.PolynomialGrowthBounds
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

section OrderedLevels
variable {F : Type} [Field F] [NumberField F]

def IteratePolyBound (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  PolynomialBound3 p (G^[k] g) (G^[k] g * (1 + H))

def IterateBivariateBound (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (A : F[X][X]) : Prop :=
  BivariatePolynomialBound2 A (G^[k] g) (G^[k] g) (G^[k] g * (1 + H))

variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

theorem iterate_poly_bound_of_bounds (hH : 0 ≤ H) {p : F[X]} {D k X : ℕ} {c : ℝ} (h : PolynomialBound3 p D c)
    (hD : D ≤ G^[k] g) (hX : X ≤ G^[k] g) (hc : c ≤ X * (1 + H)) : IteratePolyBound G g k H p :=
  polynomial_bound_mono4 h hD (hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by linarith)))

theorem iterate_bivariate_bound_of_bounds (hH : 0 ≤ H) {A : F[X][X]} {hYBound8 Datum2 k X : ℕ} {c : ℝ}
    (h : BivariatePolynomialBound2 A hYBound8 Datum2 c) (hD2 : hYBound8 ≤ G^[k] g) (hDNe : Datum2 ≤ G^[k] g) (hX : X ≤ G^[k] g)
    (hc : c ≤ X * (1 + H)) : IterateBivariateBound G g k H A :=
  ⟨h.1.trans hD2, fun i => iterate_poly_bound_of_bounds hH (h.2 i) hDNe hX hc⟩

theorem iterate_poly_bound_mono (hG : Good G) (hH : 0 ≤ H) {p : F[X]} {k k' : ℕ}
    (h : IteratePolyBound G g k H p) (hk : k ≤ k') : IteratePolyBound G g k' H p :=
  iterate_poly_bound_of_bounds hH h (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem iterate_bivariate_bound_mono (hG : Good G) (hH : 0 ≤ H) {A : F[X][X]} {k k' : ℕ}
    (h : IterateBivariateBound G g k H A) (hk : k ≤ k') : IterateBivariateBound G g k' H A :=
  iterate_bivariate_bound_of_bounds hH h (hG.up le_rfl hk) (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem succ_le_next_iterate (hG : Good G) {k x : ℕ} (hx : x ≤ G^[k] g) : x + 1 ≤ G^[k + 1] g :=
  le_trans (by simp) (hG.mul_le_next_iterate2 (i := k) (b := g) (x := x + 1) (y := 1) (by omega)
    (by omega))

theorem twice_add_four_le_next_iterate (hG : Good G) {k x : ℕ} (hx : x ≤ G^[k] g) :
    2 * x + 4 ≤ G^[k + 1] g :=
  le_trans (by nlinarith) (hG.mul_le_next_iterate2 (i := k) (b := g) (x := x + 2) (y := 2) (by omega)
    (by omega))

theorem iterate_poly_bound_sub (hG : Good G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : IteratePolyBound G g k H p) (hq : IteratePolyBound G g k H q) : IteratePolyBound G g (k + 1) H (p - q) := by
  refine iterate_poly_bound_of_bounds hH (polynomial_bound_sub hp hq) (hG.up le_rfl (by omega))
    (twice_add_four_le_next_iterate hG le_rfl) ?_
  push_cast
  nlinarith

theorem iterate_poly_bound_mul (hG : Good G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : IteratePolyBound G g k H p) (hq : IteratePolyBound G g k H q) : IteratePolyBound G g (k + 2) H (p * q) := by
  have h1 := twice_add_four_le_next_iterate hG (g := g) (k := k) le_rfl
  have h2 := succ_le_next_iterate hG (g := g) (k := k) le_rfl
  refine iterate_poly_bound_of_bounds hH (polynomial_bound_mul3 hp hq) ?_ (hG.val_prod_le_add h1 h2) ?_
  · exact hG.up (hG.val_add_le le_rfl le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem iterate_poly_bound_nat_cast_mul (hG : Good G) (hH : 0 ≤ H) {p : F[X]} {k n : ℕ}
    (hn : n ≤ G^[k] g) (hp : IteratePolyBound G g k H p) : IteratePolyBound G g (k + 1) H ((n : F[X]) * p) := by
  refine iterate_poly_bound_of_bounds hH (polynomial_bound_nat_cast_mul n hp) (hG.up le_rfl (by omega)) (hG.val_add_le le_rfl hn) ?_
  push_cast
  nlinarith

theorem iterate_bivariate_bound_finset_sum (hG : Good G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι)
    (f : ι → F[X][X]) {k : ℕ} (hs : s.card ≤ G^[k] g)
    (h : ∀ i ∈ s, IterateBivariateBound G g k H (f i)) :
    IterateBivariateBound G g (k + 2) H (∑ i ∈ s, f i) := by
  refine iterate_bivariate_bound_of_bounds hH (bivariate_bound_sum s f h) (hG.up le_rfl (by omega)) (hG.up le_rfl (by omega))
    (hG.val_prod_le_add (hG.up hs (Nat.le_succ k)) (succ_le_next_iterate hG le_rfl)) ?_
  push_cast
  have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
  calc (s.card : ℝ) * ((G^[k] g : ℕ) * (1 + H) + 1)
      ≤ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = s.card * ((G^[k] g : ℕ) + 1) * (1 + H) := by ring

theorem le_iterate_add_two_of_le_thousand (hG : Good G) {k c : ℕ} (hc : c ≤ 1000) : c ≤ G^[k + 2] g := by
  have h := hG.thousand_le_iterate (G^[k] g)
  rw [← Function.iterate_add_apply, Nat.add_comm 2 k] at h
  omega

theorem iterate_poly_bound_finset_prod (hG : Good G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X])
    {k : ℕ} (hs : s.card ≤ G^[k] g) (h : ∀ i ∈ s, IteratePolyBound G g k H (f i)) :
    IteratePolyBound G g (k + 3) H (∏ i ∈ s, f i) := by
  have h1 := twice_add_four_le_next_iterate hG (g := g) (k := k) le_rfl
  have h2 := succ_le_next_iterate hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ s.card ≤ G^[k + 2] g := hG.twice_pow_le h1 (hG.up hs (by omega))
  refine iterate_poly_bound_of_bounds hH (polynomial_bound_prod s f (by positivity) h) ?_
    (hG.val_prod_le_add hp (hG.up h2 (by omega))) ?_
  · exact hG.up (hG.val_prod_le_add hs le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ s.card := by positivity
    push_cast
    have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
    calc (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * ((G^[k] g : ℕ) * (1 + H) + 1)
        ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
          mul_le_mul_of_nonneg_left this hq
      _ = _ := by ring

theorem factorial_pow_iterate_and_height_bounds (hG : Good G) (hH : 0 ≤ H) {k r : ℕ} (hr : r ≤ G^[k] g) :
    r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) ≤ G^[k + 5] g ∧
      (r.factorial : ℝ) *
          ((2 * (G^[k] g : ℕ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1) ≤
        ((r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
  have h1 := twice_add_four_le_next_iterate hG (g := g) (k := k) le_rfl
  have h2 := succ_le_next_iterate hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ r ≤ G^[k + 2] g := hG.twice_pow_le h1 (hG.up hr (by omega))
  have h3 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) ≤ G^[k + 3] g :=
    hG.val_prod_le_add hp (hG.up h2 (by omega))
  have h4 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1 ≤ G^[k + 4] g :=
    hG.val_add_le h3 (hG.up (le_iterate_add_two_of_le_thousand hG (k := k) (by norm_num)) (by omega))
  refine ⟨hG.val_prod_le_add (hG.up (hG.factorial_le_growth hr) (by omega)) h4, ?_⟩
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ r := by positivity
  have hf : (0 : ℝ) ≤ r.factorial := Nat.cast_nonneg _
  push_cast
  have : (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1 ≤
      ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg hq hH, mul_nonneg (mul_nonneg hq h0) hH]
  calc (r.factorial : ℝ) *
        ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ r.factorial *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this hf
    _ = _ := by ring

theorem iterate_poly_bound_det (hG : Good G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, IteratePolyBound G g k H (M i j)) :
    IteratePolyBound G g (k + 5) H M.det := by
  obtain ⟨hb, hc⟩ := factorial_pow_iterate_and_height_bounds hG hH (g := g) hr
  exact iterate_poly_bound_of_bounds hH (polynomial_bound_det M (by positivity) h)
    (hG.up (hG.val_prod_le_add hr le_rfl) (by omega)) hb hc

theorem iterate_poly_bound_adjugate_entry (hG : Good G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, IteratePolyBound G g k H (M i j))
    (i j : Fin r) : IteratePolyBound G g (k + 5) H (M.adjugate i j) := by
  obtain ⟨hb, hc⟩ := factorial_pow_iterate_and_height_bounds hG hH (g := g) hr
  exact iterate_poly_bound_of_bounds hH (polynomial_bound_adjugate_entry M (by positivity) h i j)
    (hG.up (hG.val_prod_le_add hr le_rfl) (by omega)) hb hc

theorem iterate_bivariate_bound_mul (hG : Good G) (hH : 0 ≤ H) {A B : F[X][X]} {k : ℕ}
    (hA : IterateBivariateBound G g k H A) (hB : IterateBivariateBound G g k H B) : IterateBivariateBound G g (k + 4) H (A * B) := by
  have h1 := twice_add_four_le_next_iterate hG (g := g) (k := k) le_rfl
  have h2 := succ_le_next_iterate hG (g := g) (k := k) le_rfl
  have h3 : (2 * G^[k] g + 4) * (G^[k] g + 1) + 1 ≤ G^[k + 3] g :=
    hG.val_add_le (hG.up (hG.val_prod_le_add h1 h2) (by omega)) (le_iterate_add_two_of_le_thousand hG (by norm_num))
  have hd : G^[k] g + G^[k] g ≤ G^[k + 4] g := hG.up (hG.val_add_le le_rfl le_rfl) (by omega)
  refine iterate_bivariate_bound_of_bounds hH (bivariate_bound_mul hA hB) hd hd
    (hG.val_prod_le_add (hG.up h1 (by omega)) h3) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  have e1 : ((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1 ≤ 2 * (G^[k] g : ℕ) + 4 := by linarith
  have e2 : (((G^[k] g : ℕ) : ℝ) + 1) *
      ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1
      ≤ ((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1) *
        ((((G^[k] g : ℕ) : ℝ) + 1) *
          ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

theorem iterate_bivariate_bound_C_mul (hG : Good G) (hH : 0 ≤ H) {p : F[X]} {A : F[X][X]} {k : ℕ}
    (hp : IteratePolyBound G g k H p) (hA : IterateBivariateBound G g k H A) : IterateBivariateBound G g (k + 2) H (C p * A) := by
  have h1 := twice_add_four_le_next_iterate hG (g := g) (k := k) le_rfl
  have h2 := succ_le_next_iterate hG (g := g) (k := k) le_rfl
  refine iterate_bivariate_bound_of_bounds hH (bivariate_bound_C_mul hp hA) (hG.up le_rfl (by omega))
    (hG.up (hG.val_add_le le_rfl le_rfl) (by omega)) (hG.val_prod_le_add h1 h2) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem iterate_bound_of_monic_model_operation (hG : Good G) (hH : 0 ≤ H) {P A : F[X][X]} {k : ℕ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (hIndexWeightEq : DegreeLe2 P g) (hP : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (hA : IterateBivariateBound G g k H A) : IteratePolyBound G g (k + 7) H (tracePolynomial P A) := by
  have hg : g ≤ G^[k] g := hG.le_growth_iterate k g
  have hnk : P.natDegree ≤ G^[k] g := hIndexWeightEq.1.trans hg
  have h := polynomial_bound_trace_polynomial hm hn hIndexWeightEq hP hH hA
  set N := G^[k] g with hN
  set n := P.natDegree with hn'
  have a1 : n + 1 ≤ G^[k + 3] g := hG.up (succ_le_next_iterate hG hnk) (by omega)
  have a2 : N + 2 ≤ G^[k + 3] g := hG.up ((by omega : N + 2 ≤ 2 * N + 4).trans
    (twice_add_four_le_next_iterate hG (g := g) (k := k) le_rfl)) (by omega)
  have a3 : (n + N) * g + 2 ≤ G^[k + 3] g :=
    hG.val_add_le (hG.val_prod_le_add (hG.val_add_le hnk le_rfl) (hG.up hg (by omega)))
      (le_iterate_add_two_of_le_thousand hG (k := k) (c := 2) (by norm_num))
  have hPowLeIter : (2 * g + 6) ^ (n + N) ≤ G^[k + 3] g := by
    have hIterGe : 2 * g + 6 ≤ G^[k + 2] g := (by omega : 2 * g + 6 ≤ 2 * (N + 1) + 4).trans
      (twice_add_four_le_next_iterate hG (succ_le_next_iterate hG le_rfl))
    exact hG.twice_pow_le hIterGe (hG.up (hG.val_add_le hnk le_rfl) (by omega))
  have hX : (n + 1) * (N + 2) * ((n + N) * g + 2) * (2 * g + 6) ^ (n + N) * (N + 2) ≤
      G^[k + 7] g :=
    hG.val_prod_le_add (hG.val_prod_le_add (hG.val_prod_le_add (hG.val_prod_le_add a1 a2) (hG.up a3 (by omega)))
      (hG.up hPowLeIter (by omega))) (hG.up a2 (by omega))
  refine iterate_poly_bound_of_bounds hH h ?_ hX ?_
  · exact hG.up (hG.val_add_le (hG.up le_rfl (by omega)) (hG.val_prod_le_add (hG.val_add_le hnk le_rfl)
      (hG.up hg (by omega)))) (by omega)
  · have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hc : (N : ℝ) * (1 + H) + H + 2 ≤ ((N : ℝ) + 2) * (1 + H) := by nlinarith
    have hq : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
        (2 * (g : ℝ) + 6) ^ (n + N) := by positivity
    calc ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          ((N : ℝ) * (1 + H) + H + 2)
        ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          (((N : ℝ) + 2) * (1 + H)) := mul_le_mul_of_nonneg_left hc hq
      _ = _ := by push_cast; ring

theorem iterate_poly_bound_of_exact_div (hG : Good G) (hH : 0 ≤ H) {D N Q : F[X]} {k : ℕ} (hD0 : D ≠ 0)
    (hD : IteratePolyBound G g k H D) (hN : ∀ j, ht (N.coeff j) ≤ G^[k] g * (1 + H))
    (hQ : Q.natDegree ≤ G^[k] g) (hDAux7 : D * Q = N) : IteratePolyBound G g (k + 5) H Q := by
  have h := polynomial_bound_exact_quotient hD0 hD.2 hN hQ hDAux7
  set M := G^[k] g with hM
  have a1 : (M + 1) * (M + 1) ≤ G^[k + 2] g :=
    hG.val_prod_le_add (succ_le_next_iterate hG le_rfl) (succ_le_next_iterate hG le_rfl)
  have a2 : M + (M + 1) * (M + 1) + 1 ≤ G^[k + 4] g :=
    hG.val_add_le (hG.val_add_le (hG.up le_rfl (by omega)) a1) (le_iterate_add_two_of_le_thousand hG (k := k + 1) (by norm_num))
  have hX : 2 ^ M * (M + (M + 1) * (M + 1) + 1) ≤ G^[k + 5] g :=
    hG.val_prod_le_add (hG.up (hG.two_pow_le_growth (le_rfl : M ≤ G^[k] g)) (by omega)) a2
  refine iterate_poly_bound_of_bounds hH h (hG.up le_rfl (by omega)) hX ?_
  have h0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hc : (M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1 ≤
      ((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (2 : ℝ) ^ M * ((M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1)
      ≤ 2 ^ M * (((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by push_cast; ring

end OrderedLevels

end ArithmeticResults.Curves2.PolynomialGrowthBounds
