/- Reading edition
Constructs simultaneous decompositions g = A² + (z − a)B² + 2C with valuation bounds by
combining polynomial factorization, bounded arithmetic and separation of even and odd
powers.
-/

import P.Arithmetic.D.DyadicQuadraticLiftAndComplexTransfer

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth
open Classical

namespace exists_bounded_quadratic_decomposition

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

lemma eq_mk_dim_order (x : Γ) (hx : x ≠ 0) : x = mk (size2 x) (-secondaryOrder x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, size2, secondaryOrder]

lemma mk_le_mk_iff7 (r r' : ℝ) (n n' : ℤ) : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

lemma mk_mul_mk2 (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

lemma mk_zero_zero5 : mk 0 0 = 1 := rfl

lemma eq_one_of_dim_order_zero11 (x : Γ) (hx : x ≠ 0) (h1 : size2 x = 0) (h2 : secondaryOrder x = 0) : x = 1 := by
  rw [eq_mk_dim_order x hx, h1, h2]; rfl

lemma valuation_add_sq_le {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (a ^ 2) ≤ m)
    (hb : w (b ^ 2) ≤ m) : w ((a + b) ^ 2) ≤ m := by
  rw [map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) hb
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) ha

lemma le_of_sq_le_sq4 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h

structure FormTriple (F : Type) where
  A : F
  B : F
  C : F

section
variable {F : Type} [Field F] (t : F)

def val (x : FormTriple F) : F := x.A ^ 2 + t * x.B ^ 2 + 2 * x.C
def tripleMul (x y : FormTriple F) : FormTriple F := ⟨x.A * y.A + t * x.B * y.B, x.A * y.B + y.A * x.B,
  -(2 * (t * x.A * y.A * x.B * y.B)) + x.C * (y.A ^ 2 + t * y.B ^ 2) + y.C * (x.A ^ 2 + t * x.B ^ 2)
    + 2 * (x.C * y.C)⟩
def tripleAdd (x y : FormTriple F) : FormTriple F := ⟨x.A + y.A, x.B + y.B, x.C + y.C - x.A * y.A - t * x.B * y.B⟩
def Le (w : Valuation F Γ) (x : FormTriple F) (m : Γ) : Prop :=
  w (x.A ^ 2) ≤ m ∧ w (t * x.B ^ 2) ≤ m ∧ w x.C ≤ m

lemma val_tripleMul (x y : FormTriple F) : val t (tripleMul t x y) = val t x * val t y := by
  unfold val tripleMul; ring
lemma val_tripleAdd (x y : FormTriple F) : val t (tripleAdd t x y) = val t x + val t y := by
  unfold val tripleAdd; ring

variable {t}

lemma valuation_mul_sq (w : Valuation F Γ) (a b : F) : w ((a * b) ^ 2) = w (a ^ 2) * w (b ^ 2) := by
  rw [mul_pow, map_mul]

lemma weighted_sq_add_le (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (t * a ^ 2) ≤ m)
    (hb : w (t * b ^ 2) ≤ m) : w (t * (a + b) ^ 2) ≤ m := by
  rw [map_mul, map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) _) hb
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) _) ha

lemma tripleMul_le_mul (w : Valuation F Γ) (h2 : w 2 ≤ 1) (x y : FormTriple F) (m n : Γ) (hx : Le t w x m)
    (hy : Le t w y n) : Le t w (tripleMul t x y) (m * n) := by
  obtain ⟨xa, stageCost, xc⟩ := hx
  obtain ⟨orderedDeltaFourthPowerValue, yb, hInvLogMulLe⟩ := hy
  have e1 : w ((x.A * y.A) ^ 2) ≤ m * n := by rw [valuation_mul_sq]; exact mul_le_mul' xa orderedDeltaFourthPowerValue
  have e2 : w ((t * x.B * y.B) ^ 2) ≤ m * n := by
    have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' stageCost yb
  have e3 : w (t * (x.A * y.B) ^ 2) ≤ m * n := by
    have : t * (x.A * y.B) ^ 2 = x.A ^ 2 * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' xa yb
  have hEstimate12 : w (t * (y.A * x.B) ^ 2) ≤ m * n := by
    have : t * (y.A * x.B) ^ 2 = (t * x.B ^ 2) * y.A ^ 2 := by ring
    rw [this, map_mul]; exact mul_le_mul' stageCost orderedDeltaFourthPowerValue
  have hRelBound : w (t * x.A * y.A * x.B * y.B) ≤ m * n := by
    have h : w (t * x.A * y.A * x.B * y.B) ^ 2 ≤ (m * n) ^ 2 := by
      have : (t * x.A * y.A * x.B * y.B) ^ 2 =
          x.A ^ 2 * (t * x.B ^ 2) * (y.A ^ 2 * (t * y.B ^ 2)) := by
        ring
      rw [← map_pow, this, Valuation.map_mul w (x.A ^ 2 * (t * x.B ^ 2)),
        Valuation.map_mul w (x.A ^ 2),
        Valuation.map_mul w (y.A ^ 2), mul_pow, sq m, sq n]
      exact mul_le_mul' (mul_le_mul' xa stageCost) (mul_le_mul' orderedDeltaFourthPowerValue yb)
    exact le_of_sq_le_sq4 h
  have two : ∀ e : F, w (2 * e) ≤ w e := fun e => by
    rw [map_mul]; exact mul_le_of_le_one_left' h2
  refine ⟨valuation_add_sq_le w _ _ _ e1 e2, weighted_sq_add_le w _ _ _ e3 hEstimate12, ?_⟩
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [Valuation.map_neg]; exact le_trans (two _) hRelBound
  · rw [map_mul]; exact mul_le_mul' xc (w.map_add_le orderedDeltaFourthPowerValue yb)
  · rw [map_mul, mul_comm m n]; exact mul_le_mul' hInvLogMulLe (w.map_add_le xa stageCost)
  · exact le_trans (two _) (by rw [map_mul]; exact mul_le_mul' xc hInvLogMulLe)

lemma tripleAdd_le (w : Valuation F Γ) (_h2 : w 2 ≤ 1) (x y : FormTriple F) (m : Γ) (hx : Le t w x m)
    (hy : Le t w y m) : Le t w (tripleAdd t x y) m := by
  obtain ⟨xa, stageCost, xc⟩ := hx
  obtain ⟨orderedDeltaFourthPowerValue, yb, hInvLogMulLe⟩ := hy
  refine ⟨valuation_add_sq_le w _ _ _ xa orderedDeltaFourthPowerValue, weighted_sq_add_le w _ _ _ stageCost yb, ?_⟩
  have hA : w (x.A * y.A) ≤ m := by
    have h : w (x.A * y.A) ^ 2 ≤ m ^ 2 := by
      rw [← map_pow, mul_pow, Valuation.map_mul w (x.A ^ 2), sq m]; exact mul_le_mul' xa orderedDeltaFourthPowerValue
    exact le_of_sq_le_sq4 h
  have hB : w (t * x.B * y.B) ≤ m := by
    have h : w (t * x.B * y.B) ^ 2 ≤ m ^ 2 := by
      have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
      rw [← map_pow, this, Valuation.map_mul w (t * x.B ^ 2), sq m]; exact mul_le_mul' stageCost yb
    exact le_of_sq_le_sq4 h
  show w (x.C + y.C - x.A * y.A - t * x.B * y.B) ≤ m
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine w.map_add_le (w.map_add_le (w.map_add_le xc hInvLogMulLe) ?_) ?_
  · rw [Valuation.map_neg]; exact hA
  · rw [Valuation.map_neg]; exact hB

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

lemma disc_const_eq_mk_log_norm (a ρ s : K) (hs : s ≠ 0) : H.v a ρ (ι s) = mk (Real.log ‖s‖) 0 := by
  have h0 : H.v a ρ (ι s) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs
  rw [eq_mk_dim_order _ h0, H.norm, H.real, neg_zero]

lemma disc_const_le_of_norm_le (a ρ s s' : K) (h : ‖s‖ ≤ ‖s'‖) : H.v a ρ (ι s) ≤ H.v a ρ (ι s') := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  have hs' : s' ≠ 0 := by
    intro h'; rw [h', norm_zero] at h; exact hs (norm_le_zero_iff.mp h)
  rw [disc_const_eq_mk_log_norm H a ρ s hs, disc_const_eq_mk_log_norm H a ρ s' hs', mk_le_mk_iff7]
  rcases (Real.log_le_log (norm_pos_iff.mpr hs) h).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

lemma disc_const_lt_of_norm_lt (a ρ s s' : K) (h : ‖s‖ < ‖s'‖) : H.v a ρ (ι s) < H.v a ρ (ι s') := by
  have hs' : s' ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    have hNonzero : H.v a ρ (ι s') ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K F)).mpr hs')
    exact zero_lt_iff.mpr hNonzero
  rw [disc_const_eq_mk_log_norm H a ρ s hs, disc_const_eq_mk_log_norm H a ρ s' hs']
  apply lt_of_not_ge
  rw [mk_le_mk_iff7]
  have := Real.log_lt_log (norm_pos_iff.mpr hs) h
  rintro (h1 | ⟨h1, -⟩) <;> linarith

lemma disc_const_le_one (a ρ s : K) (h : ‖s‖ ≤ 1) : H.v a ρ (ι s) ≤ 1 := by
  simpa using disc_const_le_of_norm_le H a ρ s 1 (by simpa using h)

lemma disc_const_lt_one (a ρ s : K) (h : ‖s‖ < 1) : H.v a ρ (ι s) < 1 := by
  simpa using disc_const_lt_of_norm_lt H a ρ s 1 (by simpa using h)

lemma disc_const_eq_one (a ρ s : K) (h : ‖s‖ = 1) : H.v a ρ (ι s) = 1 := by
  have hs : s ≠ 0 := by rintro rfl; simp at h
  rw [disc_const_eq_mk_log_norm H a ρ s hs, h, Real.log_one, mk_zero_zero5]

lemma disc_normalized_coordinate_eq_one (a ρ : K) (hA : AdmissibleRadius c a ρ) : H.v a ρ ((z - ι a) / ι ρ) = 1 := by
  have := H.coneMetricMatrix a ρ hA Polynomial.X
  rwa [Polynomial.aeval_X, Polynomial.support_X (R := PadicAlgCl p), Finset.sup_singleton,
    Polynomial.coeff_X_one,
    map_one, map_one] at this

lemma disc_z_sub_center_eq_radius (a ρ : K) (hA : AdmissibleRadius c a ρ) : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  rw [← mul_div_cancel₀ (z - ι a) hρ, map_mul, disc_normalized_coordinate_eq_one H a ρ hA, mul_one]

lemma disc_z_sub_const_lower_bounds (a ρ r : K) (hA : AdmissibleRadius c a ρ) :
    H.v a ρ (ι (a - r)) ≤ H.v a ρ (z - ι r) ∧ H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι r) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  set P : Polynomial K := Polynomial.C ρ * Polynomial.X + Polynomial.C (a - r) with hPEq
  have hP : Polynomial.aeval ((z - ι a) / ι ρ) P = z - ι r := by
    simp only [hPEq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_sub]
    rw [mul_div_cancel₀ _ hρ]; ring
  have hg := H.coneMetricMatrix a ρ hA P
  rw [hP] at hg
  have c0 : P.coeff 0 = a - r := by simp [hPEq]
  have c1 : P.coeff 1 = ρ := by simp [hPEq]
  constructor
  · by_cases h0 : a - r = 0
    · rw [h0, map_zero, map_zero]; exact zero_le
    have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c0]; exact h0))
    rw [hg]; simp only [c0] at this; exact this
  · have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c1]; exact hA.2.1))
    rw [hg]; simp only [c1] at this; exact this

lemma point_const_eq_one (b : K) (hb : InOpenDiscOrAnnulus c b) (s : K) (hs : s ≠ 0) : H.u b (ι s) = 1 :=
  eq_one_of_dim_order_zero11 _ (by rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs)
    ((H.place b hb).1.1 _) ((H.place b hb).1.2 s)

lemma point_const_le_one (b : K) (hb : InOpenDiscOrAnnulus c b) (s : K) : H.u b (ι s) ≤ 1 := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  · exact (point_const_eq_one H b hb s hs).le

lemma valuationOrder_zero2 : secondaryOrder (0 : Γ) = 0 := by simp [secondaryOrder]

lemma point_z_sub_center_eq_mk (b : K) (hb : InOpenDiscOrAnnulus c b) : H.u b (z - ι b) = mk 0 (-1) := by
  have h1 := (H.place b hb).2
  have h0 : H.u b (z - ι b) ≠ 0 := by
    intro h; rw [h, valuationOrder_zero2] at h1; exact absurd h1 (by norm_num)
  rw [eq_mk_dim_order _ h0, (H.place b hb).1.1, h1]

lemma point_z_sub_center_lt_one (b : K) (hb : InOpenDiscOrAnnulus c b) : H.u b (z - ι b) < 1 := by
  rw [point_z_sub_center_eq_mk H b hb, ← mk_zero_zero5]
  apply lt_of_not_ge
  rw [mk_le_mk_iff7]
  rintro (h | ⟨-, h⟩) <;> norm_num at h

lemma point_z_le_one (b : K) (hb : InOpenDiscOrAnnulus c b) : H.u b z ≤ 1 := by
  have := (H.u b).map_add_le (point_z_sub_center_lt_one H b hb).le (point_const_le_one H b hb b)
  rwa [sub_add_cancel] at this

lemma point_z_sub_const_eq_one_of_ne (b : K) (hb : InOpenDiscOrAnnulus c b) (r : K) (hr : r ≠ b) : H.u b (z - ι r) = 1 := by
  have : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rw [this, (H.u b).map_add_eq_of_lt_right, point_const_eq_one H b hb _ (sub_ne_zero.mpr hr.symm)]
  rw [point_const_eq_one H b hb _ (sub_ne_zero.mpr hr.symm)]
  exact point_z_sub_center_lt_one H b hb

lemma point_le_one_of_weighted_sq_le_one (b : K) (hb : InOpenDiscOrAnnulus c b) (B : F) (h : H.u b ((z - ι b) *
    B ^ 2) ≤ 1) : H.u b B ≤ 1 := by
  by_cases hB : B = 0
  · rw [hB, map_zero]; exact zero_le
  have h0 : H.u b B ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hB
  rw [map_mul, map_pow, point_z_sub_center_eq_mk H b hb, eq_mk_dim_order _ h0, (H.place b hb).1.1, sq, mk_mul_mk2, mk_mul_mk2,
    ← mk_zero_zero5, mk_le_mk_iff7] at h
  rw [eq_mk_dim_order _ h0, (H.place b hb).1.1, ← mk_zero_zero5, mk_le_mk_iff7]
  rcases h with h | ⟨-, h⟩
  · norm_num at h
  · right; constructor
    · rfl
    · omega


lemma norm_two_le_one : ‖(2 : K)‖ ≤ 1 := by
  have := IsUltrametricDist.norm_natCast_le_one K 2
  simpa using this

lemma disc_two_le_one (a ρ : K) : H.v a ρ 2 ≤ 1 := by
  have := disc_const_le_one H a ρ 2 norm_two_le_one
  rwa [map_ofNat] at this

lemma point_two_le_one (b : K) (hb : InOpenDiscOrAnnulus c b) : H.u b 2 ≤ 1 := by
  have := point_const_le_one H b hb 2
  rwa [map_ofNat] at this

def squareTriple (h : F) : FormTriple F := ⟨h, 0, 0⟩

lemma val_square_triple (t h : F) : val t (squareTriple h) = h ^ 2 := by simp [val, squareTriple]

lemma square_triple_le (t : F) (w : Valuation F Γ) (h : F) : Le t w (squareTriple h) (w (h ^ 2)) := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp [squareTriple]

def Good (a : K) (badLocus : Set K) (y : F) : Prop := ∃ x : FormTriple F, val (z - ι a) x = y ∧
  (∀ ρ, AdmissibleRadius c a ρ → Le (z - ι a) (H.v a ρ) x (H.v a ρ y)) ∧
  (InOpenDiscOrAnnulus c a → Le (z - ι a) (H.u a) x (H.u a y)) ∧
  ∀ b, InOpenDiscOrAnnulus c b → b ∉ badLocus → Le (z - ι a) (H.u b) x 1

lemma isGrowthFunction_mono (a : K) (badLocus goodLocus : Set K) (hb : badLocus ⊆ goodLocus) (y : F) (h : Good H a badLocus y) :
    Good H a goodLocus y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  exact ⟨x, h1, h2, h3, fun b hb1 hb2 => h4 b hb1 (fun h' => hb2 (hb h'))⟩

lemma isGrowthFunction_mul (a : K) (badLocus : Set K) (y y' : F) (h : Good H a badLocus y) (h' : Good H a badLocus y') :
    Good H a badLocus (y * y') := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  obtain ⟨x', hFirst, h2', hTLe, hFour2⟩ := h'
  refine ⟨tripleMul (z - ι a) x x', by rw [val_tripleMul, h1, hFirst], fun ρ hρ => ?_, fun ha => ?_,
    fun b hb hb' => ?_⟩
  · rw [map_mul]; exact tripleMul_le_mul _ (disc_two_le_one H a ρ) _ _ _ _ (h2 ρ hρ) (h2' ρ hρ)
  · rw [map_mul]; exact tripleMul_le_mul _ (point_two_le_one H a ha) _ _ _ _ (h3 ha) (hTLe ha)
  · rw [← one_mul (1 : Γ)]; exact tripleMul_le_mul _ (point_two_le_one H b hb) _ _ _ _ (h4 b hb hb') (hFour2 b hb hb')

lemma isGrowthFunction_sq (a : K) (badLocus : Set K) (h : F) (hh : ∀ b, InOpenDiscOrAnnulus c b → b ∉ badLocus → H.u b h ≤ 1) :
    Good H a badLocus (h ^ 2) := by
  refine ⟨squareTriple h, val_square_triple _ _, fun ρ _ => square_triple_le _ _ _, fun _ => square_triple_le _ _ _,
    fun b hb hb' => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [squareTriple]; rw [map_pow]; exact pow_le_one' (hh b hb hb') 2
  · simp [squareTriple]
  · simp [squareTriple]

lemma isGrowthFunction_const (a s : K) : Good H a ∅ (ι s) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  have : ι s = (ι r) ^ 2 := by rw [← map_pow, hr]
  rw [this]; exact isGrowthFunction_sq H a ∅ (ι r) (fun b hb _ => point_const_le_one H b hb r)

lemma isGrowthFunction_one (a : K) (badLocus : Set K) : Good H a badLocus 1 := by
  have := isGrowthFunction_sq H a badLocus 1 (fun b _ _ => by rw [map_one])
  rwa [one_pow] at this

lemma controlled_decomp_z_sub_const (a r : K) : Good H a ∅ (z - ι r) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a - r) two_pos
  refine ⟨⟨ι s, 1, 0⟩, ?_, ?_, ?_, ?_⟩
  · simp only [val]; rw [← map_pow, hs, map_sub]; ring
  · intro ρ hρ
    obtain ⟨h1, h2⟩ := disc_z_sub_const_lower_bounds H a ρ r hρ
    refine ⟨?_, ?_, ?_⟩
    · show H.v a ρ ((ι s) ^ 2) ≤ _
      rw [← map_pow, hs]; exact h1
    · show H.v a ρ ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one, disc_z_sub_center_eq_radius H a ρ hρ]; exact h2
    · show H.v a ρ 0 ≤ _
      rw [map_zero]; exact zero_le
  · intro ha
    by_cases hra : r = a
    · subst hra
      refine ⟨?_, ?_, ?_⟩
      · show H.u r ((ι s) ^ 2) ≤ _
        rw [← map_pow, hs, sub_self, map_zero, map_zero]; exact zero_le
      · show H.u r ((z - ι r) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]
      · show H.u r 0 ≤ _
        rw [map_zero]; exact zero_le
    · rw [point_z_sub_const_eq_one_of_ne H a ha r hra]
      refine ⟨?_, ?_, ?_⟩
      · show H.u a ((ι s) ^ 2) ≤ _
        rw [← map_pow]; exact point_const_le_one H a ha _
      · show H.u a ((z - ι a) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]; exact (point_z_sub_center_lt_one H a ha).le
      · show H.u a 0 ≤ _
        rw [map_zero]; exact zero_le
  · intro b hb _
    refine ⟨?_, ?_, ?_⟩
    · show H.u b ((ι s) ^ 2) ≤ _
      rw [← map_pow]; exact point_const_le_one H b hb _
    · show H.u b ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one]; exact (H.u b).map_sub_le (point_z_le_one H b hb) (point_const_le_one H b hb a)
    · show H.u b 0 ≤ _
      rw [map_zero]; exact zero_le

lemma isGrowthFunction_inv_sub (a r : K) (hz : z - ι r ≠ 0) : Good H a {r} (z - ι r)⁻¹ := by
  have := isGrowthFunction_mul H a {r} _ _ (isGrowthFunction_mono H a ∅ {r} (Set.empty_subset _) _ (controlled_decomp_z_sub_const H a r))
    (isGrowthFunction_sq H a {r} (z - ι r)⁻¹ (fun b hb hSumBound => by
      rw [map_inv₀, point_z_sub_const_eq_one_of_ne H b hb r (fun h => hSumBound (by rw [h]; rfl)), inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hz, one_mul] at this

lemma isGrowthFunction_multiset_prod (a : K) (badLocus : Set K) (m : Multiset F) (hm : ∀ y ∈ m, Good H a badLocus y) :
    Good H a badLocus m.prod :=
  Multiset.prod_induction _ m (fun y y' h h' => isGrowthFunction_mul H a badLocus y y' h h') (isGrowthFunction_one H a badLocus) hm

lemma aeval_eq_leading_coeff_mul_roots2 (P : Polynomial K) : Polynomial.aeval z P =
    ι P.leadingCoeff * (P.roots.map (fun r => z - ι r)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

lemma isGrowthFunction_aeval (a : K) (P : Polynomial K) : Good H a ∅ (Polynomial.aeval z P) := by
  rw [aeval_eq_leading_coeff_mul_roots2]
  refine isGrowthFunction_mul H a ∅ _ _ (isGrowthFunction_const H a _) (isGrowthFunction_multiset_prod H a ∅ _ fun y hy => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hy
  exact controlled_decomp_z_sub_const H a r

lemma controlled_decomp_inv_aeval (a : K) (Q : Polynomial K) (hz : ∀ r, z - ι r ≠ 0) :
    Good H a {r | r ∈ Q.roots} (Polynomial.aeval z Q)⁻¹ := by
  rw [aeval_eq_leading_coeff_mul_roots2, mul_inv, ← map_inv₀, ← Multiset.prod_map_inv]
  refine isGrowthFunction_mul H a _ _ _ (isGrowthFunction_mono H a ∅ _ (Set.empty_subset _) _ (isGrowthFunction_const H a _))
    (isGrowthFunction_multiset_prod H a _ _ fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact isGrowthFunction_mono H a {r} _ (by simpa using hr) _ (isGrowthFunction_inv_sub H a r (hz r))

section
variable {w : Valuation F Γ}

lemma mul_sub_mul_lt_one {a b a' b' : F} (ha : w a ≤ 1) (hb' : w b' ≤ 1) (h1 : w (a - a') < 1)
    (h2 : w (b - b') < 1) : w (a * b - a' * b') < 1 := by
  have : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left ha _) (by rw [one_mul]; exact h2)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left hb' _) (by rw [one_mul]; exact h1)

lemma valuation_pow_sub_pow_lt_one3 {a b : F} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) < 1) (n : ℕ) :
    w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, map_zero]; exact zero_lt_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_sub_mul_lt_one (by rw [map_pow]; exact pow_le_one' ha n) hb ih h

lemma monomial_sub_monomial_lt_one (X Y : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hY : ∀ i, w (Y i) ≤ 1)
    (h : ∀ i, w (X i - Y i) < 1) (e : Fin 3 → ℕ) :
    w (∏ i, X i ^ e i - ∏ i, Y i ^ e i) < 1 := by
  simp only [Fin.prod_univ_three]
  have p1 : ∀ i, w (X i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hX i) _
  have p2 : ∀ i, w (Y i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hY i) _
  have d : ∀ i, w (X i ^ e i - Y i ^ e i) < 1 := fun i => valuation_pow_sub_pow_lt_one3 (hX i) (hY i) (h i) _
  refine mul_sub_mul_lt_one (by rw [map_mul]; exact mul_le_one' (p1 0) (p1 1)) (p2 2) ?_ (d 2)
  exact mul_sub_mul_lt_one (p1 0) (p2 1) (d 0) (d 1)

lemma valuation_sum_monomials_sub_lt_one {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (y : Fin 3 → K) (hX : ∀ i, w (X i) ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : ∀ i, w (X i - ι (y i)) < 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i - ι (∑ j ∈ s, cf j * ∏ i, y i ^ e j i)) < 1 := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply w.map_sum_lt' zero_lt_one
  intro j _
  rw [map_mul, map_prod, ← mul_sub, map_mul]
  simp only [map_pow]
  refine lt_of_le_of_lt (mul_le_mul_left (hw _ (hc j)) _) ?_
  rw [one_mul]
  exact monomial_sub_monomial_lt_one X (fun i => ι (y i)) hX (fun i => hw _ (hy i)) h (e j)

lemma valuation_sum_monomials_le_one {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i) ≤ 1 := by
  apply w.map_sum_le
  intro j _
  rw [map_mul, map_prod]
  exact mul_le_one' (hw _ (hc j)) (Finset.prod_le_one fun i _ => by
    rw [map_pow]; exact pow_le_one' (hX i) _)
end

lemma norm_monomial_sum_lt_one {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (y : Fin 3 → K) (hy : ∀ i, ‖y i‖ < 1) (hs : ∀ j ∈ s, ‖cf j‖ < 1 ∨ e j ≠ 0) :
    ‖∑ j ∈ s, cf j * ∏ i, y i ^ e j i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hNonzero
  · simp
  obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hNonzero
    (fun j => cf j * ∏ i, y i ^ e j i)
  refine lt_of_le_of_lt hle ?_
  rw [norm_mul, norm_prod]
  simp only [norm_pow]
  have hLeOne2 : ∀ t : Finset (Fin 3), ∏ i ∈ t, ‖y i‖ ^ e j i ≤ 1 := fun t =>
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_one₀ (norm_nonneg _) (hy i).le)
  have hnn : ∀ t : Finset (Fin 3), 0 ≤ ∏ i ∈ t, ‖y i‖ ^ e j i := fun t =>
    Finset.prod_nonneg (fun i _ => pow_nonneg (norm_nonneg _) _)
  rcases hs j hj with h | h
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (hLeOne2 _)
  · obtain ⟨i0, hiBound3⟩ := Function.ne_iff.mp h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    refine mul_lt_one_of_nonneg_of_lt_one_right (hc j)
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hnn _)) ?_
    exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_lt_one₀ (norm_nonneg _) (hy i0) hiBound3) (hLeOne2 _)

lemma mv_aeval_eq_support_sum (X : Fin 3 → F) (B : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X B = ∑ d ∈ B.support, ι (B.coeff d) * ∏ i, X i ^ d i := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']

def IsRelevantValuation (a : K) (w : Valuation F Γ) : Prop :=
  (∃ ρ, AdmissibleRadius c a ρ ∧ w = H.v a ρ) ∨ (∃ b, InOpenDiscOrAnnulus c b ∧ w = H.u b)

lemma valuation_const_le_one6 (a : K) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) (s : K) (hs : ‖s‖ ≤ 1) :
    w (ι s) ≤ 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact disc_const_le_one H a ρ s hs
  · exact point_const_le_one H b hb s

lemma boundary_const_eq_one (a : K) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) (s : K) (hs : ‖s‖ = 1) :
    w (ι s) = 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact disc_const_eq_one H a ρ s hs
  · exact point_const_eq_one H b hb s (by rintro rfl; simp at hs)

lemma boundary_two_le_one (a : K) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) : w 2 ≤ 1 := by
  have := valuation_const_le_one6 H a hw 2 norm_two_le_one
  rwa [map_ofNat] at this

lemma norm_center_lt_one_of_admissible {a ρ : K} (hA : AdmissibleRadius c a ρ) : ‖a‖ < 1 := by
  rcases hA.1 with h | rfl
  · exact h.1
  · simp

lemma disc_z_lt_one (a ρ : K) (hA : AdmissibleRadius c a ρ) : H.v a ρ z < 1 := by
  have := (H.v a ρ).map_add_lt (show H.v a ρ (z - ι a) < 1 by
      rw [disc_z_sub_center_eq_radius H a ρ hA]; exact disc_const_lt_one H a ρ ρ hA.2.2.1)
    (disc_const_lt_one H a ρ a (norm_center_lt_one_of_admissible hA))
  rwa [sub_add_cancel] at this

lemma disc_c_div_z_lt_one (a ρ : K) (hA : AdmissibleRadius c a ρ) : H.v a ρ (ι c / z) < 1 := by
  obtain ⟨l1, routing_lower_bound⟩ := disc_z_sub_const_lower_bounds H a ρ 0 hA
  simp only [sub_zero, map_zero] at l1 routing_lower_bound
  have hc : H.v a ρ (ι c) < H.v a ρ z := by
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · have h3 := hA.2.2.2
      rw [max_eq_right h] at h3
      exact lt_of_lt_of_le (disc_const_lt_of_norm_lt H a ρ c ρ h3) routing_lower_bound
    · have h3 := hA.2.2.2
      rw [max_eq_left h] at h3
      exact lt_of_lt_of_le (disc_const_lt_of_norm_lt H a ρ c a h3) l1
  have hz : H.v a ρ z ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
  rw [map_div₀]
  apply lt_of_not_ge
  intro h1
  have := mul_le_mul_left h1 (H.v a ρ z)
  rw [one_mul, div_mul_cancel₀ _ hz] at this
  exact absurd hc (not_lt.mpr this)


lemma tripleLe_mono (t : F) (w : Valuation F Γ) (x : FormTriple F) (m m' : Γ) (h : Le t w x m) (hm : m ≤ m') :
    Le t w x m' := ⟨h.1.trans hm, h.2.1.trans hm, h.2.2.trans hm⟩

def chosenSqrt (s : K) : K := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose

lemma chosen_sqrt_sq (s : K) : chosenSqrt s ^ 2 = s := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose_spec

lemma norm_chosen_sqrt_le_one (s : K) (hs : ‖s‖ ≤ 1) : ‖chosenSqrt s‖ ≤ 1 := by
  have : ‖chosenSqrt s‖ ^ 2 ≤ 1 := by rw [← norm_pow, chosen_sqrt_sq]; exact hs
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

def HasBoundedDecomposition (a : K) (y : F) : Prop :=
  ∃ x : FormTriple F, val (z - ι a) x = y ∧ ∀ w, IsRelevantValuation H a w → Le (z - ι a) w x 1

lemma bounded_decomp_mul (a : K) {y y' : F} (h : HasBoundedDecomposition H a y) (h' : HasBoundedDecomposition H a y') :
    HasBoundedDecomposition H a (y * y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', hFirst, h2'⟩ := h'
  refine ⟨tripleMul _ x x', by rw [val_tripleMul, h1, hFirst], fun w hw => ?_⟩
  rw [← one_mul (1 : Γ)]; exact tripleMul_le_mul _ (boundary_two_le_one H a hw) _ _ _ _ (h2 w hw) (h2' w hw)

lemma bounded_decomp_add (a : K) {y y' : F} (h : HasBoundedDecomposition H a y) (h' : HasBoundedDecomposition H a y') :
    HasBoundedDecomposition H a (y + y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', hFirst, h2'⟩ := h'
  exact ⟨tripleAdd _ x x', by rw [val_tripleAdd, h1, hFirst], fun w hw =>
    tripleAdd_le _ (boundary_two_le_one H a hw) _ _ _ (h2 w hw) (h2' w hw)⟩

lemma bounded_decomp_sq (a : K) (h : F) (hh : ∀ w, IsRelevantValuation H a w → w h ≤ 1) : HasBoundedDecomposition H a (h ^ 2) :=
  ⟨squareTriple h, val_square_triple _ _, fun w hw => tripleLe_mono _ _ _ _ _ (square_triple_le _ _ _)
    (by rw [map_pow]; exact pow_le_one' (hh w hw) 2)⟩

lemma bounded_decomp_zero (a : K) : HasBoundedDecomposition H a 0 := by
  have := bounded_decomp_sq H a 0 (fun w _ => by rw [map_zero]; exact zero_le)
  rwa [sq, mul_zero] at this

lemma bounded_decomp_one (a : K) : HasBoundedDecomposition H a 1 := by
  have := bounded_decomp_sq H a 1 (fun w _ => by rw [map_one])
  rwa [one_pow] at this

lemma bounded_decomp_const (a s : K) (hs : ‖s‖ ≤ 1) : HasBoundedDecomposition H a (ι s) := by
  have := bounded_decomp_sq H a (ι (chosenSqrt s)) (fun w hw => valuation_const_le_one6 H a hw _ (norm_chosen_sqrt_le_one s hs))
  rwa [← map_pow, chosen_sqrt_sq] at this

lemma bounded_decomp_sum (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, HasBoundedDecomposition H a (f j)) :
    HasBoundedDecomposition H a (∑ j ∈ s, f j) :=
  Finset.sum_induction f (HasBoundedDecomposition H a) (fun _ _ => bounded_decomp_add H a) (bounded_decomp_zero H a) h

lemma bounded_decomp_prod (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, HasBoundedDecomposition H a (f j)) :
    HasBoundedDecomposition H a (∏ j ∈ s, f j) :=
  Finset.prod_induction f (HasBoundedDecomposition H a) (fun _ _ => bounded_decomp_mul H a) (bounded_decomp_one H a) h

lemma bounded_decomp_pow (a : K) {y : F} (h : HasBoundedDecomposition H a y) (n : ℕ) : HasBoundedDecomposition H a (y ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact bounded_decomp_one H a
  | succ n ih => rw [pow_succ]; exact bounded_decomp_mul H a ih h

lemma bounded_decomp_inv_of_unit (a : K) {y : F} (h : HasBoundedDecomposition H a y) (h1 : ∀ w,
    IsRelevantValuation H a w → w y = 1) : HasBoundedDecomposition H a y⁻¹ := by
  by_cases hy : y = 0
  · rw [hy, inv_zero]; exact bounded_decomp_zero H a
  have := bounded_decomp_mul H a h (bounded_decomp_sq H a y⁻¹ (fun w hw => by rw [map_inv₀, h1 w hw, inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hy, one_mul] at this

def sqrtTriple (a : K) : FormTriple F := ⟨ι (chosenSqrt a), 1, 0⟩

lemma val_coordinate_triple (a : K) : val (z - ι a) (sqrtTriple a) = z := by
  simp only [val, sqrtTriple]; rw [← map_pow, chosen_sqrt_sq]; ring

lemma boundary_z_sub_center_le_one (a : K) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) : w (z - ι a) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [disc_z_sub_center_eq_radius H a ρ hρ]; exact disc_const_le_one H a ρ ρ hρ.2.2.1.le
  · exact (H.u b).map_sub_le (point_z_le_one H b hb) (point_const_le_one H b hb a)

lemma bounded_decomp_z (a : K) (ha : ‖a‖ ≤ 1) : HasBoundedDecomposition H a z :=
  ⟨sqrtTriple a, val_coordinate_triple a, fun w hw =>
    ⟨by rw [map_pow]; exact pow_le_one' (valuation_const_le_one6 H a hw _ (norm_chosen_sqrt_le_one a ha)) 2,
    by simp only [sqrtTriple]; rw [one_pow, mul_one]; exact boundary_z_sub_center_le_one H a hw, by simp [sqrtTriple]⟩⟩

lemma coordinate_triple_le_val_z (a : K) (hc : c ≠ 0) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) :
    Le (z - ι a) w (sqrtTriple a) (w z) := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨l1, routing_lower_bound⟩ := disc_z_sub_const_lower_bounds H a ρ 0 hρ
    simp only [sub_zero, map_zero] at l1 routing_lower_bound
    refine ⟨by simp only [sqrtTriple]; rw [← map_pow, chosen_sqrt_sq]; exact l1, ?_, by simp [sqrtTriple]⟩
    simp only [sqrtTriple]; rw [one_pow, mul_one, disc_z_sub_center_eq_radius H a ρ hρ]; exact routing_lower_bound
  · have hNonneg6 : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have hLt : H.u b z = 1 := by simpa using point_z_sub_const_eq_one_of_ne H b hb 0 hNonneg6.symm
    rw [hLt]
    refine ⟨by simp only [sqrtTriple]; rw [map_pow]; exact pow_le_one' (point_const_le_one H b hb _) 2, ?_, by simp [sqrtTriple]⟩
    simp only [sqrtTriple]; rw [one_pow, mul_one]; exact (H.u b).map_sub_le (point_z_le_one H b hb) (point_const_le_one H b hb a)

lemma boundary_c_div_z_le_one (a : K) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) : w (ι c / z) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · exact (disc_c_div_z_lt_one H a ρ hρ).le
  · by_cases hc : c = 0
    · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
      rw [e0, map_zero]; exact zero_le
    have hNonneg6 : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have hLt : H.u b z = 1 := by simpa using point_z_sub_const_eq_one_of_ne H b hb 0 hNonneg6.symm
    rw [map_div₀, hLt, div_one]; exact point_const_le_one H b hb c

lemma bounded_decomp_c_div_z (a : K) (hz : z ≠ 0) : HasBoundedDecomposition H a (ι c / z) := by
  by_cases hc : c = 0
  · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
    rw [e0]; exact bounded_decomp_zero H a
  have e : ι c / z = z * (ι (chosenSqrt c) / z) ^ 2 := by
    rw [div_pow, ← map_pow, chosen_sqrt_sq]; field_simp
  refine ⟨tripleMul _ (sqrtTriple a) (squareTriple (ι (chosenSqrt c) / z)), by rw [val_tripleMul,
      val_coordinate_triple, val_square_triple, ← e], fun w hw => ?_⟩
  refine tripleLe_mono _ _ _ _ _ (tripleMul_le_mul _ (boundary_two_le_one H a hw) _ _ _ _
      (coordinate_triple_le_val_z H a hc hw) (square_triple_le _ _ _)) ?_
  rw [← map_mul, ← e]; exact boundary_c_div_z_le_one H a hw

def e2 (m : Fin 3 →₀ ℕ) : Fin 3 → ℕ := ![m 0, m 1, 2 * (m 2 / 2)]

def oddPartQuotientEval (Ψ : MvPolynomial (Fin 3) K) (X : Fin 3 → F) : F :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), ι (Ψ.coeff m) * ∏ i, X i ^ e2 m i

def oddPartQuotientEvalBase (Ψ : MvPolynomial (Fin 3) K) (y : Fin 3 → K) : K :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), Ψ.coeff m * ∏ i, y i ^ e2 m i


variable {η : F} (hf : H.IsAdapted3 η)
include hf

lemma exists_small_coordinate_approx (a : K) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) : ∃ y : Fin 3 → K, (∀ i, ‖y i‖ < 1) ∧
    ∀ i, w (![z, ι c / z, η] i - ι (y i)) < 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · refine ⟨fun _ => 0, fun _ => by simp, fun i => ?_⟩
    fin_cases i
    · simpa using disc_z_lt_one H a ρ hρ
    · simpa using disc_c_div_z_lt_one H a ρ hρ
    · simpa using hf.small a ρ hρ
  · obtain ⟨s, hs, hEtaPowBound⟩ := hf.value b hb
    by_cases hc : c = 0
    · refine ⟨![b, 0, s], fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · simpa using hb.1
        · simp
        · simpa using hs
      · fin_cases i
        · simpa using point_z_sub_center_lt_one H b hb
        · simp [hc]
        · simpa using hEtaPowBound
    have hcb : ‖c‖ < ‖b‖ := hb.2.resolve_left hc
    have hNonneg6 : b ≠ 0 := by rintro rfl; simp at hcb; exact absurd hcb (not_lt.mpr (norm_nonneg c))
    have hLt : H.u b z = 1 := by simpa using point_z_sub_const_eq_one_of_ne H b hb 0 hNonneg6.symm
    have hZero : z ≠ 0 := by
      intro h
      have h2 : H.u b z = 0 := (Valuation.zero_iff _).mpr h
      rw [hLt] at h2; exact one_ne_zero h2
    refine ⟨![b, c / b, s], fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · simpa using hb.1
      · show ‖c / b‖ < 1
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hNonneg6)]; exact hcb
      · simpa using hs
    · fin_cases i
      · simpa using point_z_sub_center_lt_one H b hb
      · show H.u b (ι c / z - ι (c / b)) < 1
        have e : ι c / z - ι (c / b) = -(ι (c / b)) * (z - ι b) / z := by
          have : (ι b) ≠ 0 := (map_ne_zero _).mpr hNonneg6
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, Valuation.map_neg, hLt, div_one,
          point_const_eq_one H b hb _ (div_ne_zero hc hNonneg6), one_mul]
        exact point_z_sub_center_lt_one H b hb
      · simpa using hEtaPowBound

lemma boundary_coordinate_le_one (a : K) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) (i : Fin 3) :
    w (![z, ι c / z, η] i) ≤ 1 := by
  obtain ⟨y, hy, h⟩ := exists_small_coordinate_approx H hf a hw
  have := w.map_add_le (h i).le (valuation_const_le_one6 H a hw (y i) (hy i).le)
  rwa [sub_add_cancel] at this


lemma boundary_mv_aeval_le_one (a : K) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : w (MvPolynomial.aeval ![z, ι c / z, η] B) ≤ 1 := by
  rw [mv_aeval_eq_support_sum]
  exact valuation_sum_monomials_le_one B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ (boundary_coordinate_le_one H hf a hw)
    (valuation_const_le_one6 H a hw)

lemma boundary_mv_aeval_eq_one (a : K) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (h0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval ![z, ι c / z, η] B) = 1 := by
  obtain ⟨y, hy, hres⟩ := exists_small_coordinate_approx H hf a hw
  have hd := valuation_sum_monomials_sub_lt_one B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ y (boundary_coordinate_le_one H hf a hw)
    (fun i => (hy i).le) hres (valuation_const_le_one6 H a hw)
  set S := ∑ d ∈ B.support, B.coeff d * ∏ i, y i ^ d i with hS
  have hZeroMem3 : (0 : Fin 3 →₀ ℕ) ∈ B.support := MvPolynomial.mem_support_iff.mpr (by
    intro h; rw [h, norm_zero] at h0; exact zero_ne_one h0)
  have hn : ‖S‖ = 1 := by
    rw [hS, Finset.sum_eq_add_sum_sdiff_singleton_of_mem hZeroMem3]
    have hr := norm_monomial_sum_lt_one (B.support \ {0}) (fun d => B.coeff d) hB (fun d => ⇑d) y hy (fun d hd => by
      right; rw [Ne, Finsupp.coe_eq_zero]
      exact (Finset.mem_sdiff.mp hd).2 ∘ Finset.mem_singleton.mpr)
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact hr.ne'), h0]
    exact max_eq_left hr.le
  rw [← mv_aeval_eq_support_sum] at hd
  have := (w).map_add_eq_of_lt_right (x := MvPolynomial.aeval ![z, ι c / z, η] B - ι S)
    (y := ι S) (by rw [boundary_const_eq_one H a hw S hn]; exact hd)
  rwa [sub_add_cancel, boundary_const_eq_one H a hw S hn] at this

omit hf in
lemma coordinate_monomial_eq (e : Fin 3 → ℕ) :
    ∏ i, ![z, ι c / z, η] i ^ e i = z ^ e 0 * (ι c / z) ^ e 1 * η ^ e 2 := by
  simp [Fin.prod_univ_three]

omit hf in
lemma mv_aeval_split_eta_parity (Φ : MvPolynomial (Fin 3) K) : MvPolynomial.aeval ![z, ι c / z, η] Φ =
    (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
    η * ∑ m ∈ Φ.support.filter (fun m => m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i := by
  rw [mv_aeval_eq_support_sum, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 2 % 2 = 1),
    add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k := ⟨m 2 / 2, by omega⟩
    rw [coordinate_monomial_eq, coordinate_monomial_eq]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, Nat.mul_div_cancel_left k two_pos]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k + 1 := ⟨m 2 / 2, by omega⟩
    have hkBound6 : (2 * k + 1) / 2 = k := by omega
    rw [coordinate_monomial_eq, coordinate_monomial_eq]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, hkBound6]
    ring

omit hf in
lemma exists_admissible_extension (a : K) (ha : InOpenDiscOrAnnulus c a ∨ a = 0) (hc1 : ‖c‖ < 1) : ∃ ρ, AdmissibleRadius c a ρ := by
  by_cases hc : c = 0
  · obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
    exact ⟨x, ha, norm_pos_iff.mp hx0, hx1, by rw [hc, norm_zero]; exact lt_max_of_lt_right hx0⟩
  have hr0 : chosenSqrt c ≠ 0 := by intro h; apply hc; rw [← chosen_sqrt_sq c, h]; ring
  have hn : ‖chosenSqrt c‖ ^ 2 = ‖c‖ := by rw [← norm_pow, chosen_sqrt_sq]
  have hpos : 0 < ‖chosenSqrt c‖ := norm_pos_iff.mpr hr0
  have hlt : ‖chosenSqrt c‖ < 1 := by
    by_contra h; nlinarith [not_lt.mp h]
  refine ⟨chosenSqrt c, ha, hr0, hlt, lt_max_of_lt_right ?_⟩
  rw [← hn]; nlinarith

variable {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (he : IsIntegralAnnulusPresentation z c η Φ)
include he

lemma bounded_decomp_even_eta_term (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (m : Fin 3 →₀ ℕ) :
    HasBoundedDecomposition H a (ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) := by
  rw [coordinate_monomial_eq]
  simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  rw [pow_mul']
  refine bounded_decomp_mul H a (bounded_decomp_const H a _ (he.int m)) (bounded_decomp_mul H a (bounded_decomp_mul H a
    (bounded_decomp_pow H a (bounded_decomp_z H a ha) _) (bounded_decomp_pow H a (bounded_decomp_c_div_z H a hz) _))
        (bounded_decomp_sq H a _ fun w hw => ?_))
  rw [map_pow]; exact pow_le_one' (by simpa using boundary_coordinate_le_one H hf a hw 2) _

lemma boundary_one_sub_odd_part_eq_one (a : K) {w : Valuation F Γ} (hw : IsRelevantValuation H a w) :
    w ((1 : F) - oddPartQuotientEval (p := p) (F := F) Φ (![z, ι c / z, η] : Fin 3 → F)) = 1 := by
  obtain ⟨y, hy, hres⟩ := exists_small_coordinate_approx H hf a hw
  have hdNonneg := valuation_sum_monomials_sub_lt_one (p := p) (Φ.support.filter (fun m => m 2 % 2 = 1)) (fun m => Φ.coeff m)
    he.int e2 _ y (boundary_coordinate_le_one H hf a hw) (fun i => (hy i).le) hres (valuation_const_le_one6 H a hw)
  have hd : w (oddPartQuotientEval (p := p) (F := F) Φ ![z, ι c / z, η] - ι (oddPartQuotientEvalBase (p := p) Φ y)) < 1 := hdNonneg
  have hS1 : ‖oddPartQuotientEvalBase (p := p) Φ y‖ < 1 := norm_monomial_sum_lt_one _ (fun m => Φ.coeff m) he.int e2 y hy (fun m hm => by
    by_cases he0 : e2 m = 0
    · left
      have h2 := (Finset.mem_filter.mp hm).2
      have c0 := congrFun he0 0
      have c1 := congrFun he0 1
      have c2 := congrFun he0 2
      simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at c0 c1 c2
      have hm1 : m = Finsupp.single 2 1 := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hm1]; exact he.one
    · exact Or.inr he0)
  have hOneMem2 : ‖1 - oddPartQuotientEvalBase (p := p) Φ y‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
      rw [norm_one, norm_neg]; exact hS1.ne'), norm_one, norm_neg]
    exact max_eq_left hS1.le
  have e : (1 : F) - oddPartQuotientEval (p := p) (F := F) Φ ![z, ι c / z, η] =
      ι (1 - oddPartQuotientEvalBase (p := p) Φ y) +
        -(oddPartQuotientEval (p := p) (F := F) Φ ![z, ι c / z, η] - ι (oddPartQuotientEvalBase (p := p) Φ y)) := by
    rw [map_sub, map_one]; ring
  rw [e, w.map_add_eq_of_lt_left, boundary_const_eq_one H a hw _ hOneMem2]
  rw [Valuation.map_neg, boundary_const_eq_one H a hw _ hOneMem2]; exact hd

lemma bounded_decomp_eta (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, IsRelevantValuation H a w) : HasBoundedDecomposition H a η := by
  have hsplit : MvPolynomial.aeval ![z, ι c / z, η] Φ =
      (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
      η * oddPartQuotientEval (p := p) (F := F) Φ ![z, ι c / z, η] := mv_aeval_split_eta_parity Φ
  have h1 : ∀ w, IsRelevantValuation H a w → w (1 - oddPartQuotientEval (p := p) (F := F) Φ ![z, ι c / z, η]) = 1 :=
    fun w hw => boundary_one_sub_odd_part_eq_one H hf he a hw
  have hNonzero : (1 : F) - oddPartQuotientEval (p := p) (F := F) Φ ![z, ι c / z, η] ≠ 0 := by
    obtain ⟨w, hw⟩ := hex
    intro h0; have := h1 w hw; rw [h0, map_zero] at this; exact zero_ne_one this
  have hodd : HasBoundedDecomposition H a (oddPartQuotientEval (p := p) (F := F) Φ ![z, ι c / z, η]) :=
    bounded_decomp_sum H a _ _ fun m _ => bounded_decomp_even_eta_term H hf he a ha hz m
  have heq : η = (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) *
      (1 - oddPartQuotientEval (p := p) (F := F) Φ ![z, ι c / z, η])⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hNonzero]
    linear_combination he.root.trans hsplit
  rw [heq]
  refine bounded_decomp_mul H a (bounded_decomp_sum H a _ _ fun m _ => bounded_decomp_even_eta_term H hf he a ha hz m)
      (bounded_decomp_inv_of_unit H a ?_ h1)
  have e : (1 : F) - oddPartQuotientEval (p := p) (F := F) Φ ![z, ι c / z, η] =
      1 + ι (-1) * oddPartQuotientEval (p := p) (F := F) Φ ![z, ι c / z, η] := by
    rw [map_neg, map_one]; ring
  rw [e]
  exact bounded_decomp_add H a (bounded_decomp_one H a) (bounded_decomp_mul H a (bounded_decomp_const H a _ (by simp)) hodd)

lemma bounded_decomp_coordinate (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, IsRelevantValuation H a w) (i : Fin 3) :
    HasBoundedDecomposition H a (![z, ι c / z, η] i) := by
  fin_cases i
  · exact bounded_decomp_z H a ha
  · exact bounded_decomp_c_div_z H a hz
  · exact bounded_decomp_eta H hf he a ha hz hex

lemma bounded_decomp_mv_aeval (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, IsRelevantValuation H a w)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    HasBoundedDecomposition H a (MvPolynomial.aeval ![z, ι c / z, η] A) := by
  rw [mv_aeval_eq_support_sum]
  exact bounded_decomp_sum H a _ _ fun d _ => bounded_decomp_mul H a (bounded_decomp_const H a _ (hA d))
    (bounded_decomp_prod H a _ _ fun i _ => bounded_decomp_pow H a (bounded_decomp_coordinate H hf he a ha hz hex i) _)

lemma bounded_decomp_and_le_of_mem (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, IsRelevantValuation H a w) (g : F)
    (hg : g ∈ compare_of_coordinate_dependence z c η) : HasBoundedDecomposition H a g ∧ ∀ w, IsRelevantValuation H a w → w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  constructor
  · rw [div_eq_mul_inv]
    exact bounded_decomp_mul H a (bounded_decomp_mv_aeval H hf he a ha hz hex A hA) (bounded_decomp_inv_of_unit H a
      (bounded_decomp_mv_aeval H hf he a ha hz hex B hB) (fun w hw => boundary_mv_aeval_eq_one H hf a hw B hB hB0))
  · intro w hw
    rw [map_div₀, boundary_mv_aeval_eq_one H hf a hw B hB hB0, div_one]
    exact boundary_mv_aeval_le_one H hf a hw A hA

lemma valuation_eq_one_of_unit3 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, IsRelevantValuation H a w) (g : F)
    (hg : g ∈ compare_of_coordinate_dependence z c η) (hg' : g⁻¹ ∈ compare_of_coordinate_dependence z c η) (hg0 :
        g ≠ 0) : ∀ w, IsRelevantValuation H a w → w g = 1 := by
  intro w hw
  have a1 := (bounded_decomp_and_le_of_mem H hf he a ha hz hex g hg).2 w hw
  have a2 := (bounded_decomp_and_le_of_mem H hf he a ha hz hex g⁻¹ hg').2 w hw
  rw [map_inv₀] at a2
  have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  apply le_antisymm a1
  by_contra hlt
  have := mul_lt_one_of_lt_of_le (not_le.mp hlt) a2
  rw [mul_inv_cancel₀ hw0] at this
  exact lt_irrefl _ this

lemma controlled_decomp_of_unit_mem (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, IsRelevantValuation H a w) (g : F)
    (hg : g ∈ compare_of_coordinate_dependence z c η) (hg' : g⁻¹ ∈ compare_of_coordinate_dependence z c η) (hg0 :
        g ≠ 0) : Good H a ∅ g := by
  obtain ⟨x, hx1, hx2⟩ := (bounded_decomp_and_le_of_mem H hf he a ha hz hex g hg).1
  have h1 := valuation_eq_one_of_unit3 H hf he a ha hz hex g hg hg' hg0
  refine ⟨x, hx1, fun ρ hρ => ?_, fun hBounds2 => ?_, fun b hb _ => hx2 _ (Or.inr ⟨b, hb, rfl⟩)⟩
  · have hw : IsRelevantValuation H a (H.v a ρ) := Or.inl ⟨ρ, hρ, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw
  · have hw : IsRelevantValuation H a (H.u a) := Or.inr ⟨a, hBounds2, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw

omit hf he in
lemma point_aeval_eq_one_of_not_root (b : K) (hb : InOpenDiscOrAnnulus c b) (P : Polynomial K) (hP : P ≠ 0) (hbData : b ∉ P.roots) :
    H.u b (Polynomial.aeval z P) = 1 := by
  rw [aeval_eq_leading_coeff_mul_roots2, map_mul, point_const_eq_one H b hb _ (Polynomial.leadingCoeff_ne_zero.mpr hP), one_mul,
    map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact point_z_sub_const_eq_one_of_ne H b hb r (fun h => hbData (h ▸ hr))

omit hf he in
lemma point_aeval_lt_one_of_root (b : K) (hb : InOpenDiscOrAnnulus c b) (Q : Polynomial K) (hqAux5 : b ∈ Q.roots) :
    H.u b (Polynomial.aeval z Q) < 1 := by
  rw [aeval_eq_leading_coeff_mul_roots2]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hqAux5
  rw [hs, Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul]
  have h2 : H.u b (s.map fun r => z - ι r).prod ≤ 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_induction (· ≤ 1) _ (fun x y hx hy => mul_le_one' hx hy) le_rfl ?_
    intro x hx
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
    show H.u b (z - ι r) ≤ 1
    exact (H.u b).map_sub_le (point_z_le_one H b hb) (point_const_le_one H b hb r)
  exact lt_of_le_of_lt (mul_le_mul' (point_const_le_one H b hb _) (mul_le_mul' le_rfl h2))
    (by rw [one_mul, mul_one]; exact point_z_sub_center_lt_one H b hb)

end

lemma published_result : ExistsControlledSquareDecomposition := by
  intro p _ F _ _ D _ z c η Φ H he hf hRepBound2 a ha
  have hz : ∀ r : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F r ≠ 0 := by
    intro r h; apply he.free; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap r
  have hZero : z ≠ 0 := by simpa using hz 0
  have hex : ∃ w, IsRelevantValuation H a w := by
    obtain ⟨ρ, hρ⟩ := exists_admissible_extension a ha H.thin
    exact ⟨_, Or.inl ⟨ρ, hρ, rfl⟩⟩
  have hA7 : ‖a‖ ≤ 1 := by
    rcases ha with h | rfl
    · exact h.1.le
    · simp
  have hpz : ∀ P : Polynomial (PadicAlgCl p), P ≠ 0 → Polynomial.aeval z P ≠ 0 :=
    fun P hP h => he.free ⟨P, hP, h⟩
  have key : ∀ g : F, ∃ x : FormTriple F, val (z - algebraMap _ F a) x = g ∧
      (∀ ρ, AdmissibleRadius c a ρ → Le (z - algebraMap _ F a) (H.v a ρ) x (H.v a ρ g)) ∧
      (InOpenDiscOrAnnulus c a → Le (z - algebraMap _ F a) (H.u a) x (H.u a g)) ∧
      ∀ b, InOpenDiscOrAnnulus c b → H.u b g ≤ 1 → Le (z - algebraMap _ F a) (H.u b) x 1 := by
    intro g
    by_cases hg : g = 0
    · have e : ∀ w : Valuation F Γ, Le (z - algebraMap _ F a) w (squareTriple 0) (w g) := fun w => by
        have := square_triple_le (z - algebraMap _ F a) w 0
        rw [sq, mul_zero] at this; rw [hg]; exact this
      refine ⟨squareTriple 0, by rw [val_square_triple, hg]; ring, fun ρ _ => e _, fun _ => e _, fun b _ hgb => ?_⟩
      exact tripleLe_mono _ _ _ _ _ (e _) hgb
    obtain ⟨P, Q, hcop, hP, hQ, hw0, hwNeZero⟩ := hRepBound2 g hg
    have hP' := hpz P hP
    have hQ' := hpz Q hQ
    set w0 := g * Polynomial.aeval z Q / Polynomial.aeval z P with hBaseEq5
    have hBaseNe : w0 ≠ 0 := div_ne_zero (mul_ne_zero hg hQ') hP'
    have hBaseInvMem : w0⁻¹ ∈ compare_of_coordinate_dependence z c η := by rw [hBaseEq5, inv_div]; exact hwNeZero
    have hMain : g = Polynomial.aeval z P * (Polynomial.aeval z Q)⁻¹ * w0 := by
      rw [hBaseEq5]; field_simp
    have hGood := isGrowthFunction_mul H a _ _ _ (isGrowthFunction_mul H a _ _ _
      (isGrowthFunction_mono H a ∅ _ (Set.empty_subset _) _ (isGrowthFunction_aeval H a P)) (controlled_decomp_inv_aeval H a Q hz))
      (isGrowthFunction_mono H a ∅ _ (Set.empty_subset _) _ (controlled_decomp_of_unit_mem H hf he a hA7 hZero
          hex w0 hw0 hBaseInvMem hBaseNe))
    rw [← hMain] at hGood
    obtain ⟨x, hx1, hx2, hx3, hxBound⟩ := hGood
    refine ⟨x, hx1, hx2, hx3, fun b hb hgb => hxBound b hb fun hqAux5 => ?_⟩
    have hRootQ2 : b ∈ Q.roots := hqAux5
    have hbData : b ∉ P.roots := by
      intro hbData
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (Polynomial.eval b) huv
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        (Polynomial.mem_roots hP).mp hbData, (Polynomial.mem_roots hQ).mp hRootQ2, Polynomial.eval_one]
        at this
      simp at this
    have h1 := point_aeval_eq_one_of_not_root H b hb P hP hbData
    have h2 := point_aeval_lt_one_of_root H b hb Q hRootQ2
    have h3 := valuation_eq_one_of_unit3 H hf he a hA7 hZero hex w0 hw0 hBaseInvMem hBaseNe (H.u b) (Or.inr ⟨b, hb, rfl⟩)
    have e : g * Polynomial.aeval z Q = Polynomial.aeval z P * w0 := by
      rw [hBaseEq5]; field_simp
    have := congrArg (H.u b) e
    rw [map_mul, map_mul, h1, h3, one_mul] at this
    have h4 := mul_le_mul' hgb (le_refl (H.u b (Polynomial.aeval z Q)))
    rw [this, one_mul] at h4
    exact absurd (lt_of_le_of_lt h4 h2) (lt_irrefl _)
  choose X hX using key
  refine ⟨fun g => (X g).A, fun g => (X g).B, fun g => (X g).C, fun g => (hX g).1.symm,
    fun ρ hρ g => (hX g).2.1 ρ hρ, fun hBounds2 g => (hX g).2.2.1 hBounds2, fun b g hb hgb => ?_⟩
  obtain ⟨l1, routing_lower_bound, routing_index_count_le_two_pow_T⟩ := (hX g).2.2.2 b hb hgb
  refine ⟨(pow_le_one_iff two_ne_zero).mp (by rwa [map_pow] at l1), ?_, routing_index_count_le_two_pow_T⟩
  by_cases hab : a = b
  · subst hab; exact point_le_one_of_weighted_sq_le_one H a hb _ routing_lower_bound
  · rw [map_mul, point_z_sub_const_eq_one_of_ne H b hb a hab, one_mul, map_pow] at routing_lower_bound
    exact (pow_le_one_iff two_ne_zero).mp routing_lower_bound


end exists_bounded_quadratic_decomposition

theorem exists_bounded_quadratic_decomposition : ExistsControlledSquareDecomposition := by
  exact exists_bounded_quadratic_decomposition.published_result

end ArithmeticCore.DiophantineExamples
