/- Reading edition
Constructs a rank-two valuation with values in ℝ ×ₗ ℤ by recording the slope of real
valuation parts as the radius varies near ρ, and shows it supports the approximate
derivation.
-/

import P.Arithmetic.U.UltrametricBallGridRepresentatives

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open ArithmeticCore.ValuationComplexes Classical
namespace RadiusTransitions

theorem eq_ofAdd_of_ne_zero (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (size2 x, -secondaryOrder x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold size2 secondaryOrder
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem dim_ofAdd (r : ℝ) (n : ℤ) :
    size2 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold size2
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem valuationOrder_ofAdd (r : ℝ) (n : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem dim_order_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  rw [eq_ofAdd_of_ne_zero x hx, eq_ofAdd_of_ne_zero y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, dim_ofAdd, valuationOrder_ofAdd]
  exact ⟨trivial, by ring⟩

theorem le_iff_dim_order {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y ≤ secondaryOrder x) := by
  rw [eq_ofAdd_of_ne_zero x hx, eq_ofAdd_of_ne_zero y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [dim_ofAdd, valuationOrder_ofAdd, neg_le_neg_iff]

theorem dim_order_one : size2 1 = 0 ∧ secondaryOrder 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, dim_ofAdd, valuationOrder_ofAdd]
  simp

theorem dim_order_zero : size2 0 = 0 ∧ secondaryOrder 0 = 0 := by
  unfold size2 secondaryOrder
  simp

theorem le_one_iff_order_nonneg3 {x : Γ} (hx : x ≠ 0) (h0 : size2 x = 0) : x ≤ 1 ↔ 0 ≤ secondaryOrder x := by
  rw [le_iff_dim_order hx one_ne_zero, dim_order_one.1, dim_order_one.2, h0]
  simp

theorem eq_one_of_dim_order_zero2 {x : Γ} (hx : x ≠ 0) (h0 : size2 x = 0) (h1 : secondaryOrder x = 0) : x = 1 := by
  rw [eq_ofAdd_of_ne_zero x hx, h0, h1, neg_zero]
  rfl

theorem valuation_eq_one_of_sub_one_lt {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]


theorem aeval_eq_leadingCoeff_mul_roots {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp


theorem adapted_algebraMap_dim {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      size2 (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem adapted_algebraMap_strictMono {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (adapted_algebraMap_dim H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [le_iff_dim_order (adapted_algebraMap_dim H a ρ ht).1 (adapted_algebraMap_dim H a ρ hs).1,
    (adapted_algebraMap_dim H a ρ ht).2, (adapted_algebraMap_dim H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem norm_p_eq_inv (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem pow_den_lt_iff_log (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem lt_pow_den_iff_log (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem exists_norm_between (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hLogHeight2 : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, hqLower, hTwoLe7⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right hLogHeight2).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, norm_p_eq_inv, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, pow_den_lt_iff_log p q x hx]
    exact (div_lt_iff₀ hLogHeight2).1 hqLower
  · rw [hnorm, lt_pow_den_iff_log p q y hy]
    exact (lt_div_iff₀ hLogHeight2).1 hTwoLe7


section Germ
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : AdmissibleTransformation l D z c) {a ρ : PadicAlgCl p} (h : AdmissibleRadius c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem valuation_ne_zero2 (v : Valuation F Γ) {g : F} (hg : g ≠ 0) : v g ≠ 0 := by rwa [Ne, Valuation.zero_iff]

theorem adapted_lt_iff_dim_lt {g k : F} {σ : K} (hk : k ≠ 0) (hg : g ≠ 0) :
    H.v a σ k < H.v a σ g ↔ size2 (H.v a σ k) < size2 (H.v a σ g) := by
  rw [← not_le, le_iff_dim_order (valuation_ne_zero2 _ hg) (valuation_ne_zero2 _ hk), H.real, H.real]
  constructor
  · intro h; by_contra h'; exact h ((not_lt.1 h').lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)
  · rintro h (h' | h') <;> linarith [h'] <;> linarith [h'.1]

include h in
theorem valuation_z_sub_const (α : K) : H.v a ρ (z - ι α) = H.v a ρ (ι (if ‖α - a‖ ≤ ‖ρ‖ then ρ else α - a)) := by
  have hρ : ι ρ ≠ 0 := by simpa using h.2.1
  have lo : ∀ β : K, H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι β) := fun β => by
    have e := H.coneMetricMatrix a ρ h (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β))
    have e' : Polynomial.aeval ((z - ι a) / ι ρ) (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)) =
        z - ι β := by simp; field_simp; ring
    have c1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff 1 = ρ := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    rw [← e', e]
    refine le_trans (le_of_eq (by rw [c1])) (Finset.le_sup (f := fun n => H.v a ρ (ι
      ((Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff n))) (b := 1) ?_)
    rw [Polynomial.mem_support_iff, c1]; exact h.2.1
  have s : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
    have e := H.coneMetricMatrix a ρ h Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
      map_one, map_one, map_div₀] at e
    exact (div_eq_one_iff_eq (valuation_ne_zero2 _ hρ)).1 e
  have e : z - ι α = (z - ι a) - ι (α - a) := by rw [map_sub]; ring
  split_ifs with hα
  · refine le_antisymm ?_ (lo α)
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le s.le (not_lt.1 fun hlt => ?_))
    have h0 : α - a ≠ 0 := fun h0 => by simp [h0] at hlt
    rw [adapted_lt_iff_dim_lt H hρ ((map_ne_zero _).2 h0), H.norm, H.norm] at hlt
    exact absurd (Real.log_le_log (norm_pos_iff.2 h0) hα) (not_le.2 hlt)
  · rw [e, Valuation.map_sub_eq_of_lt_right _ (s ▸ adapted_algebraMap_strictMono H.toHypotheses2 a ρ (not_le.1 hα))]

include H h in
theorem coordinate_sub_constant_ne_zero (α : K) : z - ι α ≠ 0 := fun e => by
  have := valuation_z_sub_const H h α
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at this
  split_ifs at this with hα
  · exact h.2.1 this
  · exact hα (by simp [this])

include h in
theorem multiplicative_induction_of_ray_units (M : F → Prop) (m1 : ∀ t : K, t ≠ 0 → M (ι t)) (rho_inv_mul_rho : ∀ α : K, M (z - ι α))
    (hBound2_2 : ∀ x, (∀ b σ, AdmissibleRadius c b σ → H.v b σ (x - 1) < 1) → M x)
    (hMul2 : ∀ x y, x ≠ 0 → y ≠ 0 → M x → M y → M (x * y)) (hStep : ∀ x, x ≠ 0 → M x → M x⁻¹) (g : F) (hg : g ≠ 0) :
    M g := by
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ M (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (coordinate_sub_constant_ne_zero H h α) ih.1,
          hMul2 _ _ (coordinate_sub_constant_ne_zero H h α) ih.1 (rho_inv_mul_rho α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → M (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [aeval_eq_leadingCoeff_mul_roots]
    exact hMul2 _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have := hMul2 _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (hMul2 _ _ hx hP (hBound2_2 _ h1) (mp P hP)) (hStep _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

def EventuallyAlongRadius (c a ρ : K) (o : Bool) (P : K → Prop) : Prop := ∃ ε > (0 : ℝ), ∀ σ, AdmissibleRadius c a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε → P σ

variable {o} in
theorem EventuallyAlongRadius.eventually_within_and {P P' : K → Prop} (h1 : EventuallyAlongRadius c a ρ o P)
    (h2 : EventuallyAlongRadius c a ρ o P') : EventuallyAlongRadius c a ρ o fun σ => P σ ∧ P' σ := by
  obtain ⟨ε, e, h1⟩ := h1
  obtain ⟨ε', e', h2⟩ := h2
  exact ⟨min ε ε', lt_min e e', fun σ x y t =>
    ⟨h1 σ x y (t.trans_le (min_le_left _ _)), h2 σ x y (t.trans_le (min_le_right _ _))⟩⟩

variable {o} in
include h in
theorem EventuallyAlongRadius.exists_admissible_of_eventually_within {P : K → Prop} (h1 : EventuallyAlongRadius c a ρ o P) :
    ∃ σ, AdmissibleRadius c a σ ∧ 0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| ∧ P σ := by
  obtain ⟨ε, e, h1⟩ := h1
  have hrZeroCond : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hc : (if ‖c‖ < ‖a‖ then 0 else ‖c‖) < ‖ρ‖ := by
      split_ifs with h'
      exacts [hrZeroCond, (lt_max_iff.1 h.2.2.2).resolve_left h']
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    obtain ⟨σ, s1, s2⟩ := exists_norm_between p _ _ (lt_max_of_lt_left q0) (max_lt (div_lt_self hrZeroCond e1) hc)
    rw [max_lt_iff] at s1
    have s0 := q0.trans s1.1
    have l1 := Real.log_lt_log s0 s2
    have routing_lower_bound := Real.log_lt_log q0 s1.1
    rw [Real.log_div hrZeroCond.ne' (Real.exp_ne_zero _), Real.log_exp] at routing_lower_bound
    have ad : AdmissibleRadius c a σ := ⟨h.1, norm_pos_iff.1 s0, s2.trans h.2.2.1, by
      have := s1.2
      split_ifs at this with h'
      exacts [lt_max_of_lt_left h', lt_max_of_lt_right this]⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s2) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  · obtain ⟨σ, s1, s2⟩ := exists_norm_between p _ _ hrZeroCond (lt_min h.2.2.1 (lt_mul_of_one_lt_right hrZeroCond e1))
    rw [lt_min_iff] at s2
    have l1 := Real.log_lt_log hrZeroCond s1
    have routing_lower_bound := Real.log_lt_log (hrZeroCond.trans s1) s2.2
    rw [Real.log_mul hrZeroCond.ne' (Real.exp_ne_zero _), Real.log_exp] at routing_lower_bound
    have ad : AdmissibleRadius c a σ := ⟨h.1, norm_pos_iff.1 (hrZeroCond.trans s1), s2.1, h.2.2.2.trans_le (max_le_max le_rfl s1.le)⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s1) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

variable (a ρ) in
def HasDirectionalOrder (g : F) (n : ℤ) : Prop := EventuallyAlongRadius c a ρ o fun σ =>
  size2 (H.v a σ g) = size2 (H.v a ρ g) - n * |Real.log ‖σ‖ - Real.log ‖ρ‖|

theorem directional_order_mul {x y : F} {m n : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : HasDirectionalOrder H a ρ o x m)
    (h2 : HasDirectionalOrder H a ρ o y n) :
    HasDirectionalOrder H a ρ o (x * y) (m + n) := by
  obtain ⟨ε, e, h3⟩ := h1.eventually_within_and h2
  refine ⟨ε, e, fun σ s1 s2 hSumEstimate3 => ?_⟩
  obtain ⟨e1, e2⟩ := h3 σ s1 s2 hSumEstimate3
  rw [map_mul, map_mul, (dim_order_mul (valuation_ne_zero2 _ hx) (valuation_ne_zero2 _ hy)).1,
      (dim_order_mul (valuation_ne_zero2 _ hx) (valuation_ne_zero2 _ hy)).1, e1, e2]
  push_cast; ring

theorem dim_order_inv (v : Valuation F Γ) {x : F} (hx : x ≠ 0) : size2 (v x⁻¹) = -size2 (v x) ∧
    secondaryOrder (v x⁻¹) = -secondaryOrder (v x) := by
  have := dim_order_mul (valuation_ne_zero2 v hx) (valuation_ne_zero2 v (inv_ne_zero hx))
  rw [← map_mul, mul_inv_cancel₀ hx, map_one, dim_order_one.1, dim_order_one.2] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem rowSlope_const (t : K) : HasDirectionalOrder H a ρ o (ι t) 0 := ⟨1, one_pos, fun σ _ _ _ => by simp [H.norm]⟩

include h in
theorem rowSlope_near_one {x : F} (hx : ∀ b σ, AdmissibleRadius c b σ → H.v b σ (x - 1) < 1) : HasDirectionalOrder H a ρ o x 0 :=
  ⟨1, one_pos, fun σ s _ _ => by simp [valuation_eq_one_of_sub_one_lt _ (hx a σ s), valuation_eq_one_of_sub_one_lt _ (hx a ρ h)]⟩

include h in
theorem rowSlope_linear (α : K) : HasDirectionalOrder H a ρ o (z - ι α)
    (if o then (if ‖α - a‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - a‖ < ‖ρ‖ then 1 else 0) := by
  have hrZeroCond : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  refine ⟨if α - a = 0 ∨ ‖α - a‖ = ‖ρ‖ then 1 else |Real.log ‖α - a‖ - Real.log ‖ρ‖|, ?_, fun σ s1 s2 hSumEstimate3 => ?_⟩
  · split_ifs with h'
    · exact one_pos
    · push_neg at h'
      exact abs_pos.2 (sub_ne_zero.2 fun e => h'.2 (Real.log_injOn_pos (norm_pos_iff.2 h'.1) hrZeroCond e))
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s1.2.1
  beta_reduce
  rw [valuation_z_sub_const H s1, valuation_z_sub_const H h, H.norm, H.norm]
  cases o
  · have s2 : ‖σ‖ < ‖ρ‖ := by simpa using s2
    have l1 := Real.log_lt_log s0 s2
    rw [abs_of_neg (by linarith)] at hSumEstimate3 ⊢
    rcases lt_trichotomy ‖α - a‖ ‖ρ‖ with t | t | t
    · have : ‖α - a‖ ≤ ‖σ‖ := not_lt.1 fun t' => by
        have routing_lower_bound := Real.log_lt_log s0 t'
        have routing_index_count_le_two_pow_T := Real.log_lt_log (s0.trans t') t
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (s0.trans t'), t.ne⟩), abs_of_neg (by linarith)] at hSumEstimate3
        linarith
      simp [this, t, t.le]
    · simp [t, s2.not_ge]
    · simp [t.not_ge, (s2.trans t).not_ge, t.not_gt]
  · have s2 : ‖ρ‖ < ‖σ‖ := by simpa using s2
    have l1 := Real.log_lt_log hrZeroCond s2
    rw [abs_of_pos (by linarith)] at hSumEstimate3 ⊢
    by_cases t : ‖α - a‖ ≤ ‖ρ‖
    · simp [t, t.trans s2.le]
    · have t' := not_le.1 t
      have : ¬ ‖α - a‖ ≤ ‖σ‖ := fun t'' => by
        have routing_lower_bound := Real.log_le_log (hrZeroCond.trans t') t''
        have routing_index_count_le_two_pow_T := Real.log_lt_log hrZeroCond t'
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (hrZeroCond.trans t'), t'.ne'⟩), abs_of_pos (by linarith)] at hSumEstimate3
        linarith
      simp [t, this]

include h in
theorem exists_rowSlope (g : F) (hg : g ≠ 0) : ∃ n, HasDirectionalOrder H a ρ o g n := by
  refine multiplicative_induction_of_ray_units H h (fun g => ∃ n, HasDirectionalOrder H a ρ o g n) (fun t _ =>
      ⟨_, rowSlope_const H o t⟩) (fun α => ⟨_, rowSlope_linear H h o α⟩)
    (fun x hx => ⟨_, rowSlope_near_one H h o hx⟩) (fun x y hx hy ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, directional_order_mul H o hx hy h1 h2⟩) ?_ g hg
  rintro x hx ⟨n, ε, e, h1⟩
  refine ⟨-n, ε, e, fun σ s1 s2 hSumEstimate3 => ?_⟩
  beta_reduce
  rw [(dim_order_inv _ hx).1, (dim_order_inv _ hx).1, h1 σ s1 s2 hSumEstimate3]
  push_cast; ring

def directionalValue (g : F) : Γ := if hg : g = 0 then 0 else
  ((Multiplicative.ofAdd (toLex (size2 (H.v a ρ g), -(exists_rowSlope H h o g hg).choose)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem refinedValuation_spec {g : F} (hg : g ≠ 0) : directionalValue H h o g ≠ 0 ∧ size2 (directionalValue H h o g) = size2 (H.v a ρ g) ∧
    HasDirectionalOrder H a ρ o g (secondaryOrder (directionalValue H h o g)) ∧ ∀ n, HasDirectionalOrder H a ρ o g n →
        secondaryOrder (directionalValue H h o g) = n := by
  have s := (exists_rowSlope H h o g hg).choose_spec
  rw [directionalValue, dif_neg hg, dim_ofAdd, valuationOrder_ofAdd, neg_neg]
  refine ⟨WithZero.coe_ne_zero, rfl, s, fun n hn => ?_⟩
  obtain ⟨σ, -, t, e1, e2⟩ := (s.eventually_within_and hn).exists_admissible_of_eventually_within h
  exact_mod_cast mul_right_cancel₀ t.ne' (sub_right_injective (e1.symm.trans e2))

theorem refined_lt_eventually {g k : F} (hlt : directionalValue H h o k < directionalValue H h o g) :
    EventuallyAlongRadius c a ρ o fun σ =>
    0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| → H.v a σ k < H.v a σ g := by
  have hg : g ≠ 0 := fun e => by simp [e, directionalValue] at hlt
  by_cases hk : k = 0
  · exact ⟨1, one_pos, fun σ _ _ _ _ => by rw [hk, map_zero]; exact zero_lt_iff.2 (valuation_ne_zero2 _ hg)⟩
  obtain ⟨hStepAux5, g1, g2, -⟩ := refinedValuation_spec H h o hg
  obtain ⟨hK6, k1_2, k2, -⟩ := refinedValuation_spec H h o hk
  rw [← not_le, le_iff_dim_order hStepAux5 hK6, g1, k1_2, not_or, not_lt, not_and, not_le] at hlt
  obtain ⟨ε, e, h3⟩ := g2.eventually_within_and k2
  set N : ℝ := (secondaryOrder (directionalValue H h o g) : ℝ) - secondaryOrder (directionalValue H h o k) with hN
  rcases hlt.1.lt_or_eq with t | t
  · refine ⟨min ε ((size2 (H.v a ρ g) - size2 (H.v a ρ k)) / (|N| + 1)), lt_min e (by
      have := sub_pos.2 t; positivity), fun σ s1 s2 hSumEstimate3 hFrame6 => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 (hSumEstimate3.trans_le (min_le_left _ _))
    have hFrame7 := (lt_div_iff₀ (by positivity)).1 (hSumEstimate3.trans_le (min_le_right _ _))
    rw [adapted_lt_iff_dim_lt H hk hg, e1, e2]
    nlinarith [le_abs_self N]
  · refine ⟨ε, e, fun σ s1 s2 hSumEstimate3 hFrame6 => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 hSumEstimate3
    have : (secondaryOrder (directionalValue H h o g) : ℝ) < secondaryOrder (directionalValue H h o k) := by exact_mod_cast hlt.2 t.symm
    rw [adapted_lt_iff_dim_lt H hk hg, e1, e2, t]
    nlinarith

theorem refined_le_max {x y k : F} (hWitness : ∀ σ, AdmissibleRadius c a σ → H.v a σ k ≤ max (H.v a σ x) (H.v a σ y)) :
    directionalValue H h o k ≤ max (directionalValue H h o x) (directionalValue H h o y) := by
  by_contra hn
  rw [not_le, max_lt_iff] at hn
  obtain ⟨σ, s, t, e1, e2⟩ := ((refined_lt_eventually H h o hn.1).eventually_within_and
      (refined_lt_eventually H h o hn.2)).exists_admissible_of_eventually_within h
  exact absurd (hWitness σ s) (not_le.2 (max_lt (e1 t) (e2 t)))

def directionalValuation : Valuation F Γ where
  toFun := directionalValue H h o
  map_zero' := dif_pos rfl
  map_one' := eq_one_of_dim_order_zero2 (refinedValuation_spec H h o one_ne_zero).1
      (by rw [(refinedValuation_spec H h o one_ne_zero).2.1, map_one, dim_order_one.1])
    ((refinedValuation_spec H h o one_ne_zero).2.2.2 0 (by simpa using rowSlope_const (a := a) (ρ := ρ) H o 1))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, directionalValue]
    by_cases hy : y = 0
    · simp [hy, directionalValue]
    obtain ⟨x0, x1, scaled_C_zero_add_beta_le_C_zero_aux, -⟩ := refinedValuation_spec H h o hx
    obtain ⟨hyPos, one_le_y, y2, -⟩ := refinedValuation_spec H h o hy
    obtain ⟨hK6, k1_2, -, k2⟩ := refinedValuation_spec H h o (mul_ne_zero hx hy)
    rw [eq_ofAdd_of_ne_zero _ hK6, eq_ofAdd_of_ne_zero _ (mul_ne_zero x0 hyPos), (dim_order_mul x0 hyPos).1,
        (dim_order_mul x0 hyPos).2, k1_2,
      k2 _ (directional_order_mul H o hx hy scaled_C_zero_add_beta_le_C_zero_aux y2), x1, one_le_y, map_mul,
          (dim_order_mul (valuation_ne_zero2 _ hx) (valuation_ne_zero2 _ hy)).1]
  map_add_le_max' x y := refined_le_max H h o fun σ _ => Valuation.map_add _ _ _

theorem refined_pathApprox : IsApproximateDerivation2 p (directionalValuation H h o) (H.δ a) := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
  · rw [mul_max, ← map_mul, ← map_mul]
    exact refined_le_max H h o fun σ s => by rw [map_mul, map_mul, ← mul_max]; exact (H.ap a σ s).add x y
  · rw [← map_mul, ← map_mul, ← max_self (directionalValuation H h o (_ * _))]
    exact refined_le_max H h o fun σ s => by rw [max_self, map_mul, map_mul]; exact (H.ap a σ s).mul x y
  · rw [← map_mul, ← max_self (directionalValuation H h o (_ * _))]
    exact refined_le_max H h o fun σ s => by rw [max_self, map_mul]; exact (H.ap a σ s).prime
end Germ

end RadiusTransitions

end ArithmeticCore.PadicCubicGrowth
