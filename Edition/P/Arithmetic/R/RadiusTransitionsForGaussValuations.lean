/- Reading edition
Studies how valuation dimensions vary with the radius of admissible discs, showing
piecewise linear dependence on log‖τ‖ and finitely many break radii between germ
valuations.
-/

import P.Arithmetic.R.RefinedRankTwoValuationConstruction

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open ArithmeticCore.ValuationComplexes Classical
namespace RadiusTransitions


theorem place_algebraMap_eq_one2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine eq_one_of_dim_order_zero2 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc


theorem order_at_center {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) {a : PadicAlgCl p} (ha : InOpenDiscOrAnnulus c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      secondaryOrder (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨hLabelBound, h1⟩ := H.place a ha
  have hNonzero : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, dim_order_zero.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [hNonzero, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((le_one_iff_order_nonneg3 hNonzero (hLabelBound.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, dim_order_one.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      place_algebraMap_eq_one2 hLabelBound (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, dim_order_one.2⟩


section ScaleConditions
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : SquareStepRayCover l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem AdmissibleRadiusDirection.admissible_of_larger_radius {c σ : K} (h : AdmissibleRadiusDirection c a ρ true)
    (h1 : ‖ρ‖ < ‖σ‖) (h2 : ‖σ‖ < 1) : AdmissibleRadius c a σ := by
  have s0 : 0 < ‖σ‖ := (norm_nonneg _).trans_lt h1
  refine ⟨h.1, norm_pos_iff.1 s0, h2, ?_⟩
  rcases h.1 with hi | rfl
  · exact hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using s0)) lt_max_of_lt_left
  · have := h.2.2
    rw [if_pos rfl, norm_zero, max_eq_right (norm_nonneg _)] at this
    exact lt_max_of_lt_right (this.2.trans_lt h1)

theorem IsDirectionalGermValuation.dim_and_order_of_affine_log_norm (hw : IsDirectionalGermValuation A j a ρ o w)
    (h0 : ρ ≠ 0) {g : F} (hg : g ≠ 0) {r x : ℝ} {n : ℤ} (hrZeroCond : 0 < r)
    (hr : if o then ‖ρ‖ < r else r < ‖ρ‖)
    (hWitness : ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → AdmissibleRadius (A.c j) a τ ∧ size2 ((A.H j).v a τ g) =
        x + n * Real.log ‖τ‖) :
    size2 (w g) = x + n * Real.log ‖ρ‖ ∧ secondaryOrder (w g) = if o then -n else n := by
  obtain ⟨ε, e, hs⟩ := hw g hg
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h0
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hr : r < ‖ρ‖ := by simpa using hr
    rw [min_eq_left hr.le, max_eq_right hr.le] at hWitness
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    have key : ∀ τ : K, max r (‖ρ‖ / Real.exp ε) < ‖τ‖ → ‖τ‖ < ‖ρ‖ →
        x + n * Real.log ‖τ‖ = size2 (w g) - secondaryOrder (w g) * (Real.log ‖ρ‖ - Real.log ‖τ‖) := fun τ t1 t2 => by
      rw [max_lt_iff] at t1
      have l1 := Real.log_lt_log (hrZeroCond.trans t1.1) t2
      have routing_lower_bound := Real.log_lt_log q0 t1.2
      rw [Real.log_div p0.ne' (Real.exp_ne_zero _), Real.log_exp] at routing_lower_bound
      rw [← (hWitness τ t1.1 t2).2, hs τ (hWitness τ t1.1 t2).1 (by simpa using t2) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_neg (by linarith), neg_sub]
    obtain ⟨τ, t1, t2⟩ := exists_norm_between p _ _ (lt_max_of_lt_left hrZeroCond) (max_lt hr (div_lt_self p0 e1))
    have t0 := (lt_max_of_lt_left hrZeroCond).trans t1
    obtain ⟨τ', hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := exists_norm_between p _ _ t0 t2
    have k1_2 := key τ t1 t2
    have k2 := key τ' (t1.trans hEstimate13) zilber_pink_of_orthogonal_to_both
    have routing_index_count_le_two_pow_T := Real.log_lt_log t0 hEstimate13
    have : (secondaryOrder (w g) : ℝ) = n := mul_right_cancel₀ (sub_pos.2 routing_index_count_le_two_pow_T).ne' (by linarith)
    exact ⟨by rw [this] at k1_2; linarith, by simpa using this⟩
  · have hr : ‖ρ‖ < r := by simpa using hr
    rw [min_eq_right hr.le, max_eq_left hr.le] at hWitness
    have key : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < min r (‖ρ‖ * Real.exp ε) →
        x + n * Real.log ‖τ‖ = size2 (w g) - secondaryOrder (w g) * (Real.log ‖τ‖ - Real.log ‖ρ‖) := fun τ t1 t2 => by
      rw [lt_min_iff] at t2
      have l1 := Real.log_lt_log p0 t1
      have routing_lower_bound := Real.log_lt_log (p0.trans t1) t2.2
      rw [Real.log_mul p0.ne' (Real.exp_ne_zero _), Real.log_exp] at routing_lower_bound
      rw [← (hWitness τ t1 t2.1).2, hs τ (hWitness τ t1 t2.1).1 (by simpa using t1) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_pos (by linarith)]
    obtain ⟨τ, t1, t2⟩ := exists_norm_between p _ _ p0 (lt_min hr (lt_mul_of_one_lt_right p0 e1))
    obtain ⟨τ', hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := exists_norm_between p _ _ p0 t1
    have k1_2 := key τ t1 t2
    have k2 := key τ' hEstimate13 (zilber_pink_of_orthogonal_to_both.trans t2)
    have routing_index_count_le_two_pow_T := Real.log_lt_log (p0.trans hEstimate13) zilber_pink_of_orthogonal_to_both
    have : (secondaryOrder (w g) : ℝ) = -n := mul_right_cancel₀ (sub_pos.2 routing_index_count_le_two_pow_T).ne' (by linarith)
    exact ⟨by rw [this] at k1_2; linarith, by rw [if_pos rfl]; exact_mod_cast this⟩
end ScaleConditions

theorem affine_endpoint_sign_iff (n : ℤ) {x s t : ℝ} (hst : s < t) (h : n ≠ 0 → ∃ u, x + n * u = 0 ∧ (u ≤ s ∨ t ≤ u)) :
    (x + n * s < 0 ∨ (x + n * s = 0 ∧ 0 ≤ -n)) ↔ (x + n * t < 0 ∨ (x + n * t = 0 ∧ 0 ≤ n)) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨u, e, hu⟩ := h hn.ne
    have n0 : (n : ℝ) < 0 := by exact_mod_cast hn
    refine ⟨fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith), fun h' => ?_⟩
    have h1 := h'.resolve_right fun h => absurd h.2 hn.not_ge
    have h2 : u ≤ s := hu.resolve_right fun h => by nlinarith
    exact (show x + n * s ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, by omega⟩
  · simp
  · obtain ⟨u, e, hu⟩ := h hn.ne'
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun h' => ?_, fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith)⟩
    have h1 := h'.resolve_right fun h => absurd h.2 (by omega)
    have h2 : t ≤ u := hu.resolve_left fun h => by nlinarith
    exact (show x + n * t ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, hn.le⟩

section HasBreakpoints
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem exists_log_norm_cancelling_slope (q : K × ℤ) : ∃ r : K, q.1 ≠ 0 → q.2 ≠ 0 → r ≠ 0 ∧ Real.log ‖q.1‖ + q.2 * Real.log ‖r‖ = 0 := by
  obtain ⟨k, n⟩ := q
  by_cases h : n = 0
  · exact ⟨0, fun _ h' => absurd h h'⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq k (Int.natAbs_pos.2 h)
  have e : Real.log ‖k‖ = (n.natAbs : ℤ) * Real.log ‖r‖ := by rw [← hr, norm_pow, Real.log_pow]; simp
  have hrZeroCond : k ≠ 0 → r ≠ 0 := fun hk h0 => hk (by rw [← hr, h0, zero_pow (Int.natAbs_ne_zero.2 h)])
  rcases Int.natAbs_eq n with h' | h'
  · exact ⟨r⁻¹, fun hk _ => ⟨inv_ne_zero (hrZeroCond hk), by rw [e, ← h', norm_inv, Real.log_inv]; ring⟩⟩
  · refine ⟨r, fun hk _ => ⟨hrZeroCond hk, ?_⟩⟩
    rw [e, show (n.natAbs : ℤ) = -n by omega]; push_cast; ring

theorem exists_lower_radius {R : Set K} (hR : R.Finite) {hyPos : ℝ} (h : 0 < hyPos) : ∃ y > 0, y ≤ hyPos ∧ ∀ r ∈ R, r ≠ 0 → y ≤ ‖r‖ := by
  induction R, hR using Set.Finite.induction_on with
  | empty => exact ⟨hyPos, h, le_rfl, by simp⟩
  | @insert r R _ _ ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    by_cases hrZeroCond : r = 0
    · exact ⟨y, h1, h2, fun s hs s0 => h3 s (hs.resolve_left (hrZeroCond ▸ s0)) s0⟩
    · exact ⟨min y ‖r‖, lt_min h1 (norm_pos_iff.2 hrZeroCond), (min_le_left _ _).trans h2, fun s hs s0 =>
        hs.elim (fun e => e ▸ min_le_right _ _) fun hs => (min_le_left _ _).trans (h3 s hs s0)⟩

def PiecewiseAffineLogNorm {z : F} {c : K} (H : AdmissibleTransformation l D z c) (a : K) (g : F) : Prop :=
    ∃ (R : Set K) (S : Set (K × ℤ)), R.Finite ∧
  S.Finite ∧ ∀ x y : ℝ, (∀ r ∈ R, ¬ (x < ‖r‖ ∧ ‖r‖ < y)) → ∃ q ∈ S, q.1 ≠ 0 ∧
    (x = 0 → InOpenDiscOrAnnulus c a → secondaryOrder (H.u a g) = q.2) ∧ ∀ τ, AdmissibleRadius c a τ → x < ‖τ‖ → ‖τ‖ < y →
      size2 (H.v a τ g) = Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖

theorem scale2 {z : F} {c : K} (H : AdmissibleTransformation l D z c) {a ρ : K} (h : AdmissibleRadius c a ρ)
    (g : F) (hg : g ≠ 0) : PiecewiseAffineLogNorm H a g := by
  have m1 : ∀ t : K, t ≠ 0 → PiecewiseAffineLogNorm H a (ι t) := fun t ht => ⟨∅, {(t, 0)}, Set.finite_empty, Set.finite_singleton _,
    fun x y _ => ⟨_, rfl, ht, fun _ hi => (H.place a hi).1.2 t, fun τ _ _ _ => by simp [H.norm]⟩⟩
  have rho_inv_mul_rho : ∀ α : K, PiecewiseAffineLogNorm H a (z - ι α) := fun α => by
    refine ⟨{α - a}, {(1, 1), (α - a, 0)}, Set.finite_singleton _, Set.toFinite _, fun x y hr => ?_⟩
    by_cases hx : ‖α - a‖ ≤ max x 0
    · refine ⟨(1, 1), Or.inl rfl, one_ne_zero, fun e hi => ?_, fun τ s t _ => ?_⟩
      · obtain rfl : α = a := by simpa [e, sub_eq_zero] using hx
        exact (H.place α hi).2
      · rw [valuation_z_sub_const H s, if_pos (hx.trans (max_le t.le (norm_nonneg _))), H.norm]; simp
    · rw [not_le, max_lt_iff] at hx
      have h0 := norm_pos_iff.1 hx.2
      refine ⟨(α - a, 0), Or.inr rfl, h0, fun _ hi => ?_, fun τ s _ t => ?_⟩
      · rw [(order_at_center H.toHypotheses2 hi α).2, if_neg (sub_ne_zero.1 h0)]
      · rw [valuation_z_sub_const H s, if_neg fun h' => hr _ rfl ⟨hx.1, h'.trans_lt t⟩, H.norm]; simp
  have hMul2 : ∀ x y, x ≠ 0 → y ≠ 0 → PiecewiseAffineLogNorm H a x → PiecewiseAffineLogNorm H a y →
      PiecewiseAffineLogNorm H a (x * y) := by
    rintro f g hAtZero3 hStepAux5 ⟨R, S, r1, s1, h1⟩ ⟨R', S', r2, s2, h2⟩
    refine ⟨R ∪ R', Set.image2 (fun q q' => (q.1 * q'.1, q.2 + q'.2)) S S', r1.union r2, s1.image2 _ s2,
      fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, hMulLeftLe⟩ := h1 x y fun r h => hr r (Or.inl h)
    obtain ⟨q', b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size⟩ := h2 x y fun r h => hr r (Or.inr h)
    refine ⟨_, Set.mem_image2_of_mem a1 b1, mul_ne_zero a2 b2, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [map_mul, (dim_order_mul (valuation_ne_zero2 _ hAtZero3) (valuation_ne_zero2 _ hStepAux5)).2, a3 e hi,
        first_index_card_le_two_pow_T e hi]
    · rw [map_mul, (dim_order_mul (valuation_ne_zero2 _ hAtZero3) (valuation_ne_zero2 _ hStepAux5)).1,
        hMulLeftLe τ s t t', first_construction_cost_le_size τ s t t', norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 a2) (norm_ne_zero_iff.2 b2)]
      push_cast; ring
  have hStep : ∀ x, x ≠ 0 → PiecewiseAffineLogNorm H a x → PiecewiseAffineLogNorm H a x⁻¹ := by
    rintro f hAtZero3 ⟨R, S, r1, s1, h1⟩
    refine ⟨R, (fun q => (q.1⁻¹, -q.2)) '' S, r1, s1.image _, fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, hMulLeftLe⟩ := h1 x y hr
    refine ⟨_, Set.mem_image_of_mem _ a1, inv_ne_zero a2, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [(dim_order_inv _ hAtZero3).2, a3 e hi]
    · rw [(dim_order_inv _ hAtZero3).1, hMulLeftLe τ s t t', norm_inv, Real.log_inv]
      push_cast; ring
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ PiecewiseAffineLogNorm H a (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (coordinate_sub_constant_ne_zero H h α) ih.1,
          hMul2 _ _ (coordinate_sub_constant_ne_zero H h α) ih.1 (rho_inv_mul_rho α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → PiecewiseAffineLogNorm H a (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [aeval_eq_leadingCoeff_mul_roots]
    exact hMul2 _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, h2⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have hBound2_2 : PiecewiseAffineLogNorm H a (g * Polynomial.aeval z Q / Polynomial.aeval z P) := by
    refine ⟨∅, {(1, 0)}, Set.finite_empty, Set.finite_singleton _, fun x y _ =>
      ⟨_, rfl, one_ne_zero, fun _ hi => ?_, fun τ s _ _ => by rw [valuation_eq_one_of_sub_one_lt _ (h1 a τ s), dim_order_one.1]; simp⟩⟩
    obtain ⟨t, ht, hu⟩ := h2 a hi
    have t0 : 1 + t ≠ 0 := fun e => by
      rw [eq_neg_of_add_eq_zero_right e] at ht; simp at ht
    have e1 := place_algebraMap_eq_one2 (H.place a hi).1 t0
    rw [sub_sub, ← map_one ι, ← map_add, ← e1] at hu
    rw [Valuation.map_eq_of_sub_lt _ hu, e1, dim_order_one.2]
  have := hMul2 _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (hMul2 _ _ hx hP hBound2_2 (mp P hP)) (hStep _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

theorem exists_finite_break_radii (A : SquareStepRayCover l D) (j : A.I) (a : K) (T : Set F) (hT : T.Finite) : ∃ R : Set K, R.Finite ∧
    ∀ σ w', AdmissibleRadiusDirection (A.c j) a σ false → IsDirectionalGermValuation A j a σ false w' →
        (∀ ρ w, AdmissibleRadiusDirection (A.c j) a ρ true → IsDirectionalGermValuation A j a ρ true w →
      ‖ρ‖ < ‖σ‖ → (∀ r ∈ R, ¬ (‖ρ‖ < ‖r‖ ∧ ‖r‖ < ‖σ‖)) → AffineValuationTransition T w w') ∧
    (InOpenDiscOrAnnulus (A.c j) a → (∀ r ∈ R, r ≠ 0 → ‖σ‖ ≤ ‖r‖) → A.agreesWithPlaceOn T (j, a) w') := by
  by_cases ha : InOpenDiscOrAnnulus (A.c j) a ∨ a = 0
  swap
  · exact ⟨∅, Set.finite_empty, fun σ w' d => absurd d.1 ha⟩
  obtain ⟨hRhoPositive, hFirstProduct, hSecondProduct⟩ := exists_norm_between p (max ‖A.c j‖ (1 / 2)) 1 (lt_max_of_lt_right one_half_pos)
    (max_lt (A.H j).thin one_half_lt_one)
  rw [max_lt_iff] at hFirstProduct
  choose! R S hR hS hP using scale2 (A.H j) (a := a)
    ⟨ha, norm_pos_iff.1 (one_half_pos.trans hFirstProduct.2), hSecondProduct, lt_max_of_lt_right hFirstProduct.1⟩
  choose mem_roots_map_of_eval_eq_zero hrNeTop using exists_log_norm_cancelling_slope (p := p)
  refine ⟨⋃ g ∈ T \ {0}, R g ∪ mem_roots_map_of_eval_eq_zero '' S g, (hT.diff).biUnion fun g hg =>
      (hR g hg.2).union ((hS g hg.2).image _),
    fun σ w' d s => ?_⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 d.2.1
  have s1 : ‖σ‖ ≤ 1 := by have := d.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
  refine ⟨fun ρ w d' s' hlt hr => ?_, fun hi hr => ⟨hi, fun g hg => ?_⟩⟩
  · have hrZeroCond : 0 < ‖ρ‖ := norm_pos_iff.2 d'.2.1
    have hPowLeLam := Real.log_lt_log hrZeroCond hlt
    refine ⟨Real.log ‖σ‖ - Real.log ‖ρ‖, sub_pos.2 hPowLeLam, fun g hg => ?_⟩
    by_cases hStepAux5 : g = 0
    · simp [hStepAux5, dim_order_zero.1, dim_order_zero.2]
    obtain ⟨q, a1, a2, -, hMulLeftLe⟩ := hP g hStepAux5 ‖ρ‖ ‖σ‖ fun r h => hr r (Set.mem_biUnion (x := g) ⟨hg, hStepAux5⟩ (Or.inl h))
    have hWitness : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < ‖σ‖ → AdmissibleRadius (A.c j) a τ ∧ size2 ((A.H j).v a τ g) =
        Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖ := fun τ t t' =>
      ⟨d'.admissible_of_larger_radius t (t'.trans_le s1), hMulLeftLe τ (d'.admissible_of_larger_radius t (t'.trans_le s1)) t t'⟩
    obtain ⟨b1, b2⟩ := s'.dim_and_order_of_affine_log_norm d'.2.1 hStepAux5 s0 hlt (by rwa [min_eq_right hlt.le, max_eq_left hlt.le])
    obtain ⟨c1, c2⟩ := s.dim_and_order_of_affine_log_norm d.2.1 hStepAux5 hrZeroCond hlt (by rwa [min_eq_left hlt.le,
        max_eq_right hlt.le])
    rw [if_pos rfl] at b2
    rw [if_neg Bool.false_ne_true] at c2
    rw [le_iff_dim_order (valuation_ne_zero2 _ hStepAux5) one_ne_zero,
        le_iff_dim_order (valuation_ne_zero2 _ hStepAux5) one_ne_zero, b1, b2, c1, c2, dim_order_one.1, dim_order_one.2]
    refine ⟨(neg_neg _).symm, by push_cast; ring, affine_endpoint_sign_iff _ hPowLeLam fun n0 => ⟨_, (hrNeTop q a2 n0).2, ?_⟩⟩
    have := hr _ (Set.mem_biUnion (x := g) ⟨hg, hStepAux5⟩ (Or.inr ⟨q, a1, rfl⟩))
    rw [not_and_or, not_lt, not_lt] at this
    exact this.imp (Real.log_le_log (norm_pos_iff.2 (hrNeTop q a2 n0).1)) (Real.log_le_log s0)
  have pl := ((A.H j).place a hi).1
  by_cases hStepAux5 : g = 0
  · refine ⟨by simp [hStepAux5], by simp [hStepAux5], fun t t0 h => ?_⟩
    rw [hStepAux5, zero_sub, Valuation.map_neg, place_algebraMap_eq_one2 pl t0] at h
    exact absurd h (lt_irrefl _)
  have ad : ∀ τ : K, 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ → AdmissibleRadius (A.c j) a τ := fun τ t t' => ⟨ha, norm_pos_iff.1 t, t'.trans_le s1,
    hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using t)) lt_max_of_lt_left⟩
  have gatherAt : ∀ (f : F) (x : ℝ) (n : ℤ), f ≠ 0 → (∀ τ, AdmissibleRadius (A.c j) a τ → 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ →
      size2 ((A.H j).v a τ f) = x + n * Real.log ‖τ‖) → size2 (w' f) = x + n * Real.log ‖σ‖ ∧ secondaryOrder (w' f) = n :=
    fun f x n hAtZero3 hf => s.dim_and_order_of_affine_log_norm d.2.1 hAtZero3 (half_pos s0) (half_lt_self s0) fun τ t t' => by
      rw [max_eq_right (half_lt_self s0).le] at t'
      have t0 := (lt_min (half_pos s0) s0).trans t
      exact ⟨ad τ t0 t', hf τ (ad τ t0 t') t0 t'⟩
  obtain ⟨q, a1, a2, a3, hMulLeftLe⟩ := hP g hStepAux5 0 ‖σ‖ fun r h h' => absurd h'.2 (not_lt.2
    (hr r (Set.mem_biUnion (x := g) ⟨hg, hStepAux5⟩ (Or.inl h)) (norm_pos_iff.1 h'.1)))
  obtain ⟨c1, c2⟩ := gatherAt g _ _ hStepAux5 hMulLeftLe
  refine ⟨c2.trans (a3 rfl hi).symm, fun h => ?_, fun t t0 h => ?_⟩
  · rw [le_one_iff_order_nonneg3 (valuation_ne_zero2 _ hStepAux5) (pl.1 g), a3 rfl hi]
    rw [le_iff_dim_order (valuation_ne_zero2 _ hStepAux5) one_ne_zero, c1, c2, dim_order_one.1, dim_order_one.2] at h
    refine h.elim (fun h => not_lt.1 fun n0 => ?_) (·.2)
    obtain ⟨e0, e⟩ := hrNeTop q a2 n0.ne
    have := Real.log_le_log s0 (hr _ (Set.mem_biUnion (x := g) ⟨hg, hStepAux5⟩ (Or.inr ⟨q, a1, rfl⟩)) e0)
    have n1 : (q.2 : ℝ) < 0 := by exact_mod_cast n0
    nlinarith
  by_cases gt : g = ι t
  · rw [gt]
  have t1 : ι t ≠ 0 := (map_ne_zero _).2 t0
  have e1 := place_algebraMap_eq_one2 pl t0
  have n0 : q.2 = 0 := by
    rw [← a3 rfl hi, Valuation.map_eq_of_sub_lt _ (e1 ▸ h), e1, dim_order_one.2]
  have hAtZero3 : g / ι t - 1 ≠ 0 := sub_ne_zero.2 fun e => gt ((div_eq_one_iff_eq t1).1 e)
  obtain ⟨y, hyPos, one_le_y, y2⟩ := exists_lower_radius ((hR _ hAtZero3).union ((hS _ hAtZero3).image mem_roots_map_of_eval_eq_zero)) s0
  obtain ⟨q', b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size⟩ := hP _ hAtZero3 0 y fun r h h' =>
      absurd h'.2 (not_lt.2
    (y2 r (Or.inl h) (norm_pos_iff.1 h'.1)))
  have n1 : 0 < q'.2 := by
    have hu : (A.H j).u a (g / ι t - 1) < 1 := by rw [div_sub_one t1, map_div₀, e1, div_one]; exact h
    rw [← first_index_card_le_two_pow_T rfl hi]
    exact lt_of_le_of_ne ((le_one_iff_order_nonneg3 (valuation_ne_zero2 _ hAtZero3) (pl.1 _)).1 hu.le) fun e =>
      hu.ne (eq_one_of_dim_order_zero2 (valuation_ne_zero2 _ hAtZero3) (pl.1 _) e.symm)
  obtain ⟨τ, t2, hEstimate13⟩ := exists_norm_between p _ _ (half_pos hyPos) (half_lt_self hyPos)
  have zilber_pink_of_orthogonal_to_both := (half_pos hyPos).trans t2
  have all_statements_of_orthogonal_to_both := ad τ zilber_pink_of_orthogonal_to_both (hEstimate13.trans_le one_le_y)
  obtain ⟨e0, e⟩ := hrNeTop q' b2 n1.ne'
  have l1 := Real.log_lt_log zilber_pink_of_orthogonal_to_both (hEstimate13.trans_le (y2 _ (Or.inr ⟨q', b1, rfl⟩) e0))
  have hFirstBound4 : (0 : ℝ) < q'.2 := by exact_mod_cast n1
  have v1 : (A.H j).v a τ (g / ι t) = 1 := valuation_eq_one_of_sub_one_lt _ (by
    rw [← map_one ((A.H j).v a τ), adapted_lt_iff_dim_lt _ hAtZero3 one_ne_zero, map_one, dim_order_one.1,
        first_construction_cost_le_size τ all_statements_of_orthogonal_to_both zilber_pink_of_orthogonal_to_both
        hEstimate13]; nlinarith)
  rw [map_div₀, div_eq_one_iff_eq (valuation_ne_zero2 _ t1)] at v1
  have x1 := hMulLeftLe τ all_statements_of_orthogonal_to_both zilber_pink_of_orthogonal_to_both (hEstimate13.trans_le one_le_y)
  rw [v1, (A.H j).norm, n0] at x1
  obtain ⟨d1, d2⟩ := gatherAt (ι t) (Real.log ‖t‖) 0 t1 fun τ _ _ _ => by simp [(A.H j).norm]
  rw [eq_ofAdd_of_ne_zero _ (valuation_ne_zero2 w' hStepAux5), eq_ofAdd_of_ne_zero _ (valuation_ne_zero2 w' t1), c1, c2, d1, d2, n0, x1]
  simp
end HasBreakpoints

end RadiusTransitions

end ArithmeticCore.PadicCubicGrowth
