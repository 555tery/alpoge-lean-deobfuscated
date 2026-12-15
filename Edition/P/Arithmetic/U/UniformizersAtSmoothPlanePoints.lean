/- Reading edition
Shows that at a place where the derivative of the plane equation is a unit, x minus its
value is a uniformizer, so x is separating and its differential has order zero there.
-/

module
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters
public import P.AdditionalResults.D.DifferentialDivisorsAndLocalOrders

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {x y : L} {G : k[X][Y]}

theorem ord_sub_eq_one_of_smooth_point (P : Place2 k L) {a b : k} (hx : P.1 (x - algebraMap k L a) < 1)
    (hy : P.1 (y - algebraMap k L b) < 1) (h0 : aevalAeval x y G = 0)
    (hG : P.1 (aevalAeval x y (derivative G)) = 1) (htop : adjoin k {x, y} = ⊤) :
    P.ord2 (x - algebraMap k L a) = 1 := by
  set t := x - algebraMap k L a with ht
  set A := Algebra.adjoin k ({x, y} : Set L)
  have hconst (c : k) : P.1 (algebraMap k L c) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact (P.2.2 c hc).le
  have hxLe : P.1 x ≤ 1 := by
    rw [show x = t + algebraMap k L a by rw [ht]; ring]
    exact (P.1.map_add _ _).trans (max_le hx.le (hconst a))
  have hValLe : P.1 y ≤ 1 := by
    rw [show y = (y - algebraMap k L b) + algebraMap k L b by ring]
    exact (P.1.map_add _ _).trans (max_le hy.le (hconst b))
  have hAv : ∀ f ∈ A, P.1 f ≤ 1 := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with h | h <;> rw [h]
      exacts [hxLe, hValLe]
    | algebraMap c => exact hconst c
    | add f g _ _ hf hg => exact (P.1.map_add _ _).trans (max_le hf hg)
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_le_one' hf hg
  have hpAux2 (p : k[X][Y]) : aevalAeval x y p ∈ A := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n q =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
      exact mul_mem (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton k x))
        (pow_mem (Algebra.subset_adjoin (by simp)) n)
  let B : Subalgebra k L :=
    { carrier := {z | ∃ h ∈ A, P.1 h = 1 ∧ z * h ∈ A}
      mul_mem' := by
        rintro z₁ z₂ ⟨h₁, hh₁, hv₁, hz₁⟩ ⟨h₂, hh₂, hv₂, hz₂⟩
        exact ⟨h₁ * h₂, mul_mem hh₁ hh₂, by rw [map_mul, hv₁, hv₂, one_mul],
          by convert mul_mem hz₁ hz₂ using 1; ring⟩
      add_mem' := by
        rintro z₁ z₂ ⟨h₁, hh₁, hv₁, hz₁⟩ ⟨h₂, hh₂, hv₂, hz₂⟩
        exact ⟨h₁ * h₂, mul_mem hh₁ hh₂, by rw [map_mul, hv₁, hv₂, one_mul],
          by convert add_mem (mul_mem hz₁ hh₂) (mul_mem hz₂ hh₁) using 1; ring⟩
      algebraMap_mem' c :=
        ⟨1, one_mem A, map_one _, by rw [mul_one]; exact Subalgebra.algebraMap_mem A c⟩ }
  have hPreserved2 (z : L) : z ∈ B ↔ ∃ h ∈ A, P.1 h = 1 ∧ z * h ∈ A := Iff.rfl
  have hMatVec : ∀ z ∈ B, P.1 z ≤ 1 := by
    intro z hz
    obtain ⟨h, _, hWitness, hEvalZero5⟩ := (hPreserved2 z).1 hz
    simpa [hWitness] using hAv _ hEvalZero5
  have hinv : ∀ h ∈ A, P.1 h = 1 → h⁻¹ ∈ B := by
    intro h hh hWitness
    have h0 : h ≠ 0 := by rintro rfl; simp at hWitness
    exact ⟨h, hh, hWitness, by rw [inv_mul_cancel₀ h0]; exact one_mem A⟩
  have hAB : ∀ f ∈ A, f ∈ B := fun f hf => ⟨1, one_mem A, map_one _, by rwa [mul_one]⟩
  have hSumLe2 : t ∈ B :=
    hAB _ (sub_mem (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem A a))
  obtain ⟨w, hwB, hw⟩ : ∃ w ∈ B, y - algebraMap k L b = t * w := by
    obtain ⟨U, hU⟩ : ∃ U, G = C (G.eval (C b)) + (X - C (C b)) * U :=
      ⟨_, by rw [← modByMonic_X_sub_C_eq_C_eval]; exact (modByMonic_add_div _ _).symm⟩
    obtain ⟨V, hV⟩ : ∃ V, G.eval (C b) = C (G.evalEval a b) + (X - C a) * V :=
      ⟨_, by rw [evalEval, ← modByMonic_X_sub_C_eq_C_eval]; exact (modByMonic_add_div _ _).symm⟩
    have hc : G.evalEval a b = 0 := by
      by_contra hNonzero
      have := valuation_aevalAeval_sub_base_lt_one P hx hy G
      rw [h0, zero_sub, Valuation.map_neg, P.2.2 _ hNonzero] at this
      exact lt_irrefl _ this
    have hd : derivative G = U + (X - C (C b)) * derivative U := by
      conv_lhs => rw [hU]
      rw [derivative_add, derivative_C, derivative_mul, derivative_sub, derivative_X,
        derivative_C]
      ring
    have hQuotient : P.1 (aevalAeval x y U) = 1 := by
      have coordValue : aevalAeval x y (derivative G) =
          aevalAeval x y U + (y - algebraMap k L b) * aevalAeval x y (derivative U) := by
        rw [hd, map_add, map_mul, map_sub, aevalAeval_Y, aevalAeval_C, aeval_C]
      refine (P.1.map_eq_of_sub_lt (x := aevalAeval x y (derivative G)) ?_).trans hG
      rw [hG, coordValue, sub_add_cancel_left, Valuation.map_neg, map_mul]
      exact (mul_le_of_le_one_right' (hAv _ (hpAux2 _))).trans_lt hy
    have hU3 : aevalAeval x y U ≠ 0 := by intro e; simp [e] at hQuotient
    rw [hU, map_add, map_mul, map_sub, aevalAeval_C, aevalAeval_Y, aevalAeval_C, aeval_C, hV,
      map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C, hc, map_zero, zero_add] at h0
    refine ⟨-aeval x V * (aevalAeval x y U)⁻¹,
      mul_mem (neg_mem (hAB _ (by simpa using hpAux2 (C V)))) (hinv _ (hpAux2 U) hQuotient), ?_⟩
    field_simp
    linear_combination h0
  have hS1 : ∀ f ∈ A, ∃ c : k, ∃ f' ∈ B, f = algebraMap k L c + t * f' := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with h | h <;> rw [h]
      · exact ⟨a, 1, one_mem B, by rw [ht]; ring⟩
      · exact ⟨b, w, hwB, by rw [← hw]; ring⟩
    | algebraMap c => exact ⟨c, 0, zero_mem B, by rw [mul_zero, add_zero]⟩
    | add f g _ _ hf hg =>
      obtain ⟨c, f', hf', rfl⟩ := hf
      obtain ⟨d, g', hg', rfl⟩ := hg
      exact ⟨c + d, f' + g', add_mem hf' hg', by rw [map_add]; ring⟩
    | mul f g _ _ hf hg =>
      obtain ⟨c, f', hf', rfl⟩ := hf
      obtain ⟨d, g', hg', rfl⟩ := hg
      refine ⟨c * d, algebraMap k L c * g' + algebraMap k L d * f' + t * f' * g',
        add_mem (add_mem (mul_mem (B.algebraMap_mem c) hg') (mul_mem (B.algebraMap_mem d) hf'))
          (mul_mem (mul_mem hSumLe2 hf') hg'), by rw [map_mul]; ring⟩
  have hS2 : ∀ z ∈ B, ∃ c : k, ∃ z' ∈ B, z = algebraMap k L c + t * z' := by
    intro z hz
    obtain ⟨h, hhMem, hLower, hEvalZero5⟩ := (hPreserved2 z).1 hz
    obtain ⟨ch, h', hh', hh⟩ := hS1 h hhMem
    obtain ⟨cf, f', hf', hf⟩ := hS1 _ hEvalZero5
    have hch : algebraMap k L ch ≠ 0 := by
      rw [_root_.map_ne_zero]
      rintro rfl
      rw [hh, map_zero, zero_add, map_mul] at hLower
      exact ((mul_le_of_le_one_right' (hMatVec h' hh')).trans_lt hx).ne hLower
    have hAtZero : h ≠ 0 := by rintro rfl; simp at hLower
    refine ⟨cf / ch, (f' - algebraMap k L (cf / ch) * h') * h⁻¹,
      mul_mem (sub_mem hf' (mul_mem (B.algebraMap_mem _) hh')) (hinv h hhMem hLower), ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination algebraMap k L ch * hf - algebraMap k L cf * hh
  have hDvdInduction : ∀ n : ℕ, ∀ z ∈ B, z ≠ 0 → P.ord2 z < n → P.ord2 t ∣ P.ord2 z := by
    intro n
    induction n with
    | zero =>
      intro z hz _ hn
      have := (P.order_nonneg_iff_valuation_le_one2 z).2 (hMatVec z hz)
      omega
    | succ n ih =>
      intro z hz hZero hn
      obtain ⟨c, z', hz', rfl⟩ := hS2 z hz
      rcases eq_or_ne c 0 with rfl | hc
      · rw [map_zero, zero_add] at hZero hn ⊢
        have hScalarCondition : t ≠ 0 := left_ne_zero_of_mul hZero
        have hzPrime2 : z' ≠ 0 := right_ne_zero_of_mul hZero
        rw [P.order_mul3 hScalarCondition hzPrime2] at hn ⊢
        have := (P.order_pos_iff_valuation_lt_one hScalarCondition).2 hx
        exact dvd_add dvd_rfl (ih z' hz' hzPrime2 (by push_cast at hn; omega))
      · have hWitness : P.1 (algebraMap k L c + t * z') = 1 := by
          rw [P.1.map_eq_of_sub_lt (x := algebraMap k L c), P.2.2 c hc]
          rw [add_sub_cancel_left, map_mul, P.2.2 c hc]
          exact (mul_le_of_le_one_right' (hMatVec z' hz')).trans_lt hx
        simp [Place2.ord2, hWitness]
  have imported_bound_spec : ∀ z : L, z ≠ 0 → P.ord2 t ∣ P.ord2 z := by
    intro z hz
    have hmem : z ∈ adjoin k {x, y} := by rw [htop]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hmem
    have hs0 : s ≠ 0 := by rintro rfl; simp at hz
    have hr0 : r ≠ 0 := by rintro rfl; simp at hz
    have key : ∀ f ∈ A, f ≠ 0 → P.ord2 t ∣ P.ord2 f := fun f hf hfNeZero2 =>
      hDvdInduction ((P.ord2 f).toNat + 1) f (hAB f hf) hfNeZero2 (by push_cast; omega)
    rw [div_eq_mul_inv, P.order_mul3 hr0 (inv_ne_zero hs0), ← zpow_neg_one, P.order_zpow2]
    exact dvd_add (key r hr hr0) (dvd_mul_of_dvd_right (key s hs hs0) _)
  exact Int.eq_one_of_dvd_one ((P.order_nonneg_iff_valuation_le_one2 t).2 hx.le) (P.uniformizer_spec.2.1 ▸ imported_bound_spec _ P.uniformizer_spec.2.2)

end

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]
variable {x y : L} {G : k[X][Y]}

theorem IsRegularChartAt.ord_sub_ev_eq_one {P : Place2 k L} (h : IsRegularChartAt x y G P) (hG : G.Monic)
    (h0 : aevalAeval x y G = 0) (htop : adjoin k {x, y} = ⊤) :
    P.ord2 (x - algebraMap k L (P.ev x)) = 1 := by
  exact ord_sub_eq_one_of_smooth_point P (Place2.valuation_sub_ev_lt_one P h.1)
    (Place2.valuation_sub_ev_lt_one P (valuation_root_le_one_of_monic P hG h0 h.1)) h0 h.2 htop

theorem separating_and_order_zero_of_ord_one {P : Place2 k L} {a : k} (h : P.ord2 (x - algebraMap k L a) = 1) :
    IsSeparatingElement k x ∧ differentialOrder k x P = 0 := by
  have hScalarCondition : x - algebraMap k L a ≠ 0 := fun e => by simp [e, Place2.ord2] at h
  have hsep : IsSeparatingElement k (x - algebraMap k L a) :=
    ⟨transcendental_iff_not_constant.2 fun ⟨c, hc⟩ => by rw [← hc, P.order_algebraMap] at h; exact zero_ne_one h, separable_of_order_eq_one P h⟩
  have hd (z : L) : derivativeWrt k z x = derivativeWrt k z (x - algebraMap k L a) := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  refine ⟨(isSeparating_iff_derivative_ne_zero hsep).2 ?_, ?_⟩
  · rw [hd, derivative_self hsep]
    exact one_ne_zero
  · rw [differentialOrder, hd, (valuation_derivative_eq_sub_one P hScalarCondition (by rw [h]; simp)).2, h, sub_self]

theorem IsRegularChartAt.differentialOrder_eq_zero {P : Place2 k L} (h : IsRegularChartAt x y G P) (hG : G.Monic)
    (h0 : aevalAeval x y G = 0) (htop : adjoin k {x, y} = ⊤) : differentialOrder k x P = 0 :=
  (separating_and_order_zero_of_ord_one (h.ord_sub_ev_eq_one hG h0 htop)).2

end ArithmeticCore.FrobeniusProjectiveFiltration
