/- Reading edition
Develops valuation formulas for Gaussian rays and their germs, using dominant polynomial
coefficients to bound logarithmic derivatives and establish restriction and finiteness
properties for atlases.
-/

import P.Arithmetic.A.AtlasAndRadiusGraphReductions

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open ArithmeticCore.ValuationComplexes Classical
namespace RadiusTransitions

theorem exists_nonzero_norm_between_and_one (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x : PadicAlgCl p, x ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨t, hPos12, htLower⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM' : max M 0 < 1 := max_lt hM one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hPos12 hM'
  have hnNonneg : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [pow_zero] at hn
      linarith
    · exact h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t hnNonneg
  have hyAux3 : ‖y‖ ^ n = ‖t‖ := by rw [← norm_pow, hy]
  have h1 : max M 0 < ‖y‖ := lt_of_pow_lt_pow_left₀ n (norm_nonneg y) (hyAux3 ▸ hn)
  have h2 : ‖y‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := n) (not_lt.mp h)
    linarith
  exact ⟨y, norm_pos_iff.mp (lt_of_le_of_lt (le_max_right _ _) h1),
    lt_of_le_of_lt (le_max_left _ _) h1, h2⟩

theorem exists_two_norms_between_and_one (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x y : PadicAlgCl p, x ≠ 0 ∧ y ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < ‖y‖ ∧ ‖y‖ < 1 := by
  obtain ⟨x, hx, hMatrixAux, hx1⟩ := exists_nonzero_norm_between_and_one p M hM
  obtain ⟨y, hy, hxy, hy1⟩ := exists_nonzero_norm_between_and_one p ‖x‖ hx1
  exact ⟨x, y, hx, hy, hMatrixAux, hxy, hy1⟩

theorem admissible_zero_of_norm_between {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : AdmissibleRadius c 0 x :=
  ⟨Or.inr rfl, hx, hx1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hcx⟩

theorem admissible_div_of_norm_between {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hc : c ≠ 0) (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : AdmissibleRadius c 0 (c / x) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨Or.inr rfl, div_ne_zero hc hx, ?_, ?_⟩
  · rw [norm_div, div_lt_one hxp]
    exact hcx
  · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ hxp]
    exact mul_lt_of_lt_one_right hcp hx1

theorem eq_lex_dim_neg_order (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, -secondaryOrder γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem le_iff_dim_or_order (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ ≤ δ ↔ size2 γ < size2 δ ∨ (size2 γ = size2 δ ∧ secondaryOrder δ ≤ secondaryOrder γ) := by
  rw [eq_lex_dim_neg_order γ hγ, eq_lex_dim_neg_order δ hδ, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [neg_le_neg_iff]
  rw [← eq_lex_dim_neg_order γ hγ, ← eq_lex_dim_neg_order δ hδ]

theorem ray_value_z_eq_radius {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (ρ : PadicAlgCl p) (h : AdmissibleRadius c 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h1 := H.coneMetricMatrix 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one, map_div₀] at h1
  have hNonzero : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h.2.1
  exact (div_eq_one_iff_eq hNonzero).mp h1

theorem exists_deriv_ray_monomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (hs : H.normalizedField) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∀ ρ, AdmissibleRadius c 0 ρ →
      H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
  obtain ⟨κ, hκ, hst⟩ := hs
  refine ⟨κ, hκ, fun ρ hρ => ?_⟩
  have h1 := hst 0 ρ hρ
  set q := algebraMap (PadicAlgCl p) F κ * (if c = 0 then 1 else z) with hq
  have hvAux : H.v 0 ρ q =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
    rw [hq, map_mul (algebraMap (PadicAlgCl p) F), (H.v 0 ρ).map_mul, (H.v 0 ρ).map_mul]
    congr 1
    split_ifs
    · simp
    · rw [pow_one, ray_value_z_eq_radius H ρ hρ]
  have h2 : H.v 0 ρ (D z / q) = 1 := by
    have := Valuation.map_add_eq_of_lt_right (H.v 0 ρ) (x := D z / q - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  have hqPos2 : H.v 0 ρ q ≠ 0 := by
    rw [hvAux, Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr
      (mul_ne_zero hκ (pow_ne_zero _ hρ.2.1))
  rw [map_div₀, div_eq_one_iff_eq hqPos2] at h2
  rw [h2, hvAux]

theorem germ_order_of_ray_monomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (κ : PadicAlgCl p) (hκ : κ ≠ 0) (k : ℕ)
    (hg : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ k))) :
    secondaryOrder (w g) = if b then (k : ℤ) else -(k : ℤ) := by
  obtain ⟨hb, hGerm3⟩ := hw
  have hlg : ∀ ρ, AdmissibleRadius c 0 ρ → size2 (H.v 0 ρ g) = Real.log ‖κ‖ + k * Real.log ‖ρ‖ := by
    intro ρ hρ
    rw [hg ρ hρ, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hκ)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ.2.1)), Real.log_pow]
  obtain ⟨x0, hx0, hCoeffSpec10, hProdAux5⟩ := exists_nonzero_norm_between_and_one p ‖c‖ H.thin
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg x0 (admissible_zero_of_norm_between hx0 hCoeffSpec10 hProdAux5)
    rw [map_zero, eq_comm, Valuation.zero_iff] at this
    exact (mul_ne_zero hκ (pow_ne_zero _ hx0))
      ((map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mp this)
  obtain ⟨r, hr1, hr⟩ := hGerm3 g hg0
  obtain ⟨x, y, hx, hy, hMatrixAux, hxy, hy1⟩ := exists_two_norms_between_and_one p (max r ‖c‖) (max_lt hr1 H.thin)
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max r ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      size2 (w g) + (secondaryOrder (w g) : ℝ) * Real.log ‖x‖ =
        Real.log ‖κ‖ + (if b then 0 else k * Real.log ‖c‖) +
          (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hrx : r < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) h1
    cases b
    · have hc := hb rfl
      have hadm := admissible_div_of_norm_between hc hx hcx h2
      have e := hr (c / x) hadm
        (by simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc]; exact hrx)
      simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc] at e ⊢
      rw [← e, hlg _ hadm, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx)]
      push_cast
      ring
    · have hadm := admissible_zero_of_norm_between hx hcx h2
      have e := hr x hadm (by simp only [ite_true]; exact hrx)
      simp only [ite_true] at e ⊢
      rw [← e, hlg _ hadm]
      simp
  have e1 := key x hx hMatrixAux (hxy.trans hy1)
  have e2 := key y hy (hMatrixAux.trans hxy) hy1
  have hlog : Real.log ‖x‖ < Real.log ‖y‖ := Real.log_lt_log (norm_pos_iff.mpr hx) hxy
  have h3 : ((secondaryOrder (w g) : ℝ) - (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ)) *
      (Real.log ‖x‖ - Real.log ‖y‖) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp h3 with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h) hlog.ne

theorem germ_le_of_ray_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g h : F) (hle : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ g ≤ H.v 0 ρ h) : w g ≤ w h := by
  obtain ⟨hb, hGerm3⟩ := hw
  obtain ⟨x0, hx0, hCoeffSpec10, hProdAux5⟩ := exists_nonzero_norm_between_and_one p ‖c‖ H.thin
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_le
  by_cases hh : h = 0
  · exfalso
    have := hle x0 (admissible_zero_of_norm_between hx0 hCoeffSpec10 hProdAux5)
    rw [hh, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hg this
  obtain ⟨hFlatRep, hgSpec11, hLogEq⟩ := hGerm3 g hg
  obtain ⟨limitForm, hhSpec, hRingAux⟩ := hGerm3 h hh
  have hM1 : max (max hFlatRep limitForm) ‖c‖ < 1 := max_lt (max_lt hgSpec11 hhSpec) H.thin
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max (max hFlatRep limitForm) ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      size2 (w g) + (secondaryOrder (w g) : ℝ) * Real.log ‖x‖ ≤ size2 (w h) + (secondaryOrder (w h) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hgx : hFlatRep < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    have hhx : limitForm < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
    obtain ⟨ρ, hρ, hRhoX⟩ : ∃ ρ, AdmissibleRadius c 0 ρ ∧ (if b then ρ else c / ρ) = x := by
      cases b
      · refine ⟨c / x, admissible_div_of_norm_between (hb rfl) hx hcx h2, ?_⟩
        simp only [Bool.false_eq_true, ite_false]
        exact div_div_cancel₀ (hb rfl)
      · exact ⟨x, admissible_zero_of_norm_between hx hcx h2, by simp⟩
    have eg := hLogEq ρ hρ (by rw [hRhoX]; exact hgx)
    have hEq8 := hRingAux ρ hρ (by rw [hRhoX]; exact hhx)
    rw [hRhoX] at eg hEq8
    rw [← eg, ← hEq8]
    have hValG : H.v 0 ρ g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have hValH : H.v 0 ρ h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
    rcases (le_iff_dim_or_order _ _ hValG hValH).mp (hle ρ hρ) with h3 | ⟨h3, _⟩
    · exact h3.le
    · exact h3.le
  have hGauge : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hHtBound : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [le_iff_dim_or_order _ _ hGauge hHtBound]
  rcases lt_trichotomy (size2 (w g)) (size2 (w h)) with h3 | h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, ?_⟩
    by_contra h4
    obtain ⟨x, hx, hMatrixAux, hx1⟩ := exists_nonzero_norm_between_and_one p _ hM1
    have hs : Real.log ‖x‖ < 0 := Real.log_neg (norm_pos_iff.mpr hx) hx1
    have h5 := key x hx hMatrixAux hx1
    have h6 : (0 : ℝ) < (secondaryOrder (w h) : ℝ) - secondaryOrder (w g) := by
      have : secondaryOrder (w g) < secondaryOrder (w h) := not_le.mp h4
      exact sub_pos.mpr (by exact_mod_cast this)
    have h7 := mul_neg_of_pos_of_neg h6 hs
    rw [sub_mul] at h7
    linarith
  · exfalso
    set d := size2 (w g) - size2 (w h) with hd
    set e := |(secondaryOrder (w h) : ℝ) - secondaryOrder (w g)| with he
    have hdNonneg : 0 < d := sub_pos.mpr h3
    have he0 : 0 ≤ e := abs_nonneg _
    have hqPos2 : 0 < d / (e + 1) := div_pos hdNonneg (by linarith)
    have hExp : Real.exp (-(d / (e + 1))) < 1 :=
      (Real.exp_lt_exp.mpr (show -(d / (e + 1)) < 0 by linarith)).trans_eq Real.exp_zero
    obtain ⟨x, hx, hMatrixAux, hx1⟩ := exists_nonzero_norm_between_and_one p _ (max_lt hM1 hExp)
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hs : Real.log ‖x‖ < 0 := Real.log_neg hxp hx1
    have hs1 : -(d / (e + 1)) < Real.log ‖x‖ :=
      (Real.lt_log_iff_exp_lt hxp).mpr (lt_of_le_of_lt (le_max_right _ _) hMatrixAux)
    have h5 := key x hx (lt_of_le_of_lt (le_max_left _ _) hMatrixAux) hx1
    have h6 : d ≤ ((secondaryOrder (w h) : ℝ) - secondaryOrder (w g)) * Real.log ‖x‖ := by
      rw [hd, sub_mul]
      linarith
    have h7 : ((secondaryOrder (w h) : ℝ) - secondaryOrder (w g)) * Real.log ‖x‖ ≤ e * -Real.log ‖x‖ := by
      rw [he, ← abs_of_neg hs, ← abs_mul]
      exact le_abs_self _
    have hAuxBound : e * -Real.log ‖x‖ ≤ e * (d / (e + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    have hGrowth : e * (d / (e + 1)) < d := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

theorem germ_pairing_and_drop_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (i : A.I) (b : Bool) (w : Valuation F Γ) (hw : (A.H i).Germ b w) :
    A.IsOddRayValuation (i, 0) w ∧ A.drop (i, 0) w ≤ if A.c i = 0 then 1 else 0 := by
  have hz := germ_order_of_ray_monomial (A.H i) b w hw (A.z i) 1 one_ne_zero 1
    (fun ρ hρ => by rw [ray_value_z_eq_radius _ ρ hρ, one_mul, pow_one])
  obtain ⟨κ, hκ, hKappaLe12⟩ := exists_deriv_ray_monomial (A.H i) (A.one4 i)
  have hDz := germ_order_of_ray_monomial (A.H i) b w hw (D (A.z i)) κ hκ _ hKappaLe12
  refine ⟨⟨Or.inr rfl, ?_, fun g h hle => germ_le_of_ray_le (A.H i) b w hw g h hle⟩, ?_⟩
  · simp only [map_zero, sub_zero]
    rw [hz]
    cases b
    · simp
    · simp
  · unfold SquareStepRayCover.drop
    simp only [map_zero, sub_zero]
    rw [hz, hDz]
    by_cases hc : A.c i = 0
    · cases b
      · exact absurd hc (hw.1 rfl)
      · simp [hc]
    · cases b <;> simp [hc]

theorem eq_of_dim_and_order (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (size2 x, -secondaryOrder x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold size2 secondaryOrder
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem dim_of_lex2 (r : ℝ) (n : ℤ) :
    size2 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold size2
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem valuation_order_of_lex2 (r : ℝ) (n : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem dim_and_order_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  rw [eq_of_dim_and_order x hx, eq_of_dim_and_order y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, dim_of_lex2, valuation_order_of_lex2]
  exact ⟨trivial, by ring⟩

theorem le_iff_dim_lt_or_order_ge {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y ≤ secondaryOrder x) := by
  rw [eq_of_dim_and_order x hx, eq_of_dim_and_order y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [dim_of_lex2, valuation_order_of_lex2, neg_le_neg_iff]

theorem dim_and_order_one2 : size2 1 = 0 ∧ secondaryOrder 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, dim_of_lex2, valuation_order_of_lex2]
  simp

theorem dim_and_order_zero : size2 0 = 0 ∧ secondaryOrder 0 = 0 := by
  unfold size2 secondaryOrder
  simp

theorem le_one_iff_order_nonneg4 {x : Γ} (hx : x ≠ 0) (h0 : size2 x = 0) : x ≤ 1 ↔ 0 ≤ secondaryOrder x := by
  rw [le_iff_dim_lt_or_order_ge hx one_ne_zero, dim_and_order_one2.1, dim_and_order_one2.2, h0]
  simp

theorem eq_one_of_dim_order_zero4 {x : Γ} (hx : x ≠ 0) (h0 : size2 x = 0) (h1 : secondaryOrder x = 0) : x = 1 := by
  rw [eq_of_dim_and_order x hx, h0, h1, neg_zero]
  rfl

theorem place_value_const_eq_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine eq_one_of_dim_order_zero4 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc

theorem value_eq_one_of_sub_one_lt_one {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]

theorem value_multiset_prod_dim_order {F : Type} [Field F] (v : Valuation F Γ) (s : Multiset F)
    (hs : ∀ x ∈ s, v x ≠ 0) :
    v s.prod ≠ 0 ∧ size2 (v s.prod) = (s.map fun x => size2 (v x)).sum ∧
      secondaryOrder (v s.prod) = (s.map fun x => secondaryOrder (v x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [dim_and_order_one2]
  | cons a s ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, map_mul, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons, (dim_and_order_mul ha h0).1, (dim_and_order_mul ha h0).2, h1, h2]
    exact ⟨mul_ne_zero ha h0, rfl, rfl⟩

theorem aeval_eq_leading_coeff_mul_roots {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp

theorem sum_eq_indicator_eq_count {K : Type} [DecidableEq K] (s : Multiset K) (a : K) :
    (s.map fun α => if α = a then (1 : ℤ) else 0).sum = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem order_z_sub_const {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) {a : PadicAlgCl p} (ha : InOpenDiscOrAnnulus c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      secondaryOrder (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨hLabelBound, h1⟩ := H.place a ha
  have hNonzero : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, dim_and_order_zero.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [hNonzero, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((le_one_iff_order_nonneg4 hNonzero (hLabelBound.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, dim_and_order_one2.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      place_value_const_eq_one hLabelBound (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, dim_and_order_one2.2⟩

theorem order_aeval_eq_root_count {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) {a : PadicAlgCl p} (ha : InOpenDiscOrAnnulus c a) (P : Polynomial (PadicAlgCl p))
    (hP : P ≠ 0) :
    H.u a (Polynomial.aeval z P) ≠ 0 ∧ secondaryOrder (H.u a (Polynomial.aeval z P)) = P.roots.count a := by
  have hLabelBound := (H.place a ha).1
  have hl : H.u a (algebraMap (PadicAlgCl p) F P.leadingCoeff) = 1 :=
    place_value_const_eq_one hLabelBound (Polynomial.leadingCoeff_ne_zero.2 hP)
  obtain ⟨h0, -, h2⟩ := value_multiset_prod_dim_order (H.u a)
    (P.roots.map fun α => z - algebraMap (PadicAlgCl p) F α) (by
      intro x hx
      obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (order_z_sub_const H ha α).1)
  rw [aeval_eq_leading_coeff_mul_roots, map_mul, hl, one_mul]
  refine ⟨h0, ?_⟩
  rw [h2, Multiset.map_map, ← sum_eq_indicator_eq_count]
  congr 1
  exact Multiset.map_congr rfl fun α _ => (order_z_sub_const H ha α).2

theorem ray_dim_const_eq_log_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      size2 (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem ray_const_lt_of_norm_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (ray_dim_const_eq_log_norm H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [le_iff_dim_lt_or_order_ge (ray_dim_const_eq_log_norm H a ρ ht).1 (ray_dim_const_eq_log_norm H a ρ hs).1,
    (ray_dim_const_eq_log_norm H a ρ ht).2, (ray_dim_const_eq_log_norm H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem disc_value_z_eq_radius {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z 0) {ρ : PadicAlgCl p} (hρ : AdmissibleRadius 0 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h := H.coneMetricMatrix 0 ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_zero, sub_zero, map_div₀] at h
  have hNonzero := (ray_dim_const_eq_log_norm H 0 ρ hρ.2.1).1
  exact (div_eq_one_iff_eq hNonzero).1 h

theorem disc_value_z_sub_const {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z 0) {ρ : PadicAlgCl p} (hρ : AdmissibleRadius 0 0 ρ) (α : PadicAlgCl p) :
    (‖α‖ < ‖ρ‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ∧
    (‖ρ‖ < ‖α‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F α)) := by
  have hz := disc_value_z_eq_radius H hρ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hz]; exact ray_const_lt_of_norm_lt H 0 ρ h), hz]
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hz]; exact ray_const_lt_of_norm_lt H 0 ρ h)]

theorem eventual_dim_prod_linear_factors {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z 0) (s : Multiset (PadicAlgCl p)) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, AdmissibleRadius 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ≠ 0 ∧
      size2 (H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) =
        A + ((s.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, by norm_num, 0, fun ρ _ _ => ?_⟩
    simp [dim_and_order_one2]
  | cons α s ih =>
    obtain ⟨R, hR, A, h⟩ := ih
    by_cases hα : ‖α‖ < 1
    · refine ⟨max R ‖α‖, max_lt hR hα, A, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ (lt_of_le_of_lt (le_max_left _ _) hr)
      have hf := (disc_value_z_sub_const H hρ α).1 (lt_of_le_of_lt (le_max_right _ _) hr)
      have hc := ray_dim_const_eq_log_norm H 0 ρ hρ.2.1
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_pos (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        Multiset.card_cons, (dim_and_order_mul hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      push_cast
      ring
    · refine ⟨R, hR, A + Real.log ‖α‖, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ hr
      have hlt : ‖ρ‖ < ‖α‖ := lt_of_lt_of_le hρ.2.2.1 (not_lt.1 hα)
      have hα0 : α ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg ρ))
      have hf := (disc_value_z_sub_const H hρ α).2 hlt
      have hc := ray_dim_const_eq_log_norm H 0 ρ hα0
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_neg (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        (dim_and_order_mul hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      ring

theorem eventual_dim_aeval_of_root_count {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : Hypotheses2 D z 0) (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, AdmissibleRadius 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (Polynomial.aeval z P) ≠ 0 ∧
      size2 (H.v 0 ρ (Polynomial.aeval z P)) =
        A + ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  obtain ⟨R, hR, A, h⟩ := eventual_dim_prod_linear_factors H P.roots
  refine ⟨R, hR, Real.log ‖P.leadingCoeff‖ + A, fun ρ hρ hr => ?_⟩
  obtain ⟨h0, h1⟩ := h ρ hρ hr
  have hc := ray_dim_const_eq_log_norm H 0 ρ (Polynomial.leadingCoeff_ne_zero.2 hP)
  rw [aeval_eq_leading_coeff_mul_roots, map_mul, (dim_and_order_mul hc.1 h0).1, hc.2, h1]
  exact ⟨mul_ne_zero hc.1 h0, by ring⟩

theorem exists_two_radii_below_one (p : ℕ) [Fact p.Prime] (R : ℝ) (hR : R < 1) :
    ∃ ρ σ : PadicAlgCl p, R < ‖ρ‖ ∧ ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < 1 ∧ ρ ≠ 0 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM : max R 0 < 1 := max_lt hR one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hM
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hNormPow : ‖ρ‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, hρ]
  have hRhoPos : ρ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (Nat.succ_ne_zero n)] at hNormPow; linarith
  have hRhoPos2 : 0 < ‖ρ‖ := norm_pos_iff.2 hRhoPos
  have hRhoIneq : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ (n + 1) := one_le_pow₀ (not_lt.1 h)
    linarith
  have hRhoAux : max R 0 < ‖ρ‖ := by
    by_contra h
    have h1 : ‖ρ‖ ^ (n + 1) ≤ (max R 0) ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h) _
    have h2 : (max R 0) ^ (n + 1) ≤ (max R 0) ^ n :=
      pow_le_pow_of_le_one (le_max_right _ _) hM.le (Nat.le_succ n)
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
  have hNormSq10 : ‖σ‖ * ‖σ‖ = ‖ρ‖ := by rw [← norm_mul, ← pow_two, hσ]
  have hStrictPos : 0 < ‖σ‖ := by
    rcases (norm_nonneg σ).lt_or_eq with h | h
    · exact h
    · rw [← h] at hNormSq10; linarith
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, lt_of_le_of_lt (le_max_left _ _) hRhoAux, ?_, hσ1, hRhoPos⟩
  nlinarith

theorem disc_germ_order_nonneg {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c)
    (hc : c = 0) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : ∀ a, InOpenDiscOrAnnulus c a → H.u a g ≤ 1) : 0 ≤ secondaryOrder (w g) := by
  subst hc
  by_cases hStepAux5 : g = 0
  · rw [hStepAux5, map_zero, dim_and_order_zero.2]
  obtain ⟨P, Q, h1, h2⟩ := H.split g hStepAux5
  obtain ⟨r, hr1, hr⟩ := hw.2 g hStepAux5
  have hadm : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → AdmissibleRadius 0 0 ρ := fun ρ h0 h1 =>
    ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg ρ)]; exact norm_pos_iff.2 h0⟩
  have hWitness : ∀ ρ, AdmissibleRadius 0 0 ρ → Polynomial.aeval z P ≠ 0 ∧ Polynomial.aeval z Q ≠ 0 ∧
      H.v 0 ρ g * H.v 0 ρ (Polynomial.aeval z Q) = H.v 0 ρ (Polynomial.aeval z P) := by
    intro ρ hρ
    have e1 := value_eq_one_of_sub_one_lt_one _ (h1 0 ρ hρ)
    have hP0 : Polynomial.aeval z P ≠ 0 := by
      intro h0; rw [h0, div_zero, map_zero] at e1; exact zero_ne_one e1
    have hQNonneg : Polynomial.aeval z Q ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_div, map_zero] at e1; exact zero_ne_one e1
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hP0)] at e1
    exact ⟨hP0, hQNonneg, e1⟩
  obtain ⟨hRhoPositive, hSigmaNonneg, -, hP0Spec, hSigmaOneNe, hVar2⟩ := exists_two_radii_below_one p 0 one_pos
  obtain ⟨hPz, hQz, -⟩ := hWitness hRhoPositive (hadm hRhoPositive hVar2 (hP0Spec.trans hSigmaOneNe))
  have hP : P ≠ 0 := by rintro rfl; exact hPz (map_zero _)
  have hQ : Q ≠ 0 := by rintro rfl; exact hQz (map_zero _)
  have hu : ∀ a, InOpenDiscOrAnnulus 0 a →
      secondaryOrder (H.u a (Polynomial.aeval z Q)) ≤ secondaryOrder (H.u a (Polynomial.aeval z P)) := by
    intro a ha
    obtain ⟨t, ht, ht'⟩ := h2 a ha
    have hLabelBound := (H.place a ha).1
    have h1t : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h0
      have : t = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc1 := place_value_const_eq_one hLabelBound h1t
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - algebraMap (PadicAlgCl p) F t) +
          algebraMap (PadicAlgCl p) F (1 + t) := by
      rw [map_add, map_one]; ring
    have e1 : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc1]; exact ht'), hc1]
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hPz)] at e1
    have hg0 : H.u a g ≠ 0 := (Valuation.ne_zero_iff _).2 hStepAux5
    have hQNonneg := (order_aeval_eq_root_count H.toHypotheses2 ha Q hQ).1
    have hs := (dim_and_order_mul hg0 hQNonneg).2
    rw [e1] at hs
    have hValuationEq := (le_one_iff_order_nonneg4 hg0 (hLabelBound.1 g)).1 (hg a ha)
    linarith
  have hle : (Q.roots.filter fun α => ‖α‖ < 1) ≤ (P.roots.filter fun α => ‖α‖ < 1) := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · have ha' : InOpenDiscOrAnnulus 0 a := ⟨ha, Or.inl rfl⟩
      have := hu a ha'
      rw [(order_aeval_eq_root_count H.toHypotheses2 ha' Q hQ).2, (order_aeval_eq_root_count H.toHypotheses2 ha' P hP).2] at this
      exact_mod_cast this
    · exact le_rfl
  have hcard := Multiset.card_le_card hle
  obtain ⟨boundedAbelianWeightRepresentation, hAction, AP, hP'⟩ := eventual_dim_aeval_of_root_count H.toHypotheses2 P hP
  obtain ⟨BoundedDescendedSections, hDiscNeZero2, closureRing, hQ'⟩ := eventual_dim_aeval_of_root_count H.toHypotheses2 Q hQ
  have key : ∀ t : PadicAlgCl p, max r (max boundedAbelianWeightRepresentation BoundedDescendedSections) < ‖t‖ → ‖t‖ < 1 →
      t ≠ 0 → size2 (w g) + secondaryOrder (w g) * Real.log ‖t‖ = AP - closureRing +
        (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
          ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ)) * Real.log ‖t‖ := by
    intro t ht htLower t0
    have hr' : r < ‖t‖ := lt_of_le_of_lt (le_max_left _ _) ht
    have hNormGt : boundedAbelianWeightRepresentation < ‖t‖ :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
    have hNormGtSections : BoundedDescendedSections < ‖t‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
    have hPowAux4 := hadm t t0 htLower
    obtain ⟨-, -, e⟩ := hWitness t hPowAux4
    obtain ⟨hp0, hp1⟩ := hP' t hPowAux4 hNormGt
    obtain ⟨hqPos2, hqLower⟩ := hQ' t hPowAux4 hNormGtSections
    have hg0 : H.v 0 t g ≠ 0 := fun h0 => hp0 (by rw [← e, h0, zero_mul])
    have hm := (dim_and_order_mul hg0 hqPos2).1
    rw [e, hp1, hqLower] at hm
    have hGerm3 := hr t hPowAux4 (by rw [if_pos rfl]; exact hr')
    rw [if_pos rfl] at hGerm3
    linarith
  obtain ⟨ρ, σ, hR, hSigmaSpec6, hσ1, hRhoPos⟩ :=
    exists_two_radii_below_one p (max r (max boundedAbelianWeightRepresentation BoundedDescendedSections))
        (max_lt hr1 (max_lt hAction hDiscNeZero2))
  have hSigma : σ ≠ 0 := norm_pos_iff.1 ((norm_nonneg ρ).trans_lt hSigmaSpec6)
  have hKeyRho := key ρ hR (hSigmaSpec6.trans hσ1) hRhoPos
  have hKeySigma := key σ (hR.trans hSigmaSpec6) hσ1 hSigma
  have hlog : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log (norm_pos_iff.2 hRhoPos) hSigmaSpec6
  have hProdBound : ((secondaryOrder (w g) : ℝ) - (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
      ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ))) * (Real.log ‖σ‖ - Real.log ‖ρ‖) = 0 := by
    linear_combination hKeySigma - hKeyRho
  rcases mul_eq_zero.1 hProdBound with h | h
  · have hc' : ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ) ≤
        ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) := by exact_mod_cast hcard
    have : (0 : ℝ) ≤ (secondaryOrder (w g) : ℝ) := by linarith
    exact_mod_cast this
  · linarith

theorem disc_germ_bound_of_base_order_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (base : Set F) (i : A.I) (hc : A.c i = 0)
    (hz : ∀ a, InOpenDiscOrAnnulus (A.c i) a → ∀ g ∈ base, secondaryOrder ((A.H i).u a g) = 0) (w : Valuation F Γ)
    (hw : (A.H i).Germ true w) : A.HasOrderControlAwayFromBase base (i, 0) w :=
  ⟨{a | InOpenDiscOrAnnulus (A.c i) a}, fun b hb => ⟨hb, fun g hg => hz b hb g hg⟩,
    fun g hg => disc_germ_order_nonneg (A.H i) hc w hw g hg⟩

namespace rat_restricts_of_param_ne_zero

open Polynomial

def IsStrictlyDominant {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

def IsFirstMaxIndex {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  P.coeff k ≠ 0 ∧ (∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k) ∧
    ∀ n, n < k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

theorem eq_lex_dim_zero_of_order_zero {γ : Γ} (h : γ ≠ 0) (ho : secondaryOrder γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [secondaryOrder, dif_neg h, WithZero.unzero_coe] at ho
    omega
  simp only [size2, dif_neg h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem le_iff_dim_le_of_order_zero {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : secondaryOrder γ = 0) (h2 : secondaryOrder δ = 0) :
    γ ≤ δ ↔ size2 γ ≤ size2 δ := by
  have e1 := eq_lex_dim_zero_of_order_zero hγ h1
  have e2 := eq_lex_dim_zero_of_order_zero hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem base_indicator_le_iff_dim_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : DirectionalValuationSystem p (PadicAlgCl p) F D) (d : S.Dir) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : S.projectedUnitValuation x ≤ S.projectedUnitValuation y ↔ size2 (S.w d x) ≤ size2 (S.w d y) := by
  rw [le_iff_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (S.real2 x) (S.real2 y), ← S.size d x, ← S.size d y]

theorem coeff_shifted_euler_derivative {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (m : ℕ) :
    (X * derivative F - C e * F).coeff m = ((m : PadicAlgCl p) - e) * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

theorem shifted_euler_derivative_mul {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X])
    (e f : PadicAlgCl p) :
    X * derivative (F * G) - C (e + f) * (F * G) =
      (X * derivative F - C e * F) * G + F * (X * derivative G - C f * G) := by
  rw [derivative_mul, C_add]
  ring

theorem shifted_euler_derivative_pow_succ {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (n : ℕ) :
    X * derivative (F ^ (n + 1)) - C (((n : PadicAlgCl p) + 1) * e) * F ^ (n + 1) =
      C ((n : PadicAlgCl p) + 1) * F ^ n * (X * derivative F - C e * F) := by
  rw [derivative_pow_succ, C_mul]
  ring

theorem shifted_euler_monomial_pow_eq_zero {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k j : ℕ) :
    X * derivative ((C c * X ^ k) ^ j) -
      C ((j : PadicAlgCl p) * k) * (C c * X ^ k) ^ j = 0 := by
  ext m
  rw [coeff_shifted_euler_derivative, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul_X_pow, coeff_zero]
  split_ifs with h
  · subst h
    push_cast
    ring
  · ring

theorem const_mul_X_pow_pow {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k M : ℕ) :
    (C c * X ^ k) ^ M = C (c ^ M) * X ^ (k * M) := by
  rw [mul_pow, ← C_pow, ← pow_mul]

theorem coeff_mul_monomial_add {p : ℕ} [Fact p.Prime] (T : (PadicAlgCl p)[X]) (a : PadicAlgCl p)
    (e m : ℕ) : (T * (C a * X ^ e)).coeff (m + e) = T.coeff m * a := by
  rw [← mul_assoc, coeff_mul_X_pow, coeff_mul_C]

theorem coeff_euler_geometric_term_eq_zero {p : ℕ} [Fact p.Prime] (B : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M j : ℕ) (hj : j < M) :
    (B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j)).coeff (k * M) = 0 := by
  have key := shifted_euler_derivative_mul (B ^ (j + 1)) ((C c * X ^ k) ^ (M - 1 - j))
    (((j : PadicAlgCl p) + 1) * k) (((M - 1 - j : ℕ) : PadicAlgCl p) * k)
  rw [shifted_euler_derivative_pow_succ, shifted_euler_monomial_pow_eq_zero, mul_zero, add_zero] at key
  have hsum : ((j : PadicAlgCl p) + 1) * k + ((M - 1 - j : ℕ) : PadicAlgCl p) * k =
      ((k * M : ℕ) : PadicAlgCl p) := by
    have h1 : (M - 1 - j : ℕ) + (j + 1) = M := by omega
    have h2 : ((M - 1 - j : ℕ) : PadicAlgCl p) + ((j : PadicAlgCl p) + 1) = (M : PadicAlgCl p) := by
      exact_mod_cast h1
    push_cast
    linear_combination (k : PadicAlgCl p) * h2
  rw [hsum] at key
  have h0 := congrArg (fun F => F.coeff (k * M)) key
  rw [coeff_shifted_euler_derivative, sub_self, zero_mul] at h0
  have e2 : C ((j : PadicAlgCl p) + 1) * B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j) = C ((j : PadicAlgCl p) + 1) * (B ^ j *
        (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - j)) := by ring
  rw [e2, coeff_C_mul] at h0
  have hNonzero : ((j : PadicAlgCl p) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact (mul_eq_zero.1 h0.symm).resolve_left hNonzero

theorem coeff_neg_euler_geometric_sum_zero {p : ℕ} [Fact p.Prime] (B t G : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M : ℕ) (ht : t = X * derivative B - C (k : PadicAlgCl p) * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * (C c * X ^ k) ^ (M - 1 - i)) :
    (-t * G).coeff (k * M) = 0 := by
  rw [hG, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := coeff_euler_geometric_term_eq_zero B c k M i (Finset.mem_range.1 hi)
  have e : -t * (B ^ i * (C c * X ^ k) ^ (M - 1 - i)) =
      -(B ^ i * (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - i)) := by
    rw [ht]
    ring
  rw [e, coeff_neg, h, neg_zero]

theorem shifted_euler_geometric_identity {p : ℕ} [Fact p.Prime] (P D B t G : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (M : ℕ) (hD : X * derivative D - C e * D = 0) (hB : B = D - P)
    (ht : t = X * derivative B - C e * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * D ^ (M - 1 - i)) :
    (X * derivative P - C e * P) * D ^ M = P * (-t * G) - t * B ^ M := by
  have hg := geom_sum₂_mul B D M
  rw [← hG] at hg
  have hProd : t = -(X * derivative P - C e * P) := by
    rw [ht, hB, derivative_sub]
    linear_combination hD
  rw [hProd]
  linear_combination (X * derivative P - C e * P) * hg - ((X * derivative P - C e * P) * G) * hB

theorem norm_sum_le_of_forall_le {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 ≤ m) (h : ∀ i ∈ s, ‖f i‖ ≤ m) :
    ‖∑ i ∈ s, f i‖ ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_lt_of_forall_lt2 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 < m) (h : ∀ i ∈ s, ‖f i‖ < m) :
    ‖∑ i ∈ s, f i‖ < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem weighted_coeff_mul_le {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a)
    (hG : ∀ n, ‖G.coeff n‖ * r ^ n ≤ b) : ∀ n, ‖(F * G).coeff n‖ * r ^ n ≤ a * b := by
  intro n
  rw [coeff_mul, ← le_div_iff₀ (pow_pos hr n)]
  refine norm_sum_le_of_forall_le _ _ _ (div_nonneg (mul_nonneg ha hb) (pow_pos hr n).le) ?_
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ (pow_pos hr n), norm_mul, ← hx, pow_add]
  calc ‖F.coeff x.1‖ * ‖G.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
      = (‖F.coeff x.1‖ * r ^ x.1) * (‖G.coeff x.2‖ * r ^ x.2) := by ring
    _ ≤ a * b := mul_le_mul (hF _) (hG _) (by positivity) ha

theorem weighted_coeff_pow_le {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a) (m : ℕ) :
    ∀ n, ‖(F ^ m).coeff n‖ * r ^ n ≤ a ^ m := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact weighted_coeff_mul_le _ _ r hr _ _ (pow_nonneg ha m) ha ih hF

theorem weighted_coeff_monomial_le {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k : ℕ) (r : ℝ)
    (hr : 0 < r) : ∀ n, ‖(C c * X ^ k).coeff n‖ * r ^ n ≤ ‖c‖ * r ^ k := by
  intro n
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact le_rfl
  · rw [norm_zero, zero_mul]
    positivity

theorem exists_max_weighted_coeff {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r) :
    ∃ j, ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range (F.natDegree + 1))
    (fun n => ‖F.coeff n‖ * r ^ n) ⟨0, by simp⟩
  refine ⟨j, fun n => ?_⟩
  by_cases hn : n < F.natDegree + 1
  · exact hj n (Finset.mem_range.2 hn)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
    positivity

theorem dominant_weight_pos_and_max {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : IsStrictlyDominant P r k) :
    0 < ‖P.coeff k‖ * r ^ k ∧ ∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k := by
  refine ⟨lt_of_le_of_lt (by positivity) (hP (k + 1) (by omega)), fun n => ?_⟩
  rcases eq_or_ne n k with rfl | h
  · exact le_rfl
  · exact (hP n h).le

theorem mul_max_of_strictly_dominant {p : ℕ} [Fact p.Prime] (P F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (k j : ℕ) (hP : IsStrictlyDominant P r k)
    (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j) :
    (∀ n, ‖(P * F).coeff n‖ * r ^ n ≤ ‖(P * F).coeff (k + j)‖ * r ^ (k + j)) ∧
      ‖(P * F).coeff (k + j)‖ * r ^ (k + j) = (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
  obtain ⟨hπ, hle⟩ := dominant_weight_pos_and_max P r hr k hP
  have hUpperBound7 := weighted_coeff_mul_le P F r hr _ _ hπ.le (by positivity) hle hF
  have heq : ‖(P * F).coeff (k + j)‖ * r ^ (k + j) =
      (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
    rcases (show (0 : ℝ) ≤ ‖F.coeff j‖ * r ^ j by positivity).eq_or_lt with h0 | hμ
    · rw [← h0, mul_zero]
      exact le_antisymm (by simpa [← h0] using hUpperBound7 (k + j)) (by positivity)
    have hrk : 0 < r ^ (k + j) := pow_pos hr _
    have hmem : (k, j) ∈ Finset.HasAntidiagonal.antidiagonal (k + j) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hMainBound : ‖P.coeff k * F.coeff j‖ * r ^ (k + j) =
        (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
      rw [norm_mul, pow_add]
      ring
    have hRest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (k + j)).erase (k, j),
        P.coeff x.1 * F.coeff x.2‖ < ‖P.coeff k * F.coeff j‖ := by
      have hpos : 0 < ‖P.coeff k * F.coeff j‖ := by
        rw [← mul_lt_mul_iff_of_pos_right hrk, zero_mul, hMainBound]
        positivity
      refine norm_sum_lt_of_forall_lt2 _ _ _ hpos fun x hx => ?_
      obtain ⟨hNonzero5, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 ≠ k := by
        intro h
        apply hNonzero5
        ext
        · exact h
        · simp only
          omega
      rw [← mul_lt_mul_iff_of_pos_right hrk, hMainBound, norm_mul, ← hx, pow_add]
      calc ‖P.coeff x.1‖ * ‖F.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
          = (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff x.2‖ * r ^ x.2) := by ring
        _ ≤ (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff j‖ * r ^ j) :=
          mul_le_mul_of_nonneg_left (hF _) (by positivity)
        _ < (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) :=
          mul_lt_mul_of_pos_right (hP _ h1) hμ
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hRest.ne', max_eq_left hRest.le, hMainBound]
  exact ⟨fun n => heq ▸ hUpperBound7 n, heq⟩

theorem exists_uniform_dominance_ratio {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : IsStrictlyDominant P r k) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k) := by
  have hπ := (dominant_weight_pos_and_max P r hr k hP).1
  by_cases hs : ((Finset.range (P.natDegree + 1)).erase k).Nonempty
  · obtain ⟨n0, hnNonneg, hmax⟩ := Finset.exists_max_image _ (fun n => ‖P.coeff n‖ * r ^ n) hs
    have hNeK : n0 ≠ k := Finset.ne_of_mem_erase hnNonneg
    refine ⟨(‖P.coeff n0‖ * r ^ n0) / (‖P.coeff k‖ * r ^ k), by positivity,
      (div_lt_one hπ).2 (hP n0 hNeK), fun n hn => ?_⟩
    rw [div_mul_cancel₀ _ hπ.ne']
    by_cases hn' : n < P.natDegree + 1
    · exact hmax n (Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
      positivity
  · refine ⟨0, le_refl _, one_pos, fun n hn => ?_⟩
    rw [zero_mul]
    by_cases hn' : n < P.natDegree + 1
    · exact absurd ⟨n, Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩⟩ hs
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]

theorem remainder_and_euler_coeff_le {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) :
    (∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) ∧
      ∀ n, ‖(X * derivative (C (P.coeff k) * X ^ k - P) -
        C (k : PadicAlgCl p) * (C (P.coeff k) * X ^ k - P)).coeff n‖ * r ^ n ≤
          δ * (‖P.coeff k‖ * r ^ k) := by
  have h1 : ∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤
      δ * (‖P.coeff k‖ * r ^ k) := by
    intro n
    rw [coeff_sub, coeff_C_mul_X_pow]
    split_ifs with hn
    · subst hn
      rw [sub_self, norm_zero, zero_mul]
      positivity
    · rw [zero_sub, norm_neg]
      exact h n hn
  refine ⟨h1, fun n => ?_⟩
  rw [coeff_shifted_euler_derivative, norm_mul]
  have hn1 : ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ ≤ 1 := by
    have e : (n : PadicAlgCl p) - (k : PadicAlgCl p) = (((n : ℤ) - k : ℤ) : PadicAlgCl p) := by
      push_cast
      ring
    rw [e]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  calc _ = ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ *
        (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by ring
    _ ≤ 1 * (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      exact h1 n

theorem wronskian_bound_of_strict_dominance {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : IsStrictlyDominant P r k) (hQ : IsStrictlyDominant Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  obtain ⟨σ, hσ⟩ : ∃ σ : PadicAlgCl p, σ = (k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ :=
    ⟨_, rfl⟩
  rw [← hσ]
  rcases eq_or_ne σ 0 with hSigma | hSigma
  · refine ⟨0, ?_⟩
    rw [hSigma, norm_zero, zero_mul, zero_mul]
    positivity
  have hStrictPos : 0 < ‖σ‖ := norm_pos_iff.2 hSigma
  obtain ⟨hImageSpec2, hMemP2⟩ := dominant_weight_pos_and_max P r hr k hP
  obtain ⟨hAlgebraic3, hIdealLe5⟩ := dominant_weight_pos_and_max Q r hr k' hQ
  obtain ⟨hDeltaBound4, hδ1, hDeltaLeOne5, hdP⟩ := exists_uniform_dominance_ratio P r hr k hP
  obtain ⟨pairDerivations, hδ2, hDeltaLt, hDvd2⟩ := exists_uniform_dominance_ratio Q r hr k' hQ
  have hMaxLt2 : max hDeltaBound4 pairDerivations < 1 := max_lt hDeltaLeOne5 hDeltaLt
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hStrictPos hMaxLt2
  have hDeltaNonneg : 0 ≤ max hDeltaBound4 pairDerivations := le_max_of_le_left hδ1
  obtain ⟨hbData, htP⟩ := remainder_and_euler_coeff_le P r hr k _ hDeltaNonneg fun n hn =>
    (hdP n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hImageSpec2.le)
  obtain ⟨hqAux5, hLocalAux4⟩ := remainder_and_euler_coeff_le Q r hr k' _ hDeltaNonneg fun n hn =>
    (hDvd2 n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hAlgebraic3.le)
  obtain ⟨δ, hDeltaDiv⟩ : ∃ x : ℝ, x = max hDeltaBound4 pairDerivations := ⟨_, rfl⟩
  rw [← hDeltaDiv] at hM hDeltaNonneg hMaxLt2 hbData htP hqAux5 hLocalAux4
  obtain ⟨hPiMem12, hPDef5⟩ : ∃ x : ℝ, x = ‖P.coeff k‖ * r ^ k := ⟨_, rfl⟩
  rw [← hPDef5] at hImageSpec2 hMemP2 hbData htP ⊢
  obtain ⟨πQ, hQDef2⟩ : ∃ x : ℝ, x = ‖Q.coeff k'‖ * r ^ k' := ⟨_, rfl⟩
  rw [← hQDef2] at hAlgebraic3 hIdealLe5 hqAux5 hLocalAux4 ⊢
  obtain ⟨JetPolyRing, hDBound3⟩ : ∃ D, D = C (P.coeff k) * X ^ k := ⟨_, rfl⟩
  obtain ⟨galoisClosedDescent, hDAux7⟩ : ∃ D, D = C (Q.coeff k') * X ^ k' := ⟨_, rfl⟩
  rw [← hDBound3] at hbData htP
  rw [← hDAux7] at hqAux5 hLocalAux4
  obtain ⟨UniformStatement, hBTau⟩ : ∃ B, B = JetPolyRing - P := ⟨_, rfl⟩
  obtain ⟨basisL, hBSub⟩ : ∃ B, B = galoisClosedDescent - Q := ⟨_, rfl⟩
  rw [← hBTau] at hbData htP
  rw [← hBSub] at hqAux5 hLocalAux4
  obtain ⟨eval_monomial_sum_zero_iff, hTPDef⟩ : ∃ t, t = X * derivative UniformStatement - C (k :
      PadicAlgCl p) * UniformStatement := ⟨_, rfl⟩
  obtain ⟨bound_mul_of_mem_span_pow, hTQDef⟩ : ∃ t, t = X * derivative basisL - C (k' : PadicAlgCl p) * basisL := ⟨_, rfl⟩
  rw [← hTPDef] at htP
  rw [← hTQDef] at hLocalAux4
  obtain ⟨GP, hG3⟩ : ∃ G, G = ∑ i ∈ Finset.range M, UniformStatement ^ i * JetPolyRing ^ (M - 1 - i) := ⟨_, rfl⟩
  obtain ⟨padicGL, hQBound12⟩ : ∃ G, G = ∑ i ∈ Finset.range M, basisL ^ i * galoisClosedDescent ^ (M - 1 - i) := ⟨_, rfl⟩
  have hkLe4 : X * derivative JetPolyRing - C (k : PadicAlgCl p) * JetPolyRing = 0 := by
    have h := shifted_euler_monomial_pow_eq_zero (P.coeff k) k 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [hDBound3]
    exact h
  have hQAux4 : X * derivative galoisClosedDescent - C (k' : PadicAlgCl p) * galoisClosedDescent = 0 := by
    have h := shifted_euler_monomial_pow_eq_zero (Q.coeff k') k' 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [hDAux7]
    exact h
  have hPApprox3 := shifted_euler_geometric_identity P JetPolyRing UniformStatement eval_monomial_sum_zero_iff GP (k :
      PadicAlgCl p) M hkLe4 hBTau hTPDef hG3
  have hQApprox3 := shifted_euler_geometric_identity Q galoisClosedDescent basisL bound_mul_of_mem_span_pow padicGL (k' :
      PadicAlgCl p) M hQAux4 hBSub hTQDef hQBound12
  have hCoeffPZero : (-eval_monomial_sum_zero_iff * GP).coeff (k * M) = 0 :=
    coeff_neg_euler_geometric_sum_zero UniformStatement eval_monomial_sum_zero_iff GP (P.coeff k) k M hTPDef (by rw [hG3, hDBound3])
  have hCoeffQZero : (-bound_mul_of_mem_span_pow * padicGL).coeff (k' * M) = 0 :=
    coeff_neg_euler_geometric_sum_zero basisL bound_mul_of_mem_span_pow padicGL (Q.coeff k') k' M hTQDef (by rw [hQBound12, hDAux7])
  obtain ⟨Z, hDataZ⟩ : ∃ Z, Z = (-eval_monomial_sum_zero_iff * GP) * galoisClosedDescent ^ M -
      (-bound_mul_of_mem_span_pow * padicGL) * JetPolyRing ^ M +
      C σ * (JetPolyRing ^ M * galoisClosedDescent ^ M) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = -(Q * galoisClosedDescent ^ M * (eval_monomial_sum_zero_iff * UniformStatement ^ M)) +
      P * JetPolyRing ^ M * (bound_mul_of_mem_span_pow * basisL ^ M) :=
    ⟨_, rfl⟩
  have hN : (X * derivative P * Q - X * derivative Q * P - C τ * P * Q) * (JetPolyRing ^ M * galoisClosedDescent ^ M) =
      P * (Q * Z) + E := by
    have hConstantMap : C τ = C (k : PadicAlgCl p) - C (k' : PadicAlgCl p) - C σ := by
      rw [hσ, C_sub, C_sub]
      ring
    rw [hDataZ, hE, hConstantMap]
    linear_combination (Q * galoisClosedDescent ^ M) * hPApprox3 - (P * JetPolyRing ^ M) * hQApprox3
  have hLeadPowP : JetPolyRing ^ M = C (P.coeff k ^ M) * X ^ (k * M) := by
    rw [hDBound3, const_mul_X_pow_pow]
  have hLeadPowQ : galoisClosedDescent ^ M = C (Q.coeff k' ^ M) * X ^ (k' * M) := by
    rw [hDAux7, const_mul_X_pow_pow]
  have hSizeBound19 : Z.coeff (k * M + k' * M) = σ * (P.coeff k ^ M * Q.coeff k' ^ M) := by
    have e3 : C σ * (JetPolyRing ^ M * galoisClosedDescent ^ M) =
        C (σ * (P.coeff k ^ M * Q.coeff k' ^ M)) * X ^ (k * M + k' * M) := by
      rw [hLeadPowP, hLeadPowQ, pow_add, C_mul, C_mul]
      ring
    rw [hDataZ, coeff_add, coeff_sub, e3, coeff_C_mul_X_pow, if_pos rfl, hLeadPowQ,
      coeff_mul_monomial_add, hCoeffPZero, zero_mul, hLeadPowP, add_comm (k * M) (k' * M),
      coeff_mul_monomial_add, hCoeffQZero, zero_mul, sub_zero, zero_add]
  obtain ⟨hInvJNonneg, hj0⟩ := exists_max_weighted_coeff Z r hr
  have hμ : ‖σ‖ * (hPiMem12 ^ M * πQ ^ M) ≤ ‖Z.coeff hInvJNonneg‖ * r ^ hInvJNonneg := by
    refine le_trans (le_of_eq ?_) (hj0 (k * M + k' * M))
    rw [hSizeBound19, hPDef5, hQDef2, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
    ring
  have hMPos : 0 < hPiMem12 ^ M * πQ ^ M := mul_pos (pow_pos hImageSpec2 M) (pow_pos hAlgebraic3 M)
  have hMuPos : 0 < ‖Z.coeff hInvJNonneg‖ * r ^ hInvJNonneg := lt_of_lt_of_le (mul_pos hStrictPos hMPos) hμ
  have hQMem2 := mul_max_of_strictly_dominant Q Z r hr k' hInvJNonneg hQ hj0
  have hProdBound11 := mul_max_of_strictly_dominant P (Q * Z) r hr k (k' + hInvJNonneg) hP hQMem2.1
  have hPowLe : ‖(P * (Q * Z)).coeff (k + (k' + hInvJNonneg))‖ * r ^ (k + (k' + hInvJNonneg)) =
      hPiMem12 * (πQ * (‖Z.coeff hInvJNonneg‖ * r ^ hInvJNonneg)) := by
    rw [hProdBound11.2, hQMem2.2, hPDef5, hQDef2]
  have hCoeffBoundP : ∀ n, ‖(JetPolyRing ^ M).coeff n‖ * r ^ n ≤ hPiMem12 ^ M :=
    weighted_coeff_pow_le JetPolyRing r hr _ hImageSpec2.le (by rw [hDBound3, hPDef5]; exact weighted_coeff_monomial_le _ _ r hr) M
  have hCoeffBoundQ : ∀ n, ‖(galoisClosedDescent ^ M).coeff n‖ * r ^ n ≤ πQ ^ M :=
    weighted_coeff_pow_le galoisClosedDescent r hr _ hAlgebraic3.le (by rw [hDAux7, hQDef2]; exact weighted_coeff_monomial_le _ _ r hr) M
  have hsP : 0 ≤ δ * hPiMem12 := mul_nonneg hDeltaNonneg hImageSpec2.le
  have hsAux4 : 0 ≤ δ * πQ := mul_nonneg hDeltaNonneg hAlgebraic3.le
  have hPowBoundP := weighted_coeff_pow_le UniformStatement r hr _ hsP hbData M
  have hPowBoundQ := weighted_coeff_pow_le basisL r hr _ hsAux4 hqAux5 M
  have h1 := weighted_coeff_mul_le _ _ r hr _ _ (mul_nonneg hAlgebraic3.le (pow_nonneg hAlgebraic3.le M))
    (mul_nonneg hsP (pow_nonneg hsP M))
    (weighted_coeff_mul_le Q (galoisClosedDescent ^ M) r hr _ _ hAlgebraic3.le (pow_nonneg hAlgebraic3.le M) hIdealLe5 hCoeffBoundQ)
    (weighted_coeff_mul_le eval_monomial_sum_zero_iff (UniformStatement ^ M) r hr _ _ hsP (pow_nonneg hsP M) htP hPowBoundP)
  have h2 := weighted_coeff_mul_le _ _ r hr _ _ (mul_nonneg hImageSpec2.le (pow_nonneg hImageSpec2.le M))
    (mul_nonneg hsAux4 (pow_nonneg hsAux4 M))
    (weighted_coeff_mul_le P (JetPolyRing ^ M) r hr _ _ hImageSpec2.le (pow_nonneg hImageSpec2.le M) hMemP2 hCoeffBoundP)
    (weighted_coeff_mul_le bound_mul_of_mem_span_pow (basisL ^ M) r hr _ _ hsAux4 (pow_nonneg hsAux4 M) hLocalAux4 hPowBoundQ)
  have hEstimateAux : ∀ n, ‖E.coeff n‖ * r ^ n ≤ δ ^ (M + 1) * (hPiMem12 * πQ) ^ (M + 1) := by
    intro n
    have e1 : πQ * πQ ^ M * (δ * hPiMem12 * (δ * hPiMem12) ^ M) = δ ^ (M + 1) * (hPiMem12 * πQ) ^ (M + 1) := by
      ring
    have e2 : hPiMem12 * hPiMem12 ^ M * (δ * πQ * (δ * πQ) ^ M) = δ ^ (M + 1) * (hPiMem12 * πQ) ^ (M + 1) := by
      ring
    have hr' := pow_pos hr n
    rw [hE, coeff_add, coeff_neg, ← le_div_iff₀ hr']
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_neg, le_div_iff₀ hr', ← e1]
      exact h1 n
    · rw [le_div_iff₀ hr', ← e2]
      exact h2 n
  have hpq : 0 < hPiMem12 * πQ := mul_pos hImageSpec2 hAlgebraic3
  have hgt : ‖E.coeff (k + (k' + hInvJNonneg))‖ * r ^ (k + (k' + hInvJNonneg)) <
      ‖(P * (Q * Z)).coeff (k + (k' + hInvJNonneg))‖ * r ^ (k + (k' + hInvJNonneg)) := by
    rw [hPowLe]
    calc ‖E.coeff (k + (k' + hInvJNonneg))‖ * r ^ (k + (k' + hInvJNonneg))
        ≤ δ ^ (M + 1) * (hPiMem12 * πQ) ^ (M + 1) := hEstimateAux _
      _ ≤ δ ^ M * (hPiMem12 * πQ) ^ (M + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hDeltaNonneg hMaxLt2.le (Nat.le_succ M))
            (pow_pos hpq _).le
      _ < ‖σ‖ * (hPiMem12 * πQ) ^ (M + 1) := mul_lt_mul_of_pos_right hM (pow_pos hpq _)
      _ = hPiMem12 * (πQ * (‖σ‖ * (hPiMem12 ^ M * πQ ^ M))) := by ring
      _ ≤ hPiMem12 * (πQ * (‖Z.coeff hInvJNonneg‖ * r ^ hInvJNonneg)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ hAlgebraic3.le) hImageSpec2.le
  have hlt : ‖E.coeff (k + (k' + hInvJNonneg))‖ < ‖(P * (Q * Z)).coeff (k + (k' + hInvJNonneg))‖ :=
    lt_of_mul_lt_mul_right hgt (pow_pos hr _).le
  have hWronskBound : ‖((X * derivative P * Q - X * derivative Q * P - C τ * P * Q) *
      (JetPolyRing ^ M * galoisClosedDescent ^ M)).coeff (k + (k' + hInvJNonneg))‖ = ‖(P * (Q * Z)).coeff (k + (k' + hInvJNonneg))‖ := by
    rw [hN, coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
      max_eq_left hlt.le]
  have hDLe : JetPolyRing ^ M * galoisClosedDescent ^ M =
      C (P.coeff k ^ M * Q.coeff k' ^ M) * X ^ (k * M + k' * M) := by
    rw [hLeadPowP, hLeadPowQ, pow_add, C_mul]
    ring
  rw [hDLe, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C] at hWronskBound
  split_ifs at hWronskBound with hle
  · refine ⟨k + (k' + hInvJNonneg) - (k * M + k' * M), ?_⟩
    have ha : ‖P.coeff k ^ M * Q.coeff k' ^ M‖ * r ^ (k * M + k' * M) = hPiMem12 ^ M * πQ ^ M := by
      rw [hPDef5, hQDef2, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
      ring
    have hsplit : r ^ (k + (k' + hInvJNonneg)) =
        r ^ (k + (k' + hInvJNonneg) - (k * M + k' * M)) * r ^ (k * M + k' * M) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    refine le_of_mul_le_mul_right ?_ hMPos
    calc ‖σ‖ * hPiMem12 * πQ * (hPiMem12 ^ M * πQ ^ M) = hPiMem12 * (πQ * (‖σ‖ * (hPiMem12 ^ M * πQ ^ M))) := by ring
      _ ≤ hPiMem12 * (πQ * (‖Z.coeff hInvJNonneg‖ * r ^ hInvJNonneg)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ hAlgebraic3.le) hImageSpec2.le
      _ = ‖(P * (Q * Z)).coeff (k + (k' + hInvJNonneg))‖ * r ^ (k + (k' + hInvJNonneg)) := hPowLe.symm
      _ = _ := by
          rw [← hWronskBound, norm_mul, hsplit, ← ha]
          ring
  · exfalso
    rw [norm_zero] at hWronskBound
    have hpos : 0 < ‖(P * (Q * Z)).coeff (k + (k' + hInvJNonneg))‖ * r ^ (k + (k' + hInvJNonneg)) := by
      rw [hPowLe]
      exact mul_pos hImageSpec2 (mul_pos hAlgebraic3 hMuPos)
    rw [← hWronskBound, zero_mul] at hpos
    exact lt_irrefl _ hpos

theorem eventually_dominant_left_of_first_max {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : IsFirstMaxIndex P r k) : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      IsStrictlyDominant P r' k := by
  obtain ⟨hk, hmax, hLow4⟩ := hP
  have hkPos : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hk
  have hLeAux2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' ∧ r' < r :=
    hLeAux2.and self_mem_nhdsWithin
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      ∀ n ∈ Finset.range k, ‖P.coeff n‖ * r' ^ n < ‖P.coeff k‖ * r' ^ k := by
    rw [Filter.eventually_all_finset]
    intro n hn
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      (hLow4 n (Finset.mem_range.1 hn))
  filter_upwards [h1, h2] with r' h1 h2 n hn
  obtain ⟨h0, hlt⟩ := h1
  rcases lt_trichotomy n k with h | h | h
  · exact h2 n (Finset.mem_range.2 h)
  · exact absurd h hn
  · have hqPos2 : 0 < r' / r := div_pos h0 hr
    have hqLower : r' / r < 1 := (div_lt_one hr).2 hlt
    have e : ∀ m : ℕ, r' ^ m = r ^ m * (r' / r) ^ m := fun m => by
      rw [← mul_pow]
      congr 1
      field_simp
    have hqScale : (r' / r) ^ n < (r' / r) ^ k := pow_lt_pow_right_of_lt_one₀ hqPos2 hqLower h
    rw [e n, e k, ← mul_assoc, ← mul_assoc]
    calc ‖P.coeff n‖ * r ^ n * (r' / r) ^ n ≤ ‖P.coeff k‖ * r ^ k * (r' / r) ^ n :=
          mul_le_mul_of_nonneg_right (hmax n) (by positivity)
      _ < ‖P.coeff k‖ * r ^ k * (r' / r) ^ k := mul_lt_mul_of_pos_left hqScale (by positivity)

theorem wronskian_bound_of_first_max {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : IsFirstMaxIndex P r k) (hQ : IsFirstMaxIndex Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  generalize hN : X * derivative P * Q - X * derivative Q * P - C τ * P * Q = N at hcon
  have hkLe4 : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hP.1
  have hQAux4 : 0 < ‖Q.coeff k'‖ := norm_pos_iff.2 hQ.1
  have hpos := lt_of_le_of_lt (by positivity) (hcon 0)
  have hc : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ := by
    rcases (norm_nonneg ((k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos
      simp at hpos
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), ∀ n ∈ Finset.range (N.natDegree + 1),
      ‖N.coeff n‖ * r' ^ n < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by
    rw [Filter.eventually_all_finset]
    intro n _
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (hcon n)
  obtain ⟨r', h0, h2, hBasicBound, hDistLe5⟩ :=
    (h1.and (h2.and ((eventually_dominant_left_of_first_max P r hr k hP).and
      (eventually_dominant_left_of_first_max Q r hr k' hQ)))).exists
  obtain ⟨n, hn⟩ := wronskian_bound_of_strict_dominance P Q r' h0 k k' hBasicBound hDistLe5 τ
  rw [hN] at hn
  by_cases hnd : n ≤ N.natDegree
  · exact absurd hn (not_le.2 (h2 n (Finset.mem_range.2 (by omega))))
  · rw [coeff_eq_zero_of_natDegree_lt (p := N) (by omega), norm_zero, zero_mul] at hn
    have : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by positivity
    linarith

theorem exists_first_max_index {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    {r : ℝ} (hr : 0 < r) : ∃ k, IsFirstMaxIndex P r k := by
  obtain ⟨n0, hnNonneg, hmax⟩ := P.support.exists_max_image (fun n => ‖P.coeff n‖ * r ^ n)
    (Polynomial.nonempty_support_iff.2 hP)
  have hpos : 0 < ‖P.coeff n0‖ * r ^ n0 :=
    mul_pos (norm_pos_iff.2 (Polynomial.mem_support_iff.1 hnNonneg)) (pow_pos hr _)
  have imported_bound_spec : ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n0‖ * r ^ n0 := by
    intro m
    by_cases hm : P.coeff m = 0
    · rw [hm, norm_zero, zero_mul]
      exact hpos.le
    · exact hmax m (Polynomial.mem_support_iff.2 hm)
  have hex : ∃ n, ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n‖ * r ^ n := ⟨n0, imported_bound_spec⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun n hn => ?_⟩
  · intro h0
    have h1 := Nat.find_spec hex n0
    rw [h0, norm_zero, zero_mul] at h1
    exact absurd h1 (not_le.2 hpos)
  · by_contra hlt
    push_neg at hlt
    exact absurd (Nat.find_min' hex fun m => (Nat.find_spec hex m).trans hlt) (not_le.2 hn)

theorem first_max_index_unique {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} {a b : ℕ}
    (ha : IsFirstMaxIndex P r a) (hb : IsFirstMaxIndex P r b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hb.2.2 a h) (not_lt.2 (ha.2.1 b))
  · exact h
  · exact absurd (ha.2.2 b h) (not_lt.2 (hb.2.1 a))

theorem first_max_of_strictly_dominant {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {k : ℕ} (h : IsStrictlyDominant P r k) : IsFirstMaxIndex P r k := by
  have hpos : 0 < ‖P.coeff k‖ * r ^ k :=
    lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) (h (k + 1) (by omega))
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => h n (by omega)⟩
  · rw [h0, norm_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · rcases eq_or_ne n k with rfl | hn
    · exact le_rfl
    · exact (h n hn).le

theorem norm_sum_mul_lt_of_forall_lt {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (h : ∀ x ∈ s, ‖f x‖ * t < c) :
    ‖∑ x ∈ s, f x‖ * t < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem norm_sum_mul_le_of_forall_le {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (h : ∀ x ∈ s, ‖f x‖ * t ≤ c) :
    ‖∑ x ∈ s, f x‖ * t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact le_trans (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem weighted_antidiagonal_term_eq_mul {p : ℕ} [Fact p.Prime] (A B : (PadicAlgCl p)[X]) (r : ℝ) (n : ℕ)
    (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    ‖A.coeff x.1 * B.coeff x.2‖ * r ^ n =
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, norm_mul, pow_add]
  ring

theorem first_max_mul_and_weight {p : ℕ} [Fact p.Prime] {A B : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {a b : ℕ} (hA : IsFirstMaxIndex A r a) (hB : IsFirstMaxIndex B r b) :
    IsFirstMaxIndex (A * B) r (a + b) ∧
      ‖(A * B).coeff (a + b)‖ * r ^ (a + b) = (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
  classical
  have hAddBound2 : 0 < ‖A.coeff a‖ * r ^ a := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have hDetProd : 0 < ‖B.coeff b‖ * r ^ b := mul_pos (norm_pos_iff.2 hB.1) (pow_pos hr _)
  have hnA : ∀ i, 0 ≤ ‖A.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hnB : ∀ i, 0 ≤ ‖B.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hlt : ∀ x : ℕ × ℕ, (x.1 < a ∨ x.2 < b) →
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) <
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    rintro x (h | h)
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff b‖ * r ^ b) :=
            mul_le_mul_of_nonneg_left (hB.2.1 _) (hnA _)
        _ < _ := mul_lt_mul_of_pos_right (hA.2.2 _ h) hDetProd
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff a‖ * r ^ a) * (‖B.coeff x.2‖ * r ^ x.2) :=
            mul_le_mul_of_nonneg_right (hA.2.1 _) (hnB _)
        _ < _ := mul_lt_mul_of_pos_left (hB.2.2 _ h) hAddBound2
  have htop : ‖(A * B).coeff (a + b)‖ * r ^ (a + b) =
      (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    have hmem : ((a, b) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hRest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
        A.coeff x.1 * B.coeff x.2‖ *
        r ^ (a + b) < (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
      refine norm_sum_mul_lt_of_forall_lt _ _ (pow_nonneg hr.le _) (mul_pos hAddBound2 hDetProd) fun x hx => ?_
      obtain ⟨hNonzero, hx⟩ := Finset.mem_erase.1 hx
      rw [weighted_antidiagonal_term_eq_mul A B r _ x hx]
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      refine hlt x ?_
      by_contra hc
      push_neg at hc
      exact hNonzero (Prod.ext (by omega) (by omega))
    have hMainBound : ‖A.coeff a * B.coeff b‖ * r ^ (a + b) =
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := weighted_antidiagonal_term_eq_mul A B r _ (a, b) hmem
    have hPowBound8 : 0 < r ^ (a + b) := pow_pos hr _
    have hNonzero : ‖A.coeff a * B.coeff b‖ ≠
        ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
          A.coeff x.1 * B.coeff x.2‖ := by
      intro he
      rw [he] at hMainBound
      rw [hMainBound] at hRest
      exact lt_irrefl _ hRest
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hNonzero, max_eq_left]
    · exact hMainBound
    · rw [← hMainBound] at hRest
      exact (lt_of_mul_lt_mul_right hRest hPowBound8.le).le
  refine ⟨⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩, htop⟩
  · rw [h0, norm_zero, zero_mul] at htop
    exact absurd htop (ne_of_lt (mul_pos hAddBound2 hDetProd))
  · rw [htop, Polynomial.coeff_mul]
    refine norm_sum_mul_le_of_forall_le _ _ (pow_nonneg hr.le _) (mul_pos hAddBound2 hDetProd).le fun x hx => ?_
    rw [weighted_antidiagonal_term_eq_mul A B r _ x hx]
    exact mul_le_mul (hA.2.1 _) (hB.2.1 _) (hnB _) hAddBound2.le
  · rw [htop, Polynomial.coeff_mul]
    refine norm_sum_mul_lt_of_forall_lt _ _ (pow_nonneg hr.le _) (mul_pos hAddBound2 hDetProd) fun x hx => ?_
    rw [weighted_antidiagonal_term_eq_mul A B r _ x hx]
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    refine hlt x ?_
    by_contra hc
    push_neg at hc
    omega

theorem first_max_add_small {p : ℕ} [Fact p.Prime] {A E : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hA : IsFirstMaxIndex A r m) (hE : ∀ n, ‖E.coeff n‖ * r ^ n < ‖A.coeff m‖ * r ^ m) :
    IsFirstMaxIndex (A + E) r m := by
  have hPowBound8 : ∀ n, 0 ≤ r ^ n := fun n => pow_nonneg hr.le n
  have hM : 0 < ‖A.coeff m‖ * r ^ m := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have hbound : ∀ n, ‖(A + E).coeff n‖ * r ^ n ≤
      max (‖A.coeff n‖ * r ^ n) (‖E.coeff n‖ * r ^ n) := by
    intro n
    rw [Polynomial.coeff_add, ← max_mul_of_nonneg _ _ (hPowBound8 n)]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (hPowBound8 n)
  have hEStep : ‖E.coeff m‖ < ‖A.coeff m‖ := lt_of_mul_lt_mul_right (hE m) (hPowBound8 m)
  have htop : ‖(A + E).coeff m‖ = ‖A.coeff m‖ := by
    rw [Polynomial.coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hEStep),
      max_eq_left hEStep.le]
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩
  · rw [h0, norm_zero] at htop
    exact hA.1 (norm_eq_zero.1 htop.symm)
  · rw [htop]
    exact (hbound n).trans (max_le (hA.2.1 n) (hE n).le)
  · rw [htop]
    exact (hbound n).trans_lt (max_lt (hA.2.2 n hn) (hE n))

theorem first_max_diff_of_ratio_approx {p : ℕ} [Fact p.Prime] (P0 hQZero2 P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (hK6 hKappaAux8 : ℕ) (hP0 : IsStrictlyDominant P0 r hK6) (hQNonneg : IsStrictlyDominant hQZero2 r hKappaAux8)
    (hApprox2 : ∃ j, ∀ n, ‖(P * hQZero2 - P0 * Q).coeff n‖ * r ^ n < ‖(P0 * Q).coeff j‖ * r ^ j) :
    ∃ k k', IsFirstMaxIndex P r k ∧ IsFirstMaxIndex Q r k' ∧ (k : ℤ) - k' = (hK6 : ℤ) - hKappaAux8 := by
  obtain ⟨j, hj⟩ := hApprox2
  have hQ : Q ≠ 0 := by
    rintro rfl
    have h0 := hj 0
    rw [mul_zero, Polynomial.coeff_zero, norm_zero, zero_mul] at h0
    exact absurd h0 (not_lt.2 (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)))
  have hPNonzero : P ≠ 0 := by
    rintro rfl
    have h0 := hj j
    rw [zero_mul, zero_sub, Polynomial.coeff_neg, norm_neg] at h0
    exact lt_irrefl _ h0
  obtain ⟨k', hk'⟩ := exists_first_max_index Q hQ hr
  obtain ⟨k, hk⟩ := exists_first_max_index P hPNonzero hr
  have h1 := (first_max_mul_and_weight hr (first_max_of_strictly_dominant hr hP0) hk').1
  have h2 := first_max_add_small hr h1 fun n => (hj n).trans_le (h1.2.1 j)
  rw [show P0 * Q + (P * hQZero2 - P0 * Q) = P * hQZero2 by ring] at h2
  have h3 := (first_max_mul_and_weight hr hk (first_max_of_strictly_dominant hr hQNonneg)).1
  have he := first_max_index_unique h2 h3
  exact ⟨k, k', hk, hk', by omega⟩

theorem ray_aeval_eq_max_term {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ : PadicAlgCl p) (hρ : AdmissibleRadius c 0 ρ) (P : (PadicAlgCl p)[X]) :
    (∀ n, H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≤ H.v 0 ρ (aeval z P)) ∧
      ∃ n, H.v 0 ρ (aeval z P) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have hRhoPos : ρ ≠ 0 := hρ.2.1
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]; exact hRhoPos
  have hCoeffBound : ∀ n, (P.comp (C ρ * X)).coeff n = P.coeff n * ρ ^ n := fun n =>
    comp_C_mul_X_coeff
  have heval : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have hg := H.coneMetricMatrix 0 ρ hρ (P.comp (C ρ * X))
  rw [heval] at hg
  refine ⟨fun n => ?_, ?_⟩
  · rw [hg, ← hCoeffBound n]
    by_cases hn : n ∈ (P.comp (C ρ * X)).support
    · exact Finset.le_sup (f := fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n))) hn
    · rw [notMem_support_iff.mp hn]
      simp
  · rcases (P.comp (C ρ * X)).support.eq_empty_or_nonempty with he | hNonzero
    · refine ⟨0, ?_⟩
      have h0 : P.comp (C ρ * X) = 0 := support_eq_empty.mp he
      rw [hg, he, Finset.sup_empty, ← hCoeffBound 0, h0]
      simp
    · obtain ⟨n, -, he⟩ := Finset.exists_mem_eq_sup _ hNonzero (fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n)))
      exact ⟨n, by rw [hg, he, hCoeffBound]⟩

theorem ray_const_le_iff_norm_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ s t : PadicAlgCl p) :
    H.v 0 ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ↔
      ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have ht' : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using ht
  rw [le_iff_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hs') ((Valuation.ne_zero_iff _).2 ht')
    (H.real _ _ _) (H.real _ _ _), H.norm, H.norm]
  exact Real.log_le_log_iff (norm_pos_iff.2 hs) (norm_pos_iff.2 ht)

theorem euler_ratio_dim_lower_of_approx {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ : PadicAlgCl p) (hρ : AdmissibleRadius c 0 ρ) (P0 hQZero2 P Q : (PadicAlgCl p)[X]) (k k' : ℕ)
    (hP0 : IsStrictlyDominant P0 ‖ρ‖ k) (hQNonneg : IsStrictlyDominant hQZero2 ‖ρ‖ k') (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0)
    (hApprox2 : H.v 0 ρ (aeval z P * aeval z hQZero2 / (aeval z Q * aeval z P0) - 1) < 1)
    (τ : PadicAlgCl p) (hτ : (((k : ℤ) - k' : ℤ) : PadicAlgCl p) ≠ τ) :
    aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
        algebraMap (PadicAlgCl p) F τ ≠ 0 ∧
      Real.log ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ‖ ≤
        size2 (H.v 0 ρ (aeval z (X * derivative P * Q - X * derivative Q * P) /
          (aeval z P * aeval z Q) - algebraMap (PadicAlgCl p) F τ)) := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.2 hρ.2.1
  have hEvalNe20 : aeval z hQZero2 ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at hApprox2
    exact lt_irrefl _ hApprox2
  have hP0EvalNe : aeval z P0 ≠ 0 := by
    intro h
    rw [h, mul_zero, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hApprox2
    exact lt_irrefl _ hApprox2
  have hlt : H.v 0 ρ (aeval z (P * hQZero2 - P0 * Q)) < H.v 0 ρ (aeval z (P0 * Q)) := by
    have e : aeval z P * aeval z hQZero2 / (aeval z Q * aeval z P0) - 1 =
        aeval z (P * hQZero2 - P0 * Q) / aeval z (P0 * Q) := by
      simp only [map_sub, map_mul]
      field_simp
    rw [e, Valuation.map_div] at hApprox2
    have hpos : 0 < H.v 0 ρ (aeval z (P0 * Q)) := by
      rw [Valuation.pos_iff, map_mul]
      exact mul_ne_zero hP0EvalNe hQ
    exact (div_lt_one₀ hpos).1 hApprox2
  have hCReal : ∃ j, ∀ n, ‖(P * hQZero2 - P0 * Q).coeff n‖ * ‖ρ‖ ^ n <
      ‖(P0 * Q).coeff j‖ * ‖ρ‖ ^ j := by
    obtain ⟨j, hj⟩ := (ray_aeval_eq_max_term H ρ hρ (P0 * Q)).2
    refine ⟨j, fun n => ?_⟩
    have h2 := lt_of_le_of_lt ((ray_aeval_eq_max_term H ρ hρ (P * hQZero2 - P0 * Q)).1 n) (hj ▸ hlt)
    have h3 := not_le.2 h2
    rw [ray_const_le_iff_norm_le] at h3
    have h4 := not_le.1 h3
    simpa only [norm_mul, norm_pow] using h4
  obtain ⟨kl, hLift21, hLP, hRankMul2, hKLe⟩ := first_max_diff_of_ratio_approx P0 hQZero2 P Q ‖ρ‖ hr k k' hP0 hQNonneg hCReal
  obtain ⟨n, hn⟩ := wronskian_bound_of_first_max P Q ‖ρ‖ hr kl hLift21 hLP hRankMul2 τ
  have hStrictAtK : (kl : PadicAlgCl p) - (hLift21 : PadicAlgCl p) - τ =
      (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := by
    rw [← hKLe]
    push_cast
    ring
  rw [hStrictAtK] at hn
  obtain ⟨t, ht⟩ : ∃ t, t = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := ⟨_, rfl⟩
  rw [← ht] at hn ⊢
  have hPos12 : t ≠ 0 := by rw [ht]; exact sub_ne_zero.2 hτ
  obtain ⟨N, hN⟩ : ∃ N : (PadicAlgCl p)[X],
      N = X * derivative P * Q - X * derivative Q * P - C τ * P * Q := ⟨_, rfl⟩
  rw [← hN] at hn
  have hE : aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
      algebraMap (PadicAlgCl p) F τ = aeval z N / (aeval z P * aeval z Q) := by
    rw [hN]
    simp only [map_sub, map_mul, aeval_C]
    field_simp
  rw [hE]
  have symplecticPoly : H.v 0 ρ (aeval z P) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) := by
    obtain ⟨m, hm⟩ := (ray_aeval_eq_max_term H ρ hρ P).2
    rw [hm, ray_const_le_iff_norm_le, norm_mul, norm_mul, norm_pow, norm_pow]
    exact hLP.2.1 m
  have hQEval2 : H.v 0 ρ (aeval z Q) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff hLift21 * ρ ^ hLift21)) := by
    obtain ⟨m, hm⟩ := (ray_aeval_eq_max_term H ρ hρ Q).2
    rw [hm, ray_const_le_iff_norm_le, norm_mul, norm_mul, norm_pow, norm_pow]
    exact hRankMul2.2.1 m
  have hV5 : H.v 0 ρ (algebraMap (PadicAlgCl p) F
      (t * (P.coeff kl * ρ ^ kl) * (Q.coeff hLift21 * ρ ^ hLift21))) ≤ H.v 0 ρ (aeval z N) := by
    refine le_trans ?_ ((ray_aeval_eq_max_term H ρ hρ N).1 n)
    rw [ray_const_le_iff_norm_le]
    simp only [norm_mul, norm_pow]
    exact hn
  have hpq : 0 < H.v 0 ρ (aeval z P * aeval z Q) := (Valuation.pos_iff _).2 (mul_ne_zero hP hQ)
  have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤
      H.v 0 ρ (aeval z N / (aeval z P * aeval z Q)) := by
    rw [Valuation.map_div, le_div_iff₀ hpq]
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F t) * H.v 0 ρ (aeval z P * aeval z Q)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (aeval z P) * H.v 0 ρ (aeval z Q)) := by rw [Valuation.map_mul]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) *
            H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff hLift21 * ρ ^ hLift21))) :=
        mul_le_mul' le_rfl (mul_le_mul' symplecticPoly hQEval2)
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F
          (t * (P.coeff kl * ρ ^ kl) * (Q.coeff hLift21 * ρ ^ hLift21))) := by
        rw [map_mul (algebraMap (PadicAlgCl p) F) (t * _), map_mul (algebraMap (PadicAlgCl p) F) t,
          Valuation.map_mul, Valuation.map_mul, mul_assoc]
      _ ≤ H.v 0 ρ (aeval z N) := hV5
  have hNonzero : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (by simpa using hPos12)
  have hNonemptyAux : aeval z N / (aeval z P * aeval z Q) ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hle
    exact hNonzero (le_antisymm hle zero_le)
  refine ⟨hNonemptyAux, ?_⟩
  rw [← H.norm 0 ρ t]
  exact (le_iff_dim_le_of_order_zero hNonzero ((Valuation.ne_zero_iff _).2 hNonemptyAux) (H.real _ _ _)
    (H.real _ _ _)).1 hle

theorem ray_const_le_of_norm_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ ≤ ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_le'
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.mp h)
  rw [le_iff_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ht)) (H.real _ _ _) (H.real _ _ _),
    H.norm, H.norm]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem ray_const_strict_mono {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  have hvt := (Valuation.ne_zero_iff (H.v a ρ)).2 ((_root_.map_ne_zero (algebraMap _ F)).2 ht)
  refine lt_of_not_ge fun h' => ?_
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero] at h'
    exact hvt (le_antisymm h' zero_le')
  rw [le_iff_dim_le_of_order_zero hvt ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs)) (H.real _ _ _)
    (H.real _ _ _), H.norm, H.norm] at h'
  exact absurd ((Real.log_le_log_iff (norm_pos_iff.2 ht) (norm_pos_iff.2 hs)).1 h') (not_le.2 h)


theorem log_deriv_dim_lower_of_norm_ne {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (hKappa : PadicAlgCl p) (hKappaPos : hKappa ≠ 0)
    (hst : ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ (D z / (algebraMap (PadicAlgCl p) F hKappa * z) - 1) < 1)
    (ρ : PadicAlgCl p) (hρ : AdmissibleRadius c 0 ρ) (g : F) (hg : g ≠ 0) (P0 hQZero2 : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z hQZero2 / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : IsStrictlyDominant P0 ‖ρ‖ k) (hQ : IsStrictlyDominant hQZero2 ‖ρ‖ k') (τ : PadicAlgCl p)
    (hτ : ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖) :
    D g / g - algebraMap (PadicAlgCl p) F (hKappa * τ) ≠ 0 ∧
      Real.log (‖hKappa‖ * max ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        size2 (H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (hKappa * τ))) := by
  classical
  have hι : ∀ x : PadicAlgCl p, x ≠ 0 → algebraMap (PadicAlgCl p) F x ≠ 0 :=
    fun x hx => (_root_.map_ne_zero _).2 hx
  have hNz2 : ∀ x : F, x ≠ 0 → H.v 0 ρ x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hv1 : ∀ x : F, H.v 0 ρ x < 1 → H.v 0 ρ (1 + x) = 1 := fun x hx => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  obtain ⟨m, hm⟩ : ∃ m : PadicAlgCl p, m = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) := ⟨_, rfl⟩
  rw [← hm] at hτ ⊢
  have hmt : ‖m - τ‖ = max ‖m‖ ‖τ‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]),
      norm_neg]
  have hμ : 0 < ‖m - τ‖ := by
    rw [hmt]
    rcases lt_or_gt_of_ne hτ with h | h
    · exact lt_max_of_lt_right ((norm_nonneg _).trans_lt h)
    · exact lt_max_of_lt_left ((norm_nonneg _).trans_lt h)
  have hMtAux : m - τ ≠ 0 := norm_pos_iff.1 hμ
  have hRhoPos : ρ ≠ 0 := hρ.2.1
  have hzρ : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.coneMetricMatrix 0 ρ hρ X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, map_div₀, div_eq_one_iff_eq (hNz2 _ (hι _ hRhoPos))] at h1
    exact h1
  have hZero : z ≠ 0 := fun h0 =>
    hNz2 _ (hι _ hRhoPos) (hzρ.symm.trans ((congrArg (H.v 0 ρ) h0).trans (map_zero _)))
  have hKappaComp := hι hKappa hKappaPos
  obtain ⟨ε, hε⟩ : ∃ ε : F, ε = D z / (algebraMap (PadicAlgCl p) F hKappa * z) - 1 := ⟨_, rfl⟩
  have hLeOne : H.v 0 ρ ε < 1 := hε ▸ hst 0 ρ hρ
  have hDz : D z = algebraMap (PadicAlgCl p) F hKappa * z * (1 + ε) := by
    rw [hε]
    field_simp
    ring
  have hValDz : H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F hKappa) *
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    rw [hDz, map_mul, map_mul, hv1 ε hLeOne, mul_one, hzρ]
  have hhNonneg2 : H.v 0 ρ (g * aeval z hQZero2 / aeval z P0) = 1 := by
    have e : g * aeval z hQZero2 / aeval z P0 = 1 + (g * aeval z hQZero2 / aeval z P0 - 1) := by ring
    rw [e]
    exact hv1 _ hs
  have hPZeroNeZero2 : aeval z P0 ≠ 0 := fun h0 => by
    rw [h0, div_zero, map_zero] at hhNonneg2
    exact zero_ne_one hhNonneg2
  have hPOneNeZero : aeval z hQZero2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_div, map_zero] at hhNonneg2
    exact zero_ne_one hhNonneg2
  obtain ⟨n, hn⟩ := (ray_aeval_eq_max_term H ρ hρ P0).2
  obtain ⟨n', hn'⟩ := (ray_aeval_eq_max_term H ρ hρ hQZero2).2
  obtain ⟨cg, hcg⟩ : ∃ cg : PadicAlgCl p, cg = (P0.coeff n * ρ ^ n) / (hQZero2.coeff n' * ρ ^ n') :=
    ⟨_, rfl⟩
  have hSign5 : H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F cg) := by
    rw [hcg, map_div₀, map_div₀ (H.v 0 ρ), ← hn, ← hn']
    rw [map_div₀, map_mul, div_eq_one_iff_eq (hNz2 _ hPZeroNeZero2)] at hhNonneg2
    rw [eq_div_iff (hNz2 _ hPOneNeZero), hhNonneg2]
  have hg0 : H.v 0 ρ g ≠ 0 := hNz2 g hg
  have hCgAux : cg ≠ 0 := fun h0 => hg0 (by rw [hSign5, h0, map_zero, map_zero])
  obtain ⟨t0, hTZeroPos, hT0Lt⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min one_pos hμ)
  have hPos12 : t0 ≠ 0 := norm_pos_iff.1 hTZeroPos
  have hValT0Lt : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) < 1 := by
    have := ray_const_strict_mono H 0 ρ t0 1 (by rw [norm_one]; exact hT0Lt.trans_le (min_le_left _ _))
    rwa [map_one, map_one] at this
  have hValT0Upper : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    ray_const_strict_mono H 0 ρ _ _ (hT0Lt.trans_le (min_le_right _ _))
  obtain ⟨P, Q, hPQ⟩ := H.dense 0 ρ hρ g (cg * t0) (mul_ne_zero hCgAux hPos12)
  rw [map_mul, map_mul, ← hSign5] at hPQ
  obtain ⟨r, hr⟩ : ∃ r : F, r = aeval z P / aeval z Q := ⟨_, rfl⟩
  rw [← hr] at hPQ
  have hlt : H.v 0 ρ (g - r) < H.v 0 ρ g :=
    hPQ.trans (by simpa using mul_lt_mul_of_pos_left hValT0Lt (zero_lt_iff.2 hg0))
  have hLogEq : H.v 0 ρ r = H.v 0 ρ g := by
    have e : r = g - (g - r) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have hr0 : r ≠ 0 := fun h0 => hg0 (by rw [← hLogEq, h0, map_zero])
  have hPz : aeval z P ≠ 0 := fun h0 => hr0 (by rw [hr, h0, zero_div])
  have hQz : aeval z Q ≠ 0 := fun h0 => hr0 (by rw [hr, h0, div_zero])
  obtain ⟨β, hβ⟩ : ∃ β : F, β = g / r - 1 := ⟨_, rfl⟩
  have hComparison35 : β * r = g - r := by
    rw [hβ]
    field_simp
  have hValBetaLt : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) := by
    rw [← hComparison35, map_mul, ← hLogEq, mul_comm (H.v 0 ρ r)] at hPQ
    exact lt_of_mul_lt_mul_right' hPQ
  have hBetaLe : H.v 0 ρ β < 1 := hValBetaLt.trans hValT0Lt
  have hBetaLtSub : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) := hValBetaLt.trans hValT0Upper
  have hValOnePlus : H.v 0 ρ (1 + β) = 1 := hv1 β hBetaLe
  have h1b : 1 + β = g / r := by
    rw [hβ]
    ring
  have hApprox2 : H.v 0 ρ (aeval z P * aeval z hQZero2 / (aeval z Q * aeval z P0) - 1) < 1 := by
    have e : aeval z P * aeval z hQZero2 / (aeval z Q * aeval z P0) - 1 =
        ((g * aeval z hQZero2 / aeval z P0 - 1) - β) / (1 + β) := by
      rw [h1b, hβ, hr]
      field_simp
      ring
    rw [e, map_div₀, hValOnePlus, div_one]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs hBetaLe)
  have hτ' : m ≠ τ := fun h0 => hτ (by rw [h0])
  obtain ⟨hXZero, hBAux2⟩ := euler_ratio_dim_lower_of_approx H ρ hρ P0 hQZero2 P Q k k' hP hQ hPz hQz hApprox2 τ (hm ▸ hτ')
  rw [← hm] at hBAux2
  obtain ⟨mappedX2, hCoordNondeg⟩ : ∃ mappedX2 : F, mappedX2 = aeval z (X * derivative P * Q - X * derivative Q * P) /
      (aeval z P * aeval z Q) := ⟨_, rfl⟩
  rw [← hCoordNondeg] at hXZero hBAux2
  have hXm : H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) ≤
      H.v 0 ρ (mappedX2 - algebraMap (PadicAlgCl p) F τ) := by
    rw [le_iff_dim_le_of_order_zero (hNz2 _ (hι _ hMtAux)) (hNz2 _ hXZero) (H.real _ _ _) (H.real _ _ _), H.norm]
    exact hBAux2
  have hTau3 : H.v 0 ρ (algebraMap (PadicAlgCl p) F τ) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    ray_const_le_of_norm_le H 0 ρ _ _ (by rw [hmt]; exact le_max_right _ _)
  have hSqLe : H.v 0 ρ mappedX2 ≤ H.v 0 ρ (mappedX2 - algebraMap (PadicAlgCl p) F τ) := by
    calc H.v 0 ρ mappedX2 = H.v 0 ρ ((mappedX2 - algebraMap (PadicAlgCl p) F τ) +
          algebraMap (PadicAlgCl p) F τ) := by rw [sub_add_cancel]
      _ ≤ max (H.v 0 ρ (mappedX2 - algebraMap (PadicAlgCl p) F τ))
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F τ)) := Valuation.map_add _ _ _
      _ ≤ _ := max_le le_rfl (hTau3.trans hXm)
  have hDAux5 : D r / r = algebraMap (PadicAlgCl p) F hKappa * (1 + ε) * mappedX2 := by
    rw [hr, hCoordNondeg, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, hDz]
    simp only [smul_eq_mul, map_sub, map_mul, aeval_X]
    field_simp
  have hg' : g = r * (1 + β) := by
    rw [h1b]
    field_simp
  have hOnePlusNe : (1 : F) + β ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hValOnePlus
    exact zero_ne_one hValOnePlus
  have hKey : D g / g = D r / r + D β / (1 + β) := by
    rw [hg', Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul,
      smul_eq_mul]
    field_simp
    ring
  have hE : D g / g - algebraMap (PadicAlgCl p) F (hKappa * τ) =
      algebraMap (PadicAlgCl p) F hKappa * (mappedX2 - algebraMap (PadicAlgCl p) F τ) +
        (algebraMap (PadicAlgCl p) F hKappa * ε * mappedX2 + D β / (1 + β)) := by
    rw [hKey, hDAux5, map_mul]
    ring
  have hValSubNe : H.v 0 ρ (mappedX2 - algebraMap (PadicAlgCl p) F τ) ≠ 0 := hNz2 _ hXZero
  have hValPos8 : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F hKappa) := zero_lt_iff.2 (hNz2 _ hKappaComp)
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F hKappa * ε * mappedX2) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F hKappa * (mappedX2 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_mul, map_mul, map_mul, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hValPos8
    calc H.v 0 ρ ε * H.v 0 ρ mappedX2 ≤ H.v 0 ρ ε * H.v 0 ρ (mappedX2 - algebraMap (PadicAlgCl p) F τ) :=
          mul_le_mul_of_nonneg_left hSqLe zero_le'
      _ < 1 * H.v 0 ρ (mappedX2 - algebraMap (PadicAlgCl p) F τ) :=
          mul_lt_mul_of_pos_right hLeOne (zero_lt_iff.2 hValSubNe)
      _ = _ := one_mul _
  have hSqBound : H.v 0 ρ (D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F hKappa * (mappedX2 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_div₀, hValOnePlus, div_one, map_mul]
    have hlip := H.profile_le_add_abs 0 ρ hρ β
    rw [map_mul, hValDz] at hlip
    have hValInv : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := zero_lt_iff.2 (hNz2 _ (hι _ hRhoPos))
    refine lt_of_mul_lt_mul_right' (a := H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ?_
    refine lt_of_le_of_lt hlip ?_
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ hValInv
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (hBetaLtSub.trans_le hXm) hValPos8
  have hR : H.v 0 ρ (algebraMap (PadicAlgCl p) F hKappa * ε * mappedX2 + D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F hKappa * (mappedX2 - algebraMap (PadicAlgCl p) F τ)) :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hR1 hSqBound)
  have hvBound : H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (hKappa * τ)) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F hKappa * (mappedX2 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [hE, Valuation.map_add_eq_of_lt_left _ hR]
  have hENonneg : D g / g - algebraMap (PadicAlgCl p) F (hKappa * τ) ≠ 0 := fun h0 => by
    rw [h0, map_zero, map_mul] at hvBound
    exact mul_ne_zero (hNz2 _ hKappaComp) hValSubNe hvBound.symm
  refine ⟨hENonneg, ?_⟩
  have hfin : H.v 0 ρ (algebraMap (PadicAlgCl p) F (hKappa * (m - τ))) ≤
      H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (hKappa * τ)) := by
    rw [hvBound, map_mul, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left hXm zero_le'
  rw [le_iff_dim_le_of_order_zero (hNz2 _ (hι _ (mul_ne_zero hKappaPos hMtAux))) (hNz2 _ hENonneg) (H.real _ _ _)
    (H.real _ _ _), H.norm, norm_mul, hmt] at hfin
  exact hfin

theorem norm_prime_eq_inv (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem pow_den_lt_iff_log_lt (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem pow_num_lt_iff_lt_log (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem exists_norm_between2 (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hLogHeight2 : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, hqLower, hTwoLe7⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right hLogHeight2).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, norm_prime_eq_inv, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, pow_den_lt_iff_log_lt p q x hx]
    exact (div_lt_iff₀ hLogHeight2).1 hqLower
  · rw [hnorm, pow_num_lt_iff_lt_log p q y hy]
    exact (lt_div_iff₀ hLogHeight2).1 hTwoLe7

theorem mul_pow_eq_mul_pow_mul_ratio_pow (x r s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    x * r ^ n = x * s ^ n * (r / s) ^ n := by
  rw [div_pow]
  field_simp

theorem exists_dominant_indices_both_sides {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) (s : ℝ)
    (hs : 0 < s) : ∃ ε : ℝ, 0 < ε ∧ ε < s ∧ ∃ k k₂ : ℕ,
      (∀ r, s < r → r < s + ε → IsStrictlyDominant P r k) ∧
      (∀ r, s - ε < r → r < s → IsStrictlyDominant P r k₂) := by
  classical
  set f : ℕ → ℝ → ℝ := fun n r => ‖P.coeff n‖ * r ^ n with hf
  have hNonzero : P.support.Nonempty := Polynomial.nonempty_support_iff.mpr hP
  set M := P.support.sup' hNonzero (fun n => f n s) with hM
  set weights5 := P.support.filter (fun n => f n s = M) with hMatrixAux
  have hNonempty9 : weights5.Nonempty := by
    obtain ⟨n, hn, hMBound7⟩ := Finset.exists_mem_eq_sup' hNonzero (fun n => f n s)
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, hMBound7.symm⟩⟩
  set k := weights5.max' hNonempty9 with hkDef2
  set k₂ := weights5.min' hNonempty9 with hK2Def
  have hKMem2 : k ∈ weights5 := Finset.max'_mem _ _
  have hK2Mem2 : k₂ ∈ weights5 := Finset.min'_mem _ _
  have hSPow : k ∈ P.support := (Finset.mem_filter.mp hKMem2).1
  have hK2Support : k₂ ∈ P.support := (Finset.mem_filter.mp hK2Mem2).1
  have hkM : f k s = M := (Finset.mem_filter.mp hKMem2).2
  have hK2Eq2 : f k₂ s = M := (Finset.mem_filter.mp hK2Mem2).2
  have hle : ∀ n ∈ P.support, f n s ≤ M := fun n hn => Finset.le_sup' (fun n => f n s) hn
  have hpos : ∀ n ∈ P.support, ∀ r : ℝ, 0 < r → 0 < f n r := by
    intro n hn r hr
    have hc : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    exact mul_pos (norm_pos_iff.mpr hc) (pow_pos hr n)
  have hZeroTerm : ∀ n, n ∉ P.support → ∀ r, f n r = 0 := by
    intro n hn r
    simp [hf, Polynomial.notMem_support_iff.mp hn]
  have hMPos : 0 < M := hkM ▸ hpos k hSPow s hs
  have hcont : ∀ n, Continuous (f n) := fun n => continuous_const.mul (continuous_pow n)
  have hRealization : ∀ᶠ r in nhds s, ∀ n ∈ P.support.filter (fun n => f n s < M),
      f n r < f k r ∧ f n r < f k₂ r := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hlt : f n s < M := (Finset.mem_filter.mp hn).2
    exact ((hcont n).continuousAt.eventually_lt (hcont k).continuousAt (by rw [hkM]; exact hlt)).and
      ((hcont n).continuousAt.eventually_lt (hcont k₂).continuousAt (by rw [hK2Eq2]; exact hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hRealization
  have hs0 : s ≠ 0 := hs.ne'
  refine ⟨min δ (s / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    k, k₂, ?_, ?_⟩
  · intro r hr1 hR5 n hnk
    show f n r < f k r
    have hr0 : 0 < r := by linarith
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases hMBound7 : f n s = M
      · have hnCompare : n < k := lt_of_le_of_ne
          (Finset.le_max' weights5 n (Finset.mem_filter.mpr ⟨hn, hMBound7⟩)) hnk
        have h1 : 1 < r / s := (one_lt_div hs).mpr hr1
        have e1 := mul_pow_eq_mul_pow_mul_ratio_pow ‖P.coeff n‖ r s hs0 n
        have e2 := mul_pow_eq_mul_pow_mul_ratio_pow ‖P.coeff k‖ r s hs0 k
        change f n r = f n s * (r / s) ^ n at e1
        change f k r = f k s * (r / s) ^ k at e2
        rw [e1, e2, hMBound7, hkM]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h1 hnCompare) hMPos
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) hMBound7
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).1
    · rw [hZeroTerm n hn r]
      exact hpos k hSPow r hr0
  · intro r hr1 hR5 n hnk
    show f n r < f k₂ r
    have hr0 : 0 < r := by linarith [min_le_right δ (s / 2)]
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases hMBound7 : f n s = M
      · have hnCompare : k₂ < n := lt_of_le_of_ne
          (Finset.min'_le weights5 n (Finset.mem_filter.mpr ⟨hn, hMBound7⟩)) (Ne.symm hnk)
        have h0 : 0 < r / s := div_pos hr0 hs
        have h1 : r / s < 1 := (div_lt_one hs).mpr hR5
        have e1 := mul_pow_eq_mul_pow_mul_ratio_pow ‖P.coeff n‖ r s hs0 n
        have e2 := mul_pow_eq_mul_pow_mul_ratio_pow ‖P.coeff k₂‖ r s hs0 k₂
        change f n r = f n s * (r / s) ^ n at e1
        change f k₂ r = f k₂ s * (r / s) ^ k₂ at e2
        rw [e1, e2, hMBound7, hK2Eq2]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ h0 h1 hnCompare) hMPos
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) hMBound7
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).2
    · rw [hZeroTerm n hn r]
      exact hpos k₂ hK2Support r hr0

theorem dim_mul2 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : size2 (γ * δ) = size2 γ + size2 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [size2, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem aeval_ne_zero_of_ratio_approx {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z g : F) (P0 hQZero2 : (PadicAlgCl p)[X])
    (hs : v (g * aeval z hQZero2 / aeval z P0 - 1) < 1) : aeval z P0 ≠ 0 ∧ aeval z hQZero2 ≠ 0 := by
  constructor
  · intro h
    rw [h, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs
  · intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs

theorem dim_aeval_of_strictly_dominant {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ : PadicAlgCl p) (hρ : AdmissibleRadius c 0 ρ) (P : (PadicAlgCl p)[X]) (k : ℕ)
    (hP : IsStrictlyDominant P ‖ρ‖ k) :
    aeval z P ≠ 0 ∧ size2 (H.v 0 ρ (aeval z P)) = Real.log ‖P.coeff k‖ + k * Real.log ‖ρ‖ := by
  have hRhoPos : ρ ≠ 0 := hρ.2.1
  have hk : P.coeff k ≠ 0 := by
    intro h0
    have h1 := hP (k + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at h1
    exact (not_lt.2 (by positivity)) h1
  have hak : P.coeff k * ρ ^ k ≠ 0 := mul_ne_zero hk (pow_ne_zero _ hRhoPos)
  obtain ⟨hle, n, hn⟩ := ray_aeval_eq_max_term H ρ hρ P
  have hRepr3 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hak)
  have hnk : n = k := by
    by_contra hNonzero
    have h1 := hle k
    rw [hn] at h1
    have han : P.coeff n * ρ ^ n ≠ 0 := by
      intro h0
      rw [h0, map_zero, Valuation.map_zero] at h1
      exact hRepr3 (le_antisymm h1 zero_le')
    have hvSpec : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 han)
    rw [le_iff_dim_le_of_order_zero hRepr3 hvSpec (H.real _ _ _) (H.real _ _ _), H.norm, H.norm,
      Real.log_le_log_iff (norm_pos_iff.2 hak) (norm_pos_iff.2 han), norm_mul, norm_mul,
      norm_pow, norm_pow] at h1
    exact absurd (hP n hNonzero) (not_lt.2 h1)
  subst hnk
  refine ⟨fun h0 => hRepr3 (by rw [← hn, h0, Valuation.map_zero]), ?_⟩
  rw [hn, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hk)
    (pow_ne_zero _ (norm_ne_zero_iff.2 hRhoPos)), Real.log_pow]

theorem ray_dim_of_ratio_approx {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ : PadicAlgCl p) (hρ : AdmissibleRadius c 0 ρ) (g : F) (P0 hQZero2 : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z hQZero2 / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : IsStrictlyDominant P0 ‖ρ‖ k) (hQ : IsStrictlyDominant hQZero2 ‖ρ‖ k') :
    size2 (H.v 0 ρ g) = Real.log ‖P0.coeff k‖ - Real.log ‖hQZero2.coeff k'‖ +
      ((k : ℝ) - k') * Real.log ‖ρ‖ := by
  obtain ⟨hP0, hPl⟩ := dim_aeval_of_strictly_dominant H ρ hρ P0 k hP
  obtain ⟨hQNonneg, hQl⟩ := dim_aeval_of_strictly_dominant H ρ hρ hQZero2 k' hQ
  have h1 : H.v 0 ρ (g * aeval z hQZero2 / aeval z P0) = 1 := by
    have h2 := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1)
      (y := g * aeval z hQZero2 / aeval z P0) (by rw [Valuation.map_one]; exact hs)
    rwa [Valuation.map_one] at h2
  have symplecticPoly : H.v 0 ρ (aeval z P0) ≠ 0 := (Valuation.ne_zero_iff _).2 hP0
  have hQEval2 : H.v 0 ρ (aeval z hQZero2) ≠ 0 := (Valuation.ne_zero_iff _).2 hQNonneg
  rw [map_div₀, map_mul, div_eq_one_iff_eq symplecticPoly] at h1
  have hValG : H.v 0 ρ g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact symplecticPoly h1.symm
  have h3 := congrArg size2 h1
  rw [dim_mul2 hValG hQEval2] at h3
  rw [hPl] at h3
  rw [hQl] at h3
  linarith

theorem exists_dominant_pair_near_boundary {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1) (b : Bool)
    (hb : b = false → c ≠ 0) (P0 hQZero2 : (PadicAlgCl p)[X]) (hP : P0 ≠ 0) (hQ : hQZero2 ≠ 0) :
    ∃ k k' : ℕ, ∀ θ : ℝ, θ < 1 → ∃ ρ : PadicAlgCl p, AdmissibleRadius c 0 ρ ∧
      θ < ‖if b then ρ else c / ρ‖ ∧ ‖if b then ρ else c / ρ‖ < 1 ∧
      IsStrictlyDominant P0 ‖ρ‖ k ∧ IsStrictlyDominant hQZero2 ‖ρ‖ k' := by
  cases b
  · have hc : c ≠ 0 := hb rfl
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨hAvgFirst, he1, -, k1_2, -, hkBound5, -⟩ := exists_dominant_indices_both_sides P0 hP ‖c‖ hc0
    obtain ⟨epsSmall, hESq, -, k2, -, hkBound6, -⟩ := exists_dominant_indices_both_sides hQZero2 hQ ‖c‖ hc0
    refine ⟨k1_2, k2, fun θ hθ => ?_⟩
    have hMaxPos2 : (0 : ℝ) < max θ (1 / 2) := lt_max_of_lt_right (by norm_num)
    have hMaxLtOne2 : max θ (1 / 2) < 1 := max_lt hθ (by norm_num)
    have hNormLtDiv : ‖c‖ < ‖c‖ / max θ (1 / 2) := by
      rw [lt_div_iff₀ hMaxPos2]
      nlinarith
    have hy : ‖c‖ < min (min (‖c‖ + hAvgFirst) (‖c‖ + epsSmall)) (min 1 (‖c‖ / max θ (1 / 2))) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min hc1 hNormLtDiv)
    obtain ⟨ρ, h1, h2⟩ := exists_norm_between2 p ‖c‖ _ hc0 hy
    simp only [lt_min_iff] at h2
    obtain ⟨⟨ha, hb'⟩, hFirst, hCLe5⟩ := h2
    have hRhoPos : 0 < ‖ρ‖ := hc0.trans h1
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 hRhoPos, hFirst, ?_⟩, ?_, ?_, hkBound5 _ h1 ha, hkBound6 _ h1 hb'⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact h1
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [lt_div_iff₀ hRhoPos]
      rw [lt_div_iff₀ hMaxPos2] at hCLe5
      nlinarith [le_max_left θ (1 / 2)]
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [div_lt_one hRhoPos]
      exact h1
  · obtain ⟨hAvgFirst, he1, hELeOne, -, k1_2, -, hkBound5⟩ := exists_dominant_indices_both_sides P0 hP 1 one_pos
    obtain ⟨epsSmall, hESq, hE2Eq, -, k2, -, hkBound6⟩ := exists_dominant_indices_both_sides hQZero2 hQ 1 one_pos
    refine ⟨k1_2, k2, fun θ hθ => ?_⟩
    have hx0 : (0 : ℝ) < max (max θ ‖c‖) (max (1 - hAvgFirst) (1 - epsSmall)) :=
      lt_max_of_lt_right (lt_max_of_lt_left (by linarith))
    have hx1 : max (max θ ‖c‖) (max (1 - hAvgFirst) (1 - epsSmall)) < 1 :=
      max_lt (max_lt hθ hc1) (max_lt (by linarith) (by linarith))
    obtain ⟨ρ, h1, h2⟩ := exists_norm_between2 p _ 1 hx0 hx1
    rw [max_lt_iff, max_lt_iff, max_lt_iff] at h1
    obtain ⟨⟨hThetaRho, hCLe5⟩, ha, hb'⟩ := h1
    have hRhoPos : 0 < ‖ρ‖ := (norm_nonneg c).trans_lt hCLe5
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 hRhoPos, h2, ?_⟩, ?_, ?_,
      hkBound5 _ (by linarith) h2, hkBound6 _ (by linarith) h2⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact hCLe5
    · simpa using hThetaRho
    · simpa using h2

theorem germ_dim_lower_of_ray_bounds {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (hg : g ≠ 0) (P0 hQZero2 : (PadicAlgCl p)[X])
    (hs : ∀ ρ, AdmissibleRadius c 0 ρ → H.v 0 ρ (g * aeval z hQZero2 / aeval z P0 - 1) < 1) (x : F)
    (q : ℤ → Prop) (L : ℤ → ℝ)
    (hL : ∀ ρ, AdmissibleRadius c 0 ρ → ∀ k k' : ℕ, IsStrictlyDominant P0 ‖ρ‖ k → IsStrictlyDominant hQZero2 ‖ρ‖ k' →
      q ((k : ℤ) - k') → x ≠ 0 ∧ L ((k : ℤ) - k') ≤ size2 (H.v 0 ρ x))
    (hq : q (if b then secondaryOrder (w g) else -secondaryOrder (w g))) :
    x ≠ 0 ∧ L (if b then secondaryOrder (w g) else -secondaryOrder (w g)) ≤ size2 (w x) := by
  classical
  have hc1 : ‖c‖ < 1 := H.thin
  obtain ⟨hRhoPositive, hRhoPos⟩ : ∃ ρ : PadicAlgCl p, AdmissibleRadius c 0 ρ := by
    obtain ⟨ρ, h1, h2⟩ := exists_norm_between2 p (max ‖c‖ (1 / 2)) 1 (lt_max_of_lt_right (by norm_num))
      (max_lt hc1 (by norm_num))
    rw [max_lt_iff] at h1
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.1 (by linarith [h1.2]), h2, ?_⟩
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact h1.1
  obtain ⟨hEvalPZeroNe, hEvalQNe3⟩ := aeval_ne_zero_of_ratio_approx (H.v 0 hRhoPositive) z g P0 hQZero2 (hs hRhoPositive hRhoPos)
  have hP0 : P0 ≠ 0 := fun h => hEvalPZeroNe (by rw [h, map_zero])
  have hQNonneg : hQZero2 ≠ 0 := fun h => hEvalQNe3 (by rw [h, map_zero])
  obtain ⟨k, k', hMemRadical⟩ := exists_dominant_pair_near_boundary c hc1 b hw.1 P0 hQZero2 hP0 hQNonneg
  obtain ⟨r, hr1, hLogEq⟩ := hw.2 g hg
  obtain ⟨rho4, hA1, he1, hELeOne, hP1, hQLower⟩ := hMemRadical r hr1
  obtain ⟨hRhoMulLe2, hA2, hESq, hE2Eq, hP2, hQBound⟩ := hMemRadical _ hELeOne
  have hOneLe11 := hLogEq rho4 hA1 he1
  have G2 := hLogEq hRhoMulLe2 hA2 (he1.trans hESq)
  have L1 := ray_dim_of_ratio_approx H.toHypotheses2 rho4 hA1 g P0 hQZero2 (hs rho4 hA1) k k' hP1 hQLower
  have L2 := ray_dim_of_ratio_approx H.toHypotheses2 hRhoMulLe2 hA2 g P0 hQZero2 (hs hRhoMulLe2 hA2) k k' hP2 hQBound
  have hFactor : ((k : ℤ) - k') = (if b then secondaryOrder (w g) else -secondaryOrder (w g)) := by
    have hp1 : 0 < ‖rho4‖ := norm_pos_iff.2 hA1.2.1
    have hp2 : 0 < ‖hRhoMulLe2‖ := norm_pos_iff.2 hA2.2.1
    cases b
    · have hc : c ≠ 0 := hw.1 rfl
      simp only [Bool.false_eq_true, if_false, norm_div] at hOneLe11 G2 hESq ⊢
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp1.ne'] at hOneLe11
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp2.ne'] at G2
      have hlt : ‖hRhoMulLe2‖ < ‖rho4‖ := by
        rwa [div_lt_div_iff_of_pos_left (norm_pos_iff.2 hc) hp1 hp2] at hESq
      have hl : Real.log ‖hRhoMulLe2‖ < Real.log ‖rho4‖ := Real.log_lt_log hp2 hlt
      have h0 : ((k : ℝ) - k' + secondaryOrder (w g)) * (Real.log ‖rho4‖ - Real.log ‖hRhoMulLe2‖) = 0 := by
        linear_combination (hOneLe11 - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = -(secondaryOrder (w g) : ℝ))
      · linarith
    · simp only [if_true] at hOneLe11 G2 hESq ⊢
      have hl : Real.log ‖rho4‖ < Real.log ‖hRhoMulLe2‖ := Real.log_lt_log hp1 hESq
      have h0 : ((k : ℝ) - k' - secondaryOrder (w g)) * (Real.log ‖rho4‖ - Real.log ‖hRhoMulLe2‖) = 0 := by
        linear_combination (hOneLe11 - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = (secondaryOrder (w g) : ℝ))
      · linarith
  have hq' : q ((k : ℤ) - k') := by rw [hFactor]; exact hq
  have hx0 : x ≠ 0 := (hL rho4 hA1 k k' hP1 hQLower hq').1
  refine ⟨hx0, ?_⟩
  rw [← hFactor]
  obtain ⟨hRep4, hFiberLe, hFiberSpec2⟩ := hw.2 x hx0
  by_contra hlt
  push_neg at hlt
  set B : ℝ := (secondaryOrder (w x) : ℝ) with hB
  set δ : ℝ := L ((k : ℤ) - k') - size2 (w x) with hδ
  have hDeltaNonneg : 0 < δ := by rw [hδ]; linarith
  have hB1 : 0 < |B| + 1 := by positivity
  have hExp : Real.exp (-(δ / (|B| + 1))) < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  obtain ⟨ρ, hA, he, heBound2, hP, hQ⟩ := hMemRadical (max hRep4 (Real.exp (-(δ / (|B| + 1)))))
    (max_lt hFiberLe hExp)
  rw [max_lt_iff] at he
  have hePos : 0 < ‖if b then ρ else c / ρ‖ := (Real.exp_pos _).trans he.2
  have hLogNonneg : Real.log ‖if b then ρ else c / ρ‖ < 0 := Real.log_neg hePos heBound2
  have hLogBound2 : -(δ / (|B| + 1)) < Real.log ‖if b then ρ else c / ρ‖ :=
    (Real.lt_log_iff_exp_lt hePos).2 he.2
  have hGAtX := hFiberSpec2 ρ hA he.1
  have hLogAux2 := (hL ρ hA k k' hP hQ hq').2
  rw [hGAtX] at hLogAux2
  have h1 : B * Real.log ‖if b then ρ else c / ρ‖ ≤
      |B| * (-Real.log ‖if b then ρ else c / ρ‖) := by
    rw [← abs_of_neg hLogNonneg, ← abs_mul]
    exact le_abs_self _
  have h2 : |B| * (-Real.log ‖if b then ρ else c / ρ‖) ≤ |B| * (δ / (|B| + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |B| * (δ / (|B| + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ hB1]
    nlinarith [abs_nonneg B]
  have h4 : L ((k : ℤ) - k') ≤ size2 (w x) + B * Real.log ‖if b then ρ else c / ρ‖ := by
    rw [hB]; exact hLogAux2
  linarith

theorem germ_dim_const_eq_log_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (hc : ∀ t : PadicAlgCl p, secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p)
    (ht : t ≠ 0) : size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  have hNonzero : algebraMap (PadicAlgCl p) F t ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 ht
  obtain ⟨r, hr1, hρ⟩ := hw.2 _ hNonzero
  have hThin : ‖c‖ < 1 := H.thin
  have key : ∃ ρ : PadicAlgCl p, AdmissibleRadius c 0 ρ ∧ r < ‖if b then ρ else c / ρ‖ := by
    cases b with
    | true =>
      obtain ⟨ρ, h1, h2⟩ := exists_norm_between2 p (max (max r ‖c‖) (1 / 2)) 1
        (lt_max_of_lt_right (by norm_num)) (max_lt (max_lt hr1 hThin) (by norm_num))
      have hh : (1 / 2 : ℝ) < ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) h1
      refine ⟨ρ, ⟨Or.inr rfl, ?_, h2, ?_⟩, ?_⟩
      · intro h0
        rw [h0, norm_zero] at hh
        linarith
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
      · rw [if_pos rfl]
        exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    | false =>
      have hc0 : c ≠ 0 := hw.1 rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      have hmPos : 0 < max r ‖c‖ := lt_of_lt_of_le hcpos (le_max_right _ _)
      have hm1 : max r ‖c‖ < 1 := max_lt hr1 hThin
      have hy : ‖c‖ < min 1 (‖c‖ / max r ‖c‖) :=
        lt_min hThin (by rw [lt_div_iff₀ hmPos]; nlinarith)
      obtain ⟨ρ, h1, h2⟩ := exists_norm_between2 p ‖c‖ (min 1 (‖c‖ / max r ‖c‖)) hcpos hy
      have hRhoPos2 : 0 < ‖ρ‖ := hcpos.trans h1
      refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 hRhoPos2, lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩, ?_⟩
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
      · have h3 : ‖ρ‖ < ‖c‖ / max r ‖c‖ := lt_of_lt_of_le h2 (min_le_right _ _)
        rw [lt_div_iff₀ hmPos] at h3
        rw [if_neg (by decide), norm_div, lt_div_iff₀ hRhoPos2]
        nlinarith [le_max_left r ‖c‖]
  obtain ⟨ρ, hA, hgt⟩ := key
  have h := hρ ρ hA hgt
  rw [H.norm, hc t] at h
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  linarith

end rat_restricts_of_param_ne_zero
theorem rat_restricts_of_param_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (e : Σ x, (A.S x).Dir) (hc : A.c (A.mkLabeled e).1 ≠ 0) : IsLogDerivativeCompatible (A.S e.1) e.2 := by
  classical
  obtain ⟨i, b, hib⟩ : ∃ i b, A.mkLabeled e = (i, b) := ⟨_, _, rfl⟩
  have hci : A.c i ≠ 0 := by rw [hib] at hc; exact hc
  have hW : (A.H i).Germ b ((A.S e.1).w e.2) := by
    have h := (A.germ e).1
    rw [hib] at h
    exact h
  obtain ⟨hKappa, hKappaPos, hst⟩ := A.one4 i
  have hst' : ∀ a ρ, AdmissibleRadius (A.c i) a ρ → (A.H i).v a ρ
      (D (A.z i) / (algebraMap (PadicAlgCl p) F hKappa * A.z i) - 1) < 1 := by
    intro a ρ h
    have h1 := hst a ρ h
    rwa [if_neg hci] at h1
  have hconst : ∀ t : PadicAlgCl p, t ≠ 0 →
      size2 ((A.S e.1).w e.2 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun t ht => rat_restricts_of_param_ne_zero.germ_dim_const_eq_log_norm (A.H i) b _ hW (fun t => (A.S e.1).const e.2 t) t ht
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : PadicAlgCl p,
      ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖ →
      D g / g - algebraMap (PadicAlgCl p) F (hKappa * τ) ≠ 0 ∧
      Real.log (‖hKappa‖ * max ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        size2 ((A.S e.1).w e.2 (D g / g - algebraMap (PadicAlgCl p) F (hKappa * τ))) := by
    intro g hg τ hτ
    obtain ⟨P0, hQZero2, hs, -⟩ := (A.H i).split g hg
    have hn : ‖(((if b then secondaryOrder ((A.S e.1).w e.2 g) else -secondaryOrder ((A.S e.1).w e.2 g)) : ℤ) :
        PadicAlgCl p)‖ = ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ := by
      split_ifs <;> simp
    have key := rat_restricts_of_param_ne_zero.germ_dim_lower_of_ray_bounds (A.H i) b _ hW g hg P0 hQZero2 (fun ρ hρ => hs 0 ρ hρ)
      (D g / g - algebraMap (PadicAlgCl p) F (hKappa * τ))
      (fun n : ℤ => ‖(n : PadicAlgCl p)‖ ≠ ‖τ‖)
      (fun n : ℤ => Real.log (‖hKappa‖ * max ‖(n : PadicAlgCl p)‖ ‖τ‖))
      (fun ρ hρ k k' hP hQ hq => rat_restricts_of_param_ne_zero.log_deriv_dim_lower_of_norm_ne
          (A.H i).toHypotheses2 hKappa hKappaPos hst' ρ hρ g hg
        P0 hQZero2 (hs 0 ρ hρ) k k' hP hQ τ hq)
      (by rw [hn]; exact hτ)
    beta_reduce at key
    rw [hn] at key
    exact key
  refine ⟨hKappa, hKappaPos, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : secondaryOrder ((A.S e.1).w e.2 g) = 0
    · rw [hm]
      simp
    have hmAux2 : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 hmAux2
    obtain ⟨hNonzero, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at hNonzero hle
    have e1 : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F hKappa =
        algebraMap (PadicAlgCl p) F (((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * hKappa) := by
      rw [map_mul, map_intCast]
    have hAuxBound6 : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * hKappa ≠ 0 := mul_ne_zero hmAux2 hKappaPos
    rw [e1, rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le (A.S e.1) e.2
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 hAuxBound6) hNonzero, hconst _ hAuxBound6, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have hMapKappaNeZero : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have hOrderNorm : ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ = ‖κ / hKappa‖ := by
      by_contra hNonzero
      obtain ⟨hx, hle⟩ := hbound g hg (κ / hKappa) hNonzero
      rw [mul_div_cancel₀ _ hKappaPos] at hx hle
      have hle' : (A.S e.1).projectedUnitValuation (algebraMap (PadicAlgCl p) F κ) ≤
          (A.S e.1).projectedUnitValuation (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le (A.S e.1) e.2 hMapKappaNeZero hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖hKappa‖ * ‖κ / hKappa‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hKappaPos)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have hmAux2 : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at hOrderNorm
      exact div_ne_zero hκ' hKappaPos hOrderNorm
    have hAuxBound6 : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * hKappa ≠ 0 := mul_ne_zero hmAux2 hKappaPos
    have hnorm : ‖((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * hKappa‖ = ‖κ‖ := by
      rw [norm_mul, hOrderNorm, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hKappaPos)]
    have e1 : ((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F hKappa =
        algebraMap (PadicAlgCl p) F (((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * hKappa) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((secondaryOrder ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * hKappa)
        ≠ 0 := (_root_.map_ne_zero _).2 hAuxBound6
    rw [e1]
    apply le_antisymm
    · rw [rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le (A.S e.1) e.2 hm0 hMapKappaNeZero,
        hconst _ hAuxBound6, hconst _ hκ', hnorm]
    · rw [rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le (A.S e.1) e.2 hMapKappaNeZero hm0,
        hconst _ hAuxBound6, hconst _ hκ', hnorm]

theorem valuation_order_div4 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x / y) = secondaryOrder x - secondaryOrder y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [toAdd_div]
  change -((Multiplicative.toAdd a).2 - (Multiplicative.toAdd b).2) =
    -(Multiplicative.toAdd a).2 - -(Multiplicative.toAdd b).2
  ring

theorem order_neg_of_dim_zero_of_one_lt (x : Γ) (h0 : size2 x = 0) (h1 : 1 < x) : secondaryOrder x < 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact absurd h1 (by simp)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h1
  have h2 := Prod.Lex.lt_iff.mp h1
  change (Multiplicative.toAdd a).1 = 0 at h0
  change -(Multiplicative.toAdd a).2 < 0
  rcases h2 with h2 | ⟨_, h2⟩
  · exact absurd h2 (by change ¬ (0:ℝ) < (Multiplicative.toAdd a).1; rw [h0]; exact lt_irrefl 0)
  · change (0:ℤ) < (Multiplicative.toAdd a).2 at h2
    omega

theorem exists_pos_order_of_deriv_div_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (hF : RegularDerivationWithConstantKernel D) (g h : F) (hD : D (g / h) ≠ 0) :
    ∃ i a, InOpenDiscOrAnnulus (A.c i) a ∧ 0 < secondaryOrder ((A.H i).u a (g / h)) ∧
      (secondaryOrder ((A.H i).u a g) ≠ 0 ∨ secondaryOrder ((A.H i).u a h) ≠ 0) := by
  have hg : g ≠ 0 := by rintro rfl; simp at hD
  have hh : h ≠ 0 := by rintro rfl; simp at hD
  have hex : ∃ u, IsGeometricValuation (PadicAlgCl p) u ∧ ¬ u (h / g) ≤ 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨c, hc⟩ := hF.const (h / g) hn
    apply hD
    have hq : g / h = algebraMap (PadicAlgCl p) F c⁻¹ := by
      rw [map_inv₀, ← hc, inv_div]
    rw [hq, Derivation.map_algebraMap]
  obtain ⟨u, hu, hu1⟩ := hex
  have reduction_main2 : secondaryOrder (u (h / g)) ≠ 0 := (order_neg_of_dim_zero_of_one_lt _ (hu.1 _) (not_le.mp hu1)).ne
  obtain ⟨i, a, ha, hiff⟩ := A.all u hu ⟨_, reduction_main2⟩
  refine ⟨i, a, ha, ?_⟩
  have hWitness := ((A.H i).place a ha).1
  have hv1 : 1 < (A.H i).u a (h / g) := not_le.mp (fun hle => hu1 ((hiff _).mpr hle))
  have hneg := order_neg_of_dim_zero_of_one_lt _ (hWitness.1 _) hv1
  have hg0 : (A.H i).u a g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hhNonneg2 : (A.H i).u a h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [map_div₀, valuation_order_div4 _ _ hhNonneg2 hg0] at hneg
  rw [map_div₀, valuation_order_div4 _ _ hg0 hhNonneg2]
  refine ⟨by omega, ?_⟩
  by_contra hc
  push Not at hc
  omega

theorem finite_exceptional_charts {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (base : Set F) (hb : base.Finite) :
    {j | A.c j ≠ 0 ∨ ∃ a, InOpenDiscOrAnnulus (A.c j) a ∧ ∃ g ∈ base, secondaryOrder ((A.H j).u a g) ≠ 0}.Finite := by
  classical
  have := A.finite
  have h1 : {j | A.c j ≠ 0}.Finite := by
    refine (Set.finite_range fun stageCost : A.V × Bool =>
      (A.mkLabeled ⟨stageCost.1, (A.two stageCost.1).choose stageCost.2⟩).1).subset ?_
    intro j hj
    obtain ⟨e, he⟩ := A.jet_block_map_eq_top j true (fun h => absurd h (by simp))
    obtain ⟨b, hb'⟩ := (A.two e.1).choose_spec e.2 (by
      rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]; exact hj)
    refine ⟨(e.1, b), ?_⟩
    show (A.mkLabeled ⟨e.1, (A.two e.1).choose b⟩).1 = j
    rw [← hb']
    rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]
  have h2 : (⋃ g ∈ base, {i | ∃ a, InOpenDiscOrAnnulus (A.c i) a ∧ secondaryOrder ((A.H i).u a g) ≠ 0}).Finite :=
    hb.biUnion fun g _ => A.unmatched_card_bound_of_mixing g
  refine (h1.union h2).subset ?_
  rintro j (hj | ⟨a, ha, g, hg, hga⟩)
  · exact Or.inl hj
  · exact Or.inr (Set.mem_biUnion hg ⟨a, ha, hga⟩)


end RadiusTransitions

end ArithmeticCore.PadicCubicGrowth
