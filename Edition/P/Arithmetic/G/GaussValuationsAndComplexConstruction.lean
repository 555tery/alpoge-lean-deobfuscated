/- Reading edition
Combines finite separation of Gauss valuations, directional derivative bounds, and a graph
maximum principle to construct valuation complexes with cores under the stated hypotheses.
-/

import P.Arithmetic.C.CharTwoRingNormalization
import P.Arithmetic.A.AttainedGaussNormCalculus
import P.Arithmetic.C.CharTwoValuedFieldGrowth
import P.Arithmetic.R.ResidueFieldDirectionValuations
import P.Arithmetic.D.DiagonalOcticFinitenessReductions

noncomputable section

namespace ArithmeticCore.GaussNorm

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth


namespace complex_existence_reduction

def mk (a : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem dim_mk (a : ℝ) (n : ℤ) : size2 (mk a n) = a := by simp [size2, mk]

theorem valuation_order_mk (a : ℝ) (n : ℤ) : secondaryOrder (mk a n) = n := by simp [secondaryOrder, mk]

theorem eq_mk_dim_valuation_order (γ : Γ) (h : γ ≠ 0) : γ = mk (size2 γ) (secondaryOrder γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, size2, secondaryOrder]

theorem mk_mul_mk2 (a b : ℝ) (m n : ℤ) : mk a m * mk b n = mk (a + b) (m + n) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex ((a, -m) + (b, -n)) = toLex (a + b, -(m + n))
  simp only [Prod.mk_add_mk, neg_add]

theorem mk_zpow (a : ℝ) (n m : ℤ) : mk a n ^ m = mk (m * a) (m * n) := by
  simp only [mk, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 2
  show toLex (m • (a, -n)) = _
  simp [zsmul_eq_mul]

theorem mk_le_mk_iff2 (a b : ℝ) (m n : ℤ) : mk a m ≤ mk b n ↔ a < b ∨ a = b ∧ n ≤ m := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem one_eq_mk_zero_zero : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl

theorem le_one_iff_order_nonneg_of_dim_zero (γ : Γ) (h : size2 γ = 0) : γ ≤ 1 ↔ 0 ≤ secondaryOrder γ := by
  by_cases h0 : γ = 0
  · subst h0; simp [secondaryOrder]
  rw [eq_mk_dim_valuation_order γ h0, h, one_eq_mk_zero_zero, mk_le_mk_iff2, valuation_order_mk]
  simp

theorem dim_nonpos_of_le_one2 {γ : Γ} (h : γ ≤ 1) : size2 γ ≤ 0 := by
  by_cases h0 : γ = 0
  · subst h0; simp [size2]
  rw [eq_mk_dim_valuation_order γ h0, one_eq_mk_zero_zero, mk_le_mk_iff2] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem eq_one_of_dim_order_zero7 {γ : Γ} (h0 : γ ≠ 0) (h1 : size2 γ = 0) (h2 : secondaryOrder γ = 0) : γ = 1 := by
  rw [eq_mk_dim_valuation_order γ h0, h1, h2, one_eq_mk_zero_zero]

theorem valuation_order_mul23 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  rw [eq_mk_dim_valuation_order a ha, eq_mk_dim_valuation_order b hb, mk_mul_mk2, valuation_order_mk,
      valuation_order_mk, valuation_order_mk]

theorem dim_mul19 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  rw [eq_mk_dim_valuation_order a ha, eq_mk_dim_valuation_order b hb, mk_mul_mk2, dim_mk, dim_mk, dim_mk]

theorem lt_one_of_edge_transport {γ γ' : Γ} (len : ℝ) (hg0 : γ ≠ 0) (h1 : secondaryOrder γ' = -secondaryOrder γ)
    (h2 : size2 γ' = size2 γ - len * secondaryOrder γ) (h3 : γ ≤ 1 ↔ γ' ≤ 1) (h : γ < 1) : γ' < 1 := by
  refine lt_of_le_of_ne (h3.1 h.le) fun he => ?_
  have hl : size2 γ' = 0 := by rw [he, one_eq_mk_zero_zero, dim_mk]
  have ho : secondaryOrder γ' = 0 := by rw [he, one_eq_mk_zero_zero, valuation_order_mk]
  have reduction_main2 : secondaryOrder γ = 0 := by omega
  have hlg : size2 γ = 0 := by rw [reduction_main2] at h2; simp at h2; linarith
  exact (ne_of_lt h) (eq_one_of_dim_order_zero7 hg0 hlg reduction_main2)

end complex_existence_reduction

namespace complex_existence_reduction

section
variable {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]

theorem place_constant_le_one {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl 2) u) (r : PadicAlgCl 2) :
    u (algebraMap (PadicAlgCl 2) F r) ≤ 1 :=
  (le_one_iff_order_nonneg_of_dim_zero _ (hu.1 _)).2 (hu.2 r).ge

theorem valuation_eq_one_of_order_eq_zero2 {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl 2) u) {g : F} (hg : g ≠ 0)
    (h : secondaryOrder (u g) = 0) : u g = 1 := by
  rw [eq_mk_dim_valuation_order _ ((Valuation.ne_zero_iff u).2 hg), hu.1, h, one_eq_mk_zero_zero]

theorem valuation_order_sub_one_le_deriv {D : Derivation (PadicAlgCl 2) F F} (hF : RegularDerivationWithConstantKernel D)
    {u : Valuation F Γ}
    (hu : IsGeometricValuation (PadicAlgCl 2) u) {π : F} (hπ : secondaryOrder (u π) = 1) (g : F) (hg : D g ≠ 0) :
    secondaryOrder (u g) - 1 ≤ secondaryOrder (u (D g)) := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hPiNeZero : π ≠ 0 := by rintro rfl; simp [secondaryOrder] at hπ
  have hPiU : u π = mk 0 1 := by rw [eq_mk_dim_valuation_order _ ((Valuation.ne_zero_iff u).2 hPiNeZero), hu.1, hπ]
  set k := secondaryOrder (u g) with hk
  have hHom2 : u g = mk 0 k := by rw [eq_mk_dim_valuation_order _ ((Valuation.ne_zero_iff u).2 hg0), hu.1]
  set h := g * π ^ (-k) with hh
  have hhOne : u h = 1 := by
    rw [hh, map_mul, map_zpow₀, hHom2, hPiU, mk_zpow, mk_mul_mk2, one_eq_mk_zero_zero]
    simp
  have hDerivAux : u (D h) ≤ 1 := hF.reg u hu h hhOne.le
  have hDpi : u (D π) ≤ 1 := hF.reg u hu π (by rw [hPiU, one_eq_mk_zero_zero, mk_le_mk_iff2]; simp)
  have hgh : g = h * π ^ k := by
    rw [hh, mul_assoc, ← zpow_add₀ hPiNeZero]; simp
  have auxiliaryBlockCompatibility : π * D g = (k : F) * h * π ^ k * D π + π * π ^ k * D h := by
    rw [hgh, Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ hPiNeZero]
    simp only [smul_eq_mul, zsmul_eq_mul]
    field_simp
  have hpk : u (π ^ k) = u g := by rw [map_zpow₀, hPiU, mk_zpow, hHom2]; simp
  have hFactorBound : u (k : F) ≤ 1 := by
    rw [show (k : F) = algebraMap (PadicAlgCl 2) F (k : PadicAlgCl 2) by simp]
    exact place_constant_le_one hu _
  have hle : u (π * D g) ≤ u g := by
    rw [auxiliaryBlockCompatibility]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_mul, hhOne, hpk]
      calc u (k : F) * 1 * u g * u (D π) ≤ 1 * 1 * u g * 1 := by gcongr
        _ = u g := by simp
    · rw [map_mul, map_mul, hpk]
      calc u π * u g * u (D h) ≤ 1 * u g * 1 := by
            gcongr
            rw [hPiU, one_eq_mk_zero_zero, mk_le_mk_iff2]; simp
        _ = u g := by simp
  have hKey : u (D g) = mk 0 (secondaryOrder (u (D g))) := by
    have := eq_mk_dim_valuation_order _ ((Valuation.ne_zero_iff u).2 hg)
    rwa [hu.1] at this
  rw [map_mul, hPiU, hKey, hHom2, mk_mul_mk2, mk_le_mk_iff2] at hle
  rcases hle with h1 | ⟨_, h1⟩
  · simp at h1
  · omega

theorem valuation_const_le_of_norm_le {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : Hypotheses2 D z c)
    (a ρ x y : PadicAlgCl 2) (hxy : ‖x‖ ≤ ‖y‖) :
    H.v a ρ (algebraMap (PadicAlgCl 2) F x) ≤ H.v a ρ (algebraMap (PadicAlgCl 2) F y) := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (norm_le_zero_iff.mp (by simpa using hxy))
  have h1 : H.v a ρ (algebraMap (PadicAlgCl 2) F x) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hx)
  have h2 : H.v a ρ (algebraMap (PadicAlgCl 2) F y) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
  rw [eq_mk_dim_valuation_order _ h1, eq_mk_dim_valuation_order _ h2, H.real, H.real, H.norm, H.norm, mk_le_mk_iff2]
  rcases (Real.log_le_log (norm_pos_iff.2 hx) hxy).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

variable {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : SquareStepRayCover l D}

theorem grid_boundary_of_height_bound (hF : RegularDerivationWithConstantKernel D) {base base' : Set F} (hb : base ⊆ base')
    {T : A.I × PadicAlgCl 2 → Set F} (N : RootedSquareComplex A base' T) (e : Σ x, (N.S x).Dir)
    (h : A.HasOrderControlAwayFromBase base' (N.src e) ((N.S e.1).w e.2)) : (N.S e.1).HasStableIntegralSubalgebra base e.2 := by
  obtain ⟨P, hP, hw⟩ := h
  have hLabelBound : ∀ b ∈ P, IsGeometricValuation (PadicAlgCl 2) ((A.H (N.src e).1).u b) := fun b hb =>
    ((A.H (N.src e).1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl 2) F :=
    { carrier := {g | ∀ b ∈ P, (A.H (N.src e).1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      add_mem' := fun {x y} hx hy b hb =>
        (Valuation.map_add _ _ _).trans (max_le (hx b hb) (hy b hb))
      algebraMap_mem' := fun r b hb => place_constant_le_one (hLabelBound b hb) r }
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩,
    fun g hg => ⟨fun b hb => ?_, fun b hb => ?_, hw g hg⟩⟩
  · exact (le_one_iff_order_nonneg_of_dim_zero _ ((hLabelBound b hb).1 g)).2 ((hP b hb).2 g (hb' hg)).ge
  · by_cases hg0 : g = 0
    · simp [hg0]
    rw [map_inv₀, valuation_eq_one_of_order_eq_zero2 (hLabelBound b hb) hg0 ((hP b hb).2 g (hb' hg)), inv_one]
  · exact hF.reg _ (hLabelBound b hb) g (hg b hb)
  · rw [(N.upperRay e).2.1]
    exact (A.H (N.src e).1).proveFueterPolyaFromIntegerStatement _ b g (hP b hb).1 (hg b hb)
where hb' {g : F} (hg : g ∈ base) : g ∈ base' := hb hg

end
end complex_existence_reduction

namespace complex_existence_reduction
section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F
section coneMetricMatrix
variable [IsUltrametricDist K] [IsAlgClosed K]

theorem to_absolute_value_apply (x : K) : NormedField.toAbsoluteValue K x = ‖x‖ := rfl

theorem gauss_norm_X_sub_C (r : K) :
    (Polynomial.X - Polynomial.C r).gaussNorm (NormedField.toAbsoluteValue K) 1 = max 1 ‖r‖ := by
  have c0 : (Polynomial.X - Polynomial.C r).coeff 0 = -r := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  have c1 : (Polynomial.X - Polynomial.C r).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero]
  have c2 : ∀ i, (Polynomial.X - Polynomial.C r).coeff (i + 2) = 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega), sub_zero]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · unfold Polynomial.gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i _ => ?_
      match i with
      | 0 => rw [c0, to_absolute_value_apply, norm_neg, pow_zero, mul_one]; exact le_max_right _ _
      | 1 => rw [c1, to_absolute_value_apply, norm_one, one_pow, mul_one]; exact le_max_left _ _
      | i + 2 => rw [c2 i, to_absolute_value_apply, norm_zero, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_left _ _)
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 1)
    rwa [c1, to_absolute_value_apply, norm_one, one_pow, mul_one] at this
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 0)
    rwa [c0, to_absolute_value_apply, norm_neg, pow_zero, mul_one] at this

theorem exists_constant_value_linear_factor (w : Valuation F Γ) (hN : isNormCompatible K w) {t : F} (h1 : w t =
    1) (hs : ∀ c : K, ¬ w (t - ι c) < 1)
    (r : K) : ∃ m : K, ‖m‖ = max 1 ‖r‖ ∧ w (t - ι r) = w (ι m) := by
  by_cases hr : ‖r‖ ≤ 1
  · refine ⟨1, by simp [max_eq_left hr], ?_⟩
    rw [map_one, map_one]
    refine le_antisymm ((w.map_sub _ _).trans (max_le h1.le ?_)) (not_lt.1 (hs r))
    simpa using (hN r 1).2 (by simpa using hr)
  · push_neg at hr
    refine ⟨r, (max_eq_right hr.le).symm, w.map_sub_eq_of_lt_right ?_⟩
    rw [h1]
    have : ¬ w (ι r) ≤ w (ι 1) := fun h => (not_le.2 hr) (by simpa using (hN r 1).1 h)
    simpa using lt_of_not_ge this

theorem exists_constant_value_gauss_norm (w : Valuation F Γ) (hN : isNormCompatible K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) (P : Polynomial K) :
    ∃ m : K, ‖m‖ = P.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧ w (Polynomial.aeval t P) = w (ι m) := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm : ∀ P Q : Polynomial K, (P * Q).gaussNorm (NormedField.toAbsoluteValue K) 1 =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 * Q.gaussNorm (NormedField.toAbsoluteValue K) 1 :=
    fun P Q => Polynomial.gaussNorm_mul (c := 1) (hna := hna) (hc := one_pos) (p := P) (q := Q)
  have hProdBound : ∀ s : Multiset K, ∃ m : K,
      ‖m‖ = (s.map fun a => Polynomial.X - Polynomial.C a).prod.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧
      w (Polynomial.aeval t (s.map fun a => Polynomial.X - Polynomial.C a).prod) = w (ι m) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [Multiset.map_zero, Multiset.prod_zero, ← map_one Polynomial.C, Polynomial.gaussNorm_C, to_absolute_value_apply]
    | cons r s ih =>
      obtain ⟨m, hm1, hHalfBound⟩ := ih
      obtain ⟨m', hOneLeM, hSumBound31⟩ := exists_constant_value_linear_factor w hN h1 hs r
      refine ⟨m' * m, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hm, gauss_norm_X_sub_C, norm_mul, hOneLeM, hm1]
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [hHalfBound, hSumBound31]
  obtain ⟨m, hFirst, h2'⟩ := hProdBound P.roots
  have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨P.leadingCoeff * m, ?_, ?_⟩
  · conv_rhs => rw [← e]
    rw [hm, Polynomial.gaussNorm_C, to_absolute_value_apply, norm_mul, hFirst]
  · conv_lhs => rw [← e]
    simp only [map_mul, Polynomial.aeval_C]
    rw [h2']

theorem mem_centered_of_sub_not_lt_one (w : Valuation F Γ) (hN : isNormCompatible K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) : w ∈ gaussValuations K t := by
  refine ⟨hN, fun P => ?_⟩
  obtain ⟨m, hm, e⟩ := exists_constant_value_gauss_norm w hN h1 hs P
  rw [e]
  refine le_antisymm ?_ (Finset.sup_le fun n _ => (hN _ _).2 ?_)
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P)
    rw [to_absolute_value_apply, one_pow, mul_one] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, norm_zero] at hi
      rw [hi, norm_eq_zero] at hm
      simp [hm]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun n => w (ι (P.coeff n)))
        (Polynomial.mem_support_iff.2 h0))
      exact le_antisymm ((hN _ _).2 (by rw [hm, hi])) ((hN _ _).2 (by rw [hm, hi]))
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P) (hc := zero_le_one) (i := n)
    rw [to_absolute_value_apply, one_pow, mul_one] at this
    rw [hm]; exact this
end coneMetricMatrix

end
end complex_existence_reduction

namespace complex_existence_reduction

section
variable {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {l : PadicAlgCl 2 → PadicAlgCl 2}
  {D : Derivation (PadicAlgCl 2) F F} {A : SquareStepRayCover l D}

theorem direction_bound_of_place_agreement {pairing_radical_bound : (F → F) → Set F} {base' : Set F} {T : A.I × PadicAlgCl 2 → Set F}
    (hF : RegularDerivationWithConstantKernel D) (hT : ∀ σ, pairing_radical_bound ((A.H σ.1).δ σ.2) ⊆ T σ) (N :
        RootedSquareComplex A base' T)
    (e : Σ x, (N.S x).Dir) (h : A.agreesWithPlaceOn (T (N.src e)) (N.src e) ((N.S e.1).w e.2)) :
    (N.S e.1).hasCompatibleOrderValuation (pairing_radical_bound ((N.S e.1).δ e.2)) 0 e.2 := by
  obtain ⟨hIn, hT'⟩ := h
  obtain ⟨hLabelBound, hπ⟩ := (A.H (N.src e).1).place (N.src e).2 hIn
  refine ⟨(A.H (N.src e).1).u (N.src e).2, hLabelBound.1, hLabelBound.2, fun g hg => ⟨fun h0 => ?_, ?_⟩,
    fun g => ?_, ?_⟩
  · exact (le_one_iff_order_nonneg_of_dim_zero _ (hLabelBound.1 _)).1 (hF.reg _ hLabelBound g
      ((le_one_iff_order_nonneg_of_dim_zero _ (hLabelBound.1 _)).2 h0))
  · have := valuation_order_sub_one_le_deriv hF hLabelBound hπ g hg
    omega
  · rw [(N.upperRay e).2.1]
    exact ((A.H (N.src e).1).centre _ g hIn).1
  · rw [(N.upperRay e).2.1]
    exact fun g hg => ⟨(hT' g (hT _ hg)).1, (hT' g (hT _ hg)).2.1⟩

def restrictedComplex (hF : RegularDerivationWithConstantKernel D) {base base' : Set F} (hb : base ⊆ base')
    {pairing_radical_bound : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, pairing_radical_bound ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : RootedSquareComplex A base' T) : Complex 2 (PadicAlgCl 2) F D base pairing_radical_bound where
  V := N.V
  finite := N.finite
  root := N.root
  S := N.S
  Edge := N.Edge
  symm := N.symm
  kinds := fun x d => by
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (grid_boundary_of_height_bound hF hb N ⟨x, d⟩ h))
    · exact Or.inr (Or.inr ⟨0, le_rfl, direction_bound_of_place_agreement hF hT N ⟨x, d⟩ h⟩)
  edge := fun e e' hE => by
    obtain ⟨hs, len, hlen, hg⟩ := N.edge e e' hE
    have h1 := (N.upperRay e).2.1
    have h2 := (N.upperRay e').2.1
    refine ⟨by rw [h1, h2, hs], len, hlen, fun g hg' => hg g (hT _ ?_)⟩
    rw [h1] at hg'
    exact hg'
  conn := N.conn

theorem exists_mark_of_nonzero_base_order {base base' : Set F} (hb : base ⊆ base') {pairing_radical_bound : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, pairing_radical_bound ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : RootedSquareComplex A base' T) (u : Valuation F Γ) (hu : IsGeometricValuation (PadicAlgCl 2) u)
    (hbu : ∃ g ∈ base, secondaryOrder (u g) ≠ 0) : ∃ x d, ValuationResidueCompatibility 2 (PadicAlgCl 2)
        (pairing_radical_bound ((N.S x).δ d)) ((N.S x).w d)
      ((N.S x).δ d) u := by
  obtain ⟨g, hg, reduction_main2⟩ := hbu
  obtain ⟨i, a, hIn, hiff⟩ := A.all u hu ⟨g, reduction_main2⟩
  have hWitness : u.IsEquiv ((A.H i).u a) := Valuation.isEquiv_of_val_le_one hiff
  have hLabelBound := ((A.H i).place a hIn).1
  have hg0 : g ≠ 0 := by rintro rfl; simp [secondaryOrder] at reduction_main2
  have hValNe10 : secondaryOrder ((A.H i).u a g) ≠ 0 := by
    intro h0
    have h1 := valuation_eq_one_of_order_eq_zero2 hLabelBound hg0 h0
    have h2 : u g ≤ 1 := (hiff g).2 h1.le
    have h3 : u g⁻¹ ≤ 1 := (hiff g⁻¹).2 (by rw [map_inv₀, h1, inv_one])
    have h4 : 0 ≤ secondaryOrder (u g) := (le_one_iff_order_nonneg_of_dim_zero _ (hu.1 _)).1 h2
    have h5 : 0 ≤ secondaryOrder (u g⁻¹) := (le_one_iff_order_nonneg_of_dim_zero _ (hu.1 _)).1 h3
    have h6 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
    rw [eq_mk_dim_valuation_order _ ((Valuation.ne_zero_iff u).2 hg0), eq_mk_dim_valuation_order _ ((Valuation.ne_zero_iff u).2
      (inv_ne_zero hg0)), mk_mul_mk2, one_eq_mk_zero_zero] at h6
    have h7 := congrArg secondaryOrder h6
    rw [valuation_order_mk, valuation_order_mk] at h7
    omega
  obtain ⟨e, hse, productConfig⟩ := N.marks i a hIn ⟨g, hb hg, hValNe10⟩
  have hδ : (N.S e.1).δ e.2 = (A.H i).δ a := by rw [(N.upperRay e).2.1, hse]
  have hRay := (N.upperRay e).1
  rw [hse] at hRay
  refine ⟨e.1, e.2, ?_⟩
  rw [hδ]
  refine ⟨fun g hg => ⟨fun hw => (hiff g).2 ((productConfig.2 g (hT (i, a) hg)).2.1 hw),
    fun c hc hlt => (productConfig.2 g (hT (i, a) hg)).2.2 c hc (hWitness.lt_one_iff_lt_one.1 hlt)⟩, ?_⟩
  intro g c hc hlt
  obtain ⟨t', ht', hnorm⟩ := ((A.H i).centre a g hIn).2 c hc (hWitness.lt_one_iff_lt_one.1 hlt)
  refine ⟨t', hWitness.lt_one_iff_lt_one.2 ht', ?_⟩
  rw [(A.H i).constants5 a c, ← map_sub, show ((2 : ℕ) : F) = algebraMap (PadicAlgCl 2) F ((2 : ℕ) :
      PadicAlgCl 2) from (map_natCast _ 2).symm,
    ← map_mul, ← map_mul]
  refine hRay.2.2 _ _ fun ρ _ => valuation_const_le_of_norm_le (A.H i).toHypotheses2 a ρ _ _ ?_
  rw [norm_mul]
  exact hnorm

def restrictedCore (hF : RegularDerivationWithConstantKernel D) {base base' : Set F} (hb : base ⊆ base')
    {pairing_radical_bound : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, pairing_radical_bound ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : RootedSquareComplex A base' T) : Core (restrictedComplex hF hb hT N) where
  core := N.core
  up := N.up
  permutePairing := N.permutePairing
  height := N.height
  side := fun e e' hE => by
    rcases N.side e e' hE with h | h | ⟨h1, h2, h3, _, h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)
  full := fun g hg h hh hD => N.full g (hb hg) h (hb hh) hD
  marks := fun u hu hbu => exists_mark_of_nonzero_base_order hb hT N u hu hbu

end

theorem not_gauss_at_constant {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {w : Valuation F Γ}
    {c : PadicAlgCl 2} (hw : w ∈ gaussValuations (PadicAlgCl 2) (algebraMap (PadicAlgCl 2) F c)) : False := by
  have h := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C]
    simp
  have h2 := Finset.le_sup (f := fun n => w (algebraMap (PadicAlgCl 2) F
    ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← h] at h2
  simp [Polynomial.coeff_X_one, Polynomial.coeff_C] at h2

end complex_existence_reduction

namespace complex_existence_reduction

def lam {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {D : Derivation (PadicAlgCl 2) F F}
    (S : DirectionalValuationSystem 2 (PadicAlgCl 2) F D) (s t : F) (k : ℕ) : ℝ :=
  size2 (S.projectedUnitValuation s) - k * max 0 (size2 (S.projectedUnitValuation t))

def IsGaussPoint {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {D : Derivation (PadicAlgCl 2) F F}
    (S : DirectionalValuationSystem 2 (PadicAlgCl 2) F D) (t : F) : Prop :=
  S.projectedUnitValuation t = 1 ∧ ∀ c : PadicAlgCl 2, ¬ S.projectedUnitValuation (t - algebraMap (PadicAlgCl 2) F c) < 1

theorem vertex_constant_mono {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : SquareStepRayCover l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : RootedSquareComplex A base T) (x : N.V)
    (c c' : PadicAlgCl 2) (h : ‖c‖ ≤ ‖c'‖) :
    (N.S x).projectedUnitValuation (algebraMap (PadicAlgCl 2) F c) ≤ (N.S x).projectedUnitValuation (algebraMap (PadicAlgCl 2) F c') := by
  refine base_indicator_le_of_direction_le2 (N.S x) (N.up x) ?_
  exact (N.upperRay ⟨x, N.up x⟩).1.2.2 _ _ fun ρ _ =>
    valuation_const_le_of_norm_le (A.H (N.src ⟨x, N.up x⟩).1).toHypotheses2 _ ρ _ _ h

theorem vertex_constant_lt_one {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : SquareStepRayCover l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : RootedSquareComplex A base T) (x : N.V)
    (m : PadicAlgCl 2) (hm : ‖m‖ < 1) :
    (N.S x).projectedUnitValuation (algebraMap (PadicAlgCl 2) F m) < 1 := by
  have h2 : (0 : ℝ) < ‖(2 : PadicAlgCl 2)‖ := norm_pos_iff.2 two_ne_zero
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h2 hm
  have hle := vertex_constant_mono N x (m ^ k) 2 (by rw [norm_pow]; exact hk.le)
  have hs := (N.S x).small
  replace hs : (N.S x).projectedUnitValuation (algebraMap (PadicAlgCl 2) F 2) < 1 := by
    rw [map_ofNat]; simpa using hs
  have hPowBound8 : (N.S x).projectedUnitValuation (algebraMap (PadicAlgCl 2) F m) ^ k < 1 := by
    rw [← map_pow, ← map_pow]; exact lt_of_le_of_lt hle hs
  by_contra hc
  exact (not_lt.2 (one_le_pow_of_one_le' (not_lt.1 hc) k)) hPowBound8

theorem vertex_respects_constant_norm {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : SquareStepRayCover l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : RootedSquareComplex A base T) (x : N.V) :
    isNormCompatible (PadicAlgCl 2) (N.S x).projectedUnitValuation := by
  intro c c'
  refine ⟨fun h => ?_, vertex_constant_mono N x c c'⟩
  by_contra hlt'
  have hlt : ‖c'‖ < ‖c‖ := lt_of_not_ge hlt'
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  have hm : ‖c' / c‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hc)]; exact hlt
  have h1 := vertex_constant_lt_one N x _ hm
  have hw : (N.S x).projectedUnitValuation (algebraMap (PadicAlgCl 2) F c) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)
  have e : algebraMap (PadicAlgCl 2) F c' =
      algebraMap (PadicAlgCl 2) F (c' / c) * algebraMap (PadicAlgCl 2) F c := by
    rw [← map_mul, div_mul_cancel₀ _ hc]
  rw [e, map_mul] at h
  have := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hw)
  rw [one_mul] at this
  exact absurd h (not_le.2 this)

theorem atlas_ray_constant_mono {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : SquareStepRayCover l D)
    {s : A.I × PadicAlgCl 2} {w : Valuation F Γ} (hR : A.IsOddRayValuation s w) {x y : PadicAlgCl 2}
    (h : ‖x‖ ≤ ‖y‖) : w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y) :=
  hR.2.2 _ _ fun ρ _ => valuation_const_le_of_norm_le (A.H s.1).toHypotheses2 s.2 ρ x y h

theorem constant_strict_mono_of_lt_one {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {w : Valuation F Γ}
    (hs : ∀ c : PadicAlgCl 2, ‖c‖ < 1 → w (algebraMap (PadicAlgCl 2) F c) < 1)
    {x y : PadicAlgCl 2} (h : ‖x‖ < ‖y‖) :
    w (algebraMap (PadicAlgCl 2) F x) < w (algebraMap (PadicAlgCl 2) F y) := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg x))
  have h1 : ‖x / y‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hy)]; exact h
  have h2 : w (algebraMap (PadicAlgCl 2) F y) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
  have e : algebraMap (PadicAlgCl 2) F x =
      algebraMap (PadicAlgCl 2) F (x / y) * algebraMap (PadicAlgCl 2) F y := by
    rw [← map_mul, div_mul_cancel₀ _ hy]
  rw [e, map_mul]
  calc _ < 1 * w (algebraMap (PadicAlgCl 2) F y) :=
        mul_lt_of_lt_one_left (zero_lt_iff.2 h2) (hs _ h1) |>.trans_eq (one_mul _).symm
    _ = _ := one_mul _

theorem valuation_order_pow_of_ne_zero {γ : Γ} (h : γ ≠ 0) (n : ℕ) : secondaryOrder (γ ^ n) = n * secondaryOrder γ := by
  rw [eq_mk_dim_valuation_order γ h, ← zpow_natCast, mk_zpow, valuation_order_mk, valuation_order_mk]

theorem lt_of_mul_lt_mul_right3 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hn
  exact (not_lt.2 (mul_le_mul_of_nonneg_right (not_lt.1 hn) zero_le)) h

theorem exists_dominant_polynomial_term {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, secondaryOrder (w (algebraMap (PadicAlgCl 2) F c)) = 0) {x : F}
    (hx : secondaryOrder (w x) ≠ 0) {R : Polynomial (PadicAlgCl 2)} (hR : R ≠ 0) :
    ∃ i ∈ R.support, w (Polynomial.aeval x R - algebraMap (PadicAlgCl 2) F (R.coeff i) * x ^ i) <
      w (algebraMap (PadicAlgCl 2) F (R.coeff i) * x ^ i) := by
  have hx0 : w x ≠ 0 := by
    intro h
    rw [h] at hx
    exact hx (by simp [secondaryOrder])
  have hNonzero : ∀ n ∈ R.support, w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n) ≠ 0 := by
    intro n hn
    rw [map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2
      ((map_ne_zero _).2 (Polynomial.mem_support_iff.1 hn))) (pow_ne_zero _ hx0)
  have reduction_main2 : ∀ n ∈ R.support,
      secondaryOrder (w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n)) = n * secondaryOrder (w x) := by
    intro n hn
    have ha := (Valuation.ne_zero_iff w).2
      ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 (Polynomial.mem_support_iff.1 hn))
    rw [map_mul, map_pow, valuation_order_mul23 ha (pow_ne_zero _ hx0), h0, valuation_order_pow_of_ne_zero hx0, zero_add]
  obtain ⟨i, hi, hmax⟩ := R.support.exists_max_image
    (fun n => w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n))
    (Polynomial.support_nonempty.2 hR)
  refine ⟨i, hi, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    ← Finset.sum_erase_eq_sub hi]
  refine Valuation.map_sum_lt w (hNonzero i hi) fun n hn => lt_of_le_of_ne
    (hmax n (Finset.mem_of_mem_erase hn)) fun he => (Finset.ne_of_mem_erase hn) ?_
  have := congrArg secondaryOrder he
  rw [reduction_main2 n (Finset.mem_of_mem_erase hn), reduction_main2 i hi] at this
  exact_mod_cast mul_right_cancel₀ hx this

theorem aeval_sub_constant_lt_one {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (hle : ∀ c : PadicAlgCl 2, ‖c‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F c) ≤ 1)
    {x : Fin 3 → F} (hx : ∀ k, w (x k) < 1) {B : MvPolynomial (Fin 3) (PadicAlgCl 2)}
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) :
    w (MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0)) < 1 := by
  have e : MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0) =
      ∑ m ∈ B.support.erase 0,
        algebraMap (PadicAlgCl 2) F (B.coeff m) * m.prod fun k n => x k ^ n := by
    nth_rewrite 1 [B.as_sum]
    rw [map_sum]
    simp only [MvPolynomial.aeval_monomial]
    by_cases h0 : (0 : Fin 3 →₀ ℕ) ∈ B.support
    · rw [Finset.sum_erase_eq_sub h0, Finsupp.prod_zero_index, mul_one]
    · have : B.coeff 0 = 0 := by simpa using h0
      rw [this, map_zero, sub_zero, Finset.erase_eq_of_notMem h0]
  rw [e]
  refine Valuation.map_sum_lt w one_ne_zero fun m hm => ?_
  have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.2 hm0
  have hp : w (m.prod fun k n => x k ^ n) < 1 := by
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hk, map_mul, map_prod]
    have h1 : ∏ j ∈ m.support.erase k, w (x j ^ m j) ≤ 1 :=
      Finset.prod_le_one fun j _ => by rw [map_pow]; exact pow_le_one' (hx j).le _
    have h2 : w (x k ^ m k) < 1 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hk)
      rw [hn, pow_succ, map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' (hx k).le _)) (hx k)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle _ (hB m))) hp

theorem aeval_ratio_residue_bounds {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (hle : ∀ c : PadicAlgCl 2, ‖c‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F c) ≤ 1)
    (hBase4 : ∀ c : PadicAlgCl 2, ‖c‖ = 1 → w (algebraMap (PadicAlgCl 2) F c) = 1)
    {x : Fin 3 → F} (hx : ∀ k, w (x k) < 1) {A B : MvPolynomial (Fin 3) (PadicAlgCl 2)}
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval x A / MvPolynomial.aeval x B) ≤ 1 ∧
    w (MvPolynomial.aeval x A / MvPolynomial.aeval x B -
      algebraMap (PadicAlgCl 2) F (A.coeff 0 / B.coeff 0)) < 1 := by
  have hA' := aeval_sub_constant_lt_one w hle hx hA
  have hB' := aeval_sub_constant_lt_one w hle hx hB
  have hb : w (algebraMap (PadicAlgCl 2) F (B.coeff 0)) = 1 := hBase4 _ hB0
  have hBEstimate : w (MvPolynomial.aeval x B) = 1 :=
    (Valuation.map_eq_of_sub_lt w (by rwa [hb])).trans hb
  have hEvalBNe : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, map_zero] at hBEstimate
    exact zero_ne_one hBEstimate
  have hNonneg6 : B.coeff 0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hB0
    exact zero_ne_one hB0
  have hEvalBNe2 : algebraMap (PadicAlgCl 2) F (B.coeff 0) ≠ 0 := (map_ne_zero _).2 hNonneg6
  have ha : w (algebraMap (PadicAlgCl 2) F (A.coeff 0)) ≤ 1 := hle _ (hA 0)
  refine ⟨?_, ?_⟩
  · rw [map_div₀, hBEstimate, div_one]
    have e : MvPolynomial.aeval x A = (MvPolynomial.aeval x A -
        algebraMap (PadicAlgCl 2) F (A.coeff 0)) + algebraMap (PadicAlgCl 2) F (A.coeff 0) := by
      ring
    rw [e]
    exact Valuation.map_add_le w hA'.le ha
  · have e : MvPolynomial.aeval x A / MvPolynomial.aeval x B -
        algebraMap (PadicAlgCl 2) F (A.coeff 0 / B.coeff 0) =
        ((MvPolynomial.aeval x A - algebraMap (PadicAlgCl 2) F (A.coeff 0)) *
          algebraMap (PadicAlgCl 2) F (B.coeff 0) - algebraMap (PadicAlgCl 2) F (A.coeff 0) *
          (MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0))) /
        (MvPolynomial.aeval x B * algebraMap (PadicAlgCl 2) F (B.coeff 0)) := by
      rw [map_div₀]
      field_simp
      ring
    rw [e, map_div₀, map_mul, hBEstimate, hb, mul_one, div_one]
    refine Valuation.map_sub_lt w ?_ ?_
    · rw [map_mul, hb, mul_one]
      exact hA'
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hB'

theorem coeff_value_le_normalized_aeval {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : Hypotheses2 D z c)
    {a ρ : PadicAlgCl 2} (hρ : AdmissibleRadius c a ρ) (P : Polynomial (PadicAlgCl 2)) {n : ℕ}
    (hn : n ∈ P.support) : H.v a ρ (algebraMap (PadicAlgCl 2) F (P.coeff n)) ≤
      H.v a ρ (Polynomial.aeval ((z - algebraMap (PadicAlgCl 2) F a) /
        algebraMap (PadicAlgCl 2) F ρ) P) := by
  rw [H.coneMetricMatrix a ρ hρ P]
  exact Finset.le_sup (f := fun n => H.v a ρ (algebraMap (PadicAlgCl 2) F (P.coeff n))) hn

theorem normalized_aeval_le_constant {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : Hypotheses2 D z c)
    {a ρ : PadicAlgCl 2} (hρ : AdmissibleRadius c a ρ) (P : Polynomial (PadicAlgCl 2)) (t : PadicAlgCl 2)
    (h : ∀ n, ‖P.coeff n‖ ≤ ‖t‖) : H.v a ρ (Polynomial.aeval ((z - algebraMap (PadicAlgCl 2) F a) /
        algebraMap (PadicAlgCl 2) F ρ) P) ≤ H.v a ρ (algebraMap (PadicAlgCl 2) F t) := by
  rw [H.coneMetricMatrix a ρ hρ P]
  exact Finset.sup_le fun n _ => valuation_const_le_of_norm_le H a ρ _ _ (h n)

theorem valuation_order_constant_mul_pow {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, secondaryOrder (w (algebraMap (PadicAlgCl 2) F c)) = 0) {x : F} (hx : w x ≠ 0)
    {p : PadicAlgCl 2} (hp : p ≠ 0) (n : ℕ) :
    secondaryOrder (w (algebraMap (PadicAlgCl 2) F p * x ^ n)) = n * secondaryOrder (w x) := by
  have ha := (Valuation.ne_zero_iff w).2 ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hp)
  rw [map_mul, map_pow, valuation_order_mul23 ha (pow_ne_zero _ hx), h0, valuation_order_pow_of_ne_zero hx, zero_add]

theorem exists_taylor_ratio_approximation {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, secondaryOrder (w (algebraMap (PadicAlgCl 2) F c)) = 0)
    (hle : ∀ x y : PadicAlgCl 2, ‖x‖ ≤ ‖y‖ →
      w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y))
    {z g u : F} {a u0 c : PadicAlgCl 2} {P Q : Polynomial (PadicAlgCl 2)}
    (reduction_main2 : secondaryOrder (w (z - algebraMap (PadicAlgCl 2) F a)) ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (e : g * Polynomial.aeval z Q = u * Polynomial.aeval z P)
    (hu0 : w (u - algebraMap (PadicAlgCl 2) F u0) < 1) (hu : w u = 1)
    (hc1 : w (algebraMap (PadicAlgCl 2) F c) = 1)
    (hc : w (g - algebraMap (PadicAlgCl 2) F c) < 1) :
    ∃ i ∈ (Polynomial.taylor a P).support,
      ‖c - u0 * (Polynomial.taylor a P).coeff i / (Polynomial.taylor a Q).coeff i‖ < 1 := by
  set x := z - algebraMap (PadicAlgCl 2) F a with hx
  have hx0 : w x ≠ 0 := fun h => reduction_main2 (by rw [h]; simp [secondaryOrder])
  have ht : ∀ R : Polynomial (PadicAlgCl 2),
      Polynomial.aeval z R = Polynomial.aeval x (Polynomial.taylor a R) := by
    intro R
    rw [Polynomial.taylor_apply, Polynomial.aeval_comp]
    simp [hx]
  have hP' : Polynomial.taylor a P ≠ 0 := by rwa [Ne, Polynomial.taylor_eq_zero]
  have hQ' : Polynomial.taylor a Q ≠ 0 := by rwa [Ne, Polynomial.taylor_eq_zero]
  obtain ⟨i, hi, hPi⟩ := exists_dominant_polynomial_term w h0 reduction_main2 hP'
  obtain ⟨j, hj, hjAux3⟩ := exists_dominant_polynomial_term w h0 reduction_main2 hQ'
  have hp0 := Polynomial.mem_support_iff.1 hi
  have hqPos2 := Polynomial.mem_support_iff.1 hj
  rw [ht P, ht Q] at e
  set p := (Polynomial.taylor a P).coeff i with hp
  set q := (Polynomial.taylor a Q).coeff j with hq
  set TenVarPoly := Polynomial.aeval x (Polynomial.taylor a P) with hPx
  set evalQ := Polynomial.aeval x (Polynomial.taylor a Q) with hQx
  have hPApply : w TenVarPoly = w (algebraMap (PadicAlgCl 2) F p * x ^ i) := Valuation.map_eq_of_sub_lt w hPi
  have hQAux2 : w evalQ = w (algebraMap (PadicAlgCl 2) F q * x ^ j) := Valuation.map_eq_of_sub_lt w hjAux3
  have hw0 : w (algebraMap (PadicAlgCl 2) F u0) = 1 := by
    rw [← hu]
    exact Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap, hu]; exact hu0)
  have hg1 : w g = 1 := by
    rw [← hc1]
    exact Valuation.map_eq_of_sub_lt w (by rwa [hc1])
  have hVEq : w (algebraMap (PadicAlgCl 2) F p * x ^ i) =
      w (algebraMap (PadicAlgCl 2) F q * x ^ j) := by
    have h := congrArg w e
    rw [map_mul, map_mul, hg1, hu, one_mul, one_mul, hPApply, hQAux2] at h
    exact h.symm
  obtain rfl : j = i := by
    have h := congrArg secondaryOrder hVEq
    rw [valuation_order_constant_mul_pow w h0 hx0 hp0, valuation_order_constant_mul_pow w h0 hx0 hqPos2] at h
    exact_mod_cast (mul_right_cancel₀ reduction_main2 h).symm
  have hm0 : w (algebraMap (PadicAlgCl 2) F q * x ^ j) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hqPos2)) (pow_ne_zero _ hx0)
  have hpos := zero_lt_iff.2 hm0
  have hAlgEq : algebraMap (PadicAlgCl 2) F (c * q - u0 * p) * x ^ j =
      algebraMap (PadicAlgCl 2) F c * (algebraMap (PadicAlgCl 2) F q * x ^ j - evalQ) +
      (algebraMap (PadicAlgCl 2) F c - g) * evalQ + (g * evalQ - u * TenVarPoly) +
      (u - algebraMap (PadicAlgCl 2) F u0) * TenVarPoly +
      algebraMap (PadicAlgCl 2) F u0 * (TenVarPoly - algebraMap (PadicAlgCl 2) F p * x ^ j) := by
    rw [map_sub, map_mul, map_mul]
    ring
  have hlt : w (algebraMap (PadicAlgCl 2) F (c * q - u0 * p) * x ^ j) <
      w (algebraMap (PadicAlgCl 2) F q * x ^ j) := by
    rw [hAlgEq, e, sub_self, add_zero]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_) ?_
    · rw [map_mul, hc1, one_mul, Valuation.map_sub_swap]
      exact hjAux3
    · rw [map_mul, hQAux2, Valuation.map_sub_swap]
      exact mul_lt_of_lt_one_left hpos hc
    · rw [map_mul, hPApply, hVEq]
      exact mul_lt_of_lt_one_left hpos hu0
    · rw [map_mul, hw0, one_mul, ← hVEq]
      exact hPi
  rw [map_mul, map_mul] at hlt
  have h1 := lt_of_mul_lt_mul_right3 hlt
  have h2 : ‖c * q - u0 * p‖ < ‖q‖ := by
    by_contra hn
    exact (not_lt.2 (hle _ _ (not_lt.1 hn))) h1
  refine ⟨j, hi, ?_⟩
  have e2 : c - u0 * p / q = (c * q - u0 * p) / q := by field_simp
  rw [e2, norm_div, div_lt_one (norm_pos_iff.2 hqPos2)]
  exact h2

theorem exists_finite_residue_representatives {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : SquareStepRayCover l D)
    (hA : A.HasAdmissibleFactorizations) (s : A.I × PadicAlgCl 2) (g : F) :
    ∃ S : Finset (PadicAlgCl 2), ∀ w : Valuation F Γ, A.IsOddRayValuation s w →
      (∀ c : PadicAlgCl 2, secondaryOrder (w (algebraMap (PadicAlgCl 2) F c)) = 0) →
      (∀ c : PadicAlgCl 2, ‖c‖ < 1 → w (algebraMap (PadicAlgCl 2) F c) < 1) →
      (∀ h, w h ≤ 1 → ∃ c : PadicAlgCl 2, w (h - algebraMap (PadicAlgCl 2) F c) < 1) →
      w g ≤ 1 → ∀ c : PadicAlgCl 2, w (g - algebraMap (PadicAlgCl 2) F c) < 1 →
      ∃ c' ∈ S, ‖c - c'‖ < 1 ∧ w (g - algebraMap (PadicAlgCl 2) F c') < 1 := by
  classical
  obtain ⟨η, Φ, hE, hFBound2, hPBound⟩ := hA s.1
  have hZero : A.z s.1 ≠ 0 := fun h => hE.free (h ▸ isAlgebraic_zero)
  have hPz : ∀ R : Polynomial (PadicAlgCl 2), R ≠ 0 → Polynomial.aeval (A.z s.1) R ≠ 0 :=
    fun R hR h => hE.free ⟨R, hR, h⟩
  by_cases hg : g = 0
  · refine ⟨{0}, fun w hR _ hs _ _ c hc => ⟨0, Finset.mem_singleton_self _, ?_, ?_⟩⟩
    · rw [sub_zero]
      by_contra hn
      have h1 := atlas_ray_constant_mono A hR (x := 1) (y := c) (by simpa using not_lt.1 hn)
      rw [hg, zero_sub, Valuation.map_neg] at hc
      rw [map_one, map_one] at h1
      exact (lt_irrefl _) (lt_of_le_of_lt h1 hc)
    · simp [hg]
  obtain ⟨P, Q, -, hP0, hQNonneg, hu, hu'⟩ := hPBound g hg
  obtain ⟨A1, hBOne, hA1, hB1, hFactorNeZero, he1⟩ := hu
  obtain ⟨A2, hMonoParams, hA2, hTwoLe, hTotalHeightAux, hESq⟩ := hu'
  refine ⟨insert 0 ((Polynomial.taylor s.2 P).support.image fun i => A1.coeff 0 / hBOne.coeff 0 *
    (Polynomial.taylor s.2 P).coeff i / (Polynomial.taylor s.2 Q).coeff i), ?_⟩
  intro w hR h0 hs hres hg1 c hc
  have hle : ∀ x y : PadicAlgCl 2, ‖x‖ ≤ ‖y‖ →
      w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y) :=
    fun x y h => atlas_ray_constant_mono A hR h
  have hLeOne2 : ∀ x : PadicAlgCl 2, ‖x‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F x) ≤ 1 :=
    fun x h => by simpa using hle x 1 (by simpa using h)
  have hBase4 : ∀ x : PadicAlgCl 2, ‖x‖ = 1 → w (algebraMap (PadicAlgCl 2) F x) = 1 :=
    fun x h => le_antisymm (hLeOne2 x h.le) (by simpa using hle 1 x (by simp [h]))
  by_cases hc1 : ‖c‖ < 1
  · refine ⟨0, Finset.mem_insert_self _ _, by simpa using hc1, ?_⟩
    rw [map_zero, sub_zero]
    have e : g = (g - algebraMap (PadicAlgCl 2) F c) + algebraMap (PadicAlgCl 2) F c := by ring
    rw [e]
    exact Valuation.map_add_lt w hc (hs c hc1)
  have hwc : w (algebraMap (PadicAlgCl 2) F c) = 1 := by
    have h1 : w 1 ≤ w (algebraMap (PadicAlgCl 2) F c) := by simpa using hle 1 c (by simpa using hc1)
    have hSign5 : w g = w (algebraMap (PadicAlgCl 2) F c) :=
      Valuation.map_eq_of_sub_lt w (lt_of_lt_of_le (by simpa using hc) h1)
    refine hBase4 c (le_antisymm (not_lt.1 fun h => ?_) (by simpa using hc1))
    have h2 := constant_strict_mono_of_lt_one hs (x := 1) (y := c) (by simpa using h)
    rw [map_one, map_one, ← hSign5] at h2
    exact (not_lt.2 hg1) h2
  obtain ⟨hRhoPositive, hRhoPos⟩ : ∃ ρ, AdmissibleRadius (A.c s.1) s.2 ρ := by
    by_contra hn
    have h1 := hR.2.2 1 0 fun ρ hρ => absurd ⟨ρ, hρ⟩ hn
    simp at h1
  have hodd := hR.2.1
  have reduction_main2 : secondaryOrder (w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2)) ≠ 0 := fun h => by
    rw [h] at hodd
    simp at hodd
  have hA7 : ‖s.2‖ < 1 := by
    rcases hR.1 with h | h
    · exact h.1
    · simp [h]
  have hza : w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) < 1 := by
    have h1 : w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) ≤ w 1 := hR.2.2 _ _ fun ρ hρ => by
      have e : A.z s.1 - algebraMap (PadicAlgCl 2) F s.2 = Polynomial.aeval
          ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
          (Polynomial.C ρ * Polynomial.X) := by
        simp [mul_div_cancel₀ _ ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1)]
      rw [e, ← map_one (algebraMap (PadicAlgCl 2) F)]
      refine normalized_aeval_le_constant (A.H s.1).toHypotheses2 hρ _ 1 fun n => ?_
      rw [Polynomial.coeff_C_mul_X]
      split_ifs
      · simpa using hρ.2.2.1.le
      · simp
    rw [map_one] at h1
    refine lt_of_le_of_ne h1 fun he => ?_
    rw [he] at hodd
    simp [one_eq_mk_zero_zero, valuation_order_mk] at hodd
  have hLt : w (A.z s.1) < 1 := by
    have e : A.z s.1 = (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) +
        algebraMap (PadicAlgCl 2) F s.2 := by ring
    rw [e]
    exact Valuation.map_add_lt w hza (hs _ hA7)
  have hwz : w (A.z s.1) ≠ 0 := (Valuation.ne_zero_iff _).2 hZero
  have hcz : w (algebraMap (PadicAlgCl 2) F (A.c s.1) / A.z s.1) < 1 := by
    by_cases hc0 : A.c s.1 = 0
    · simp [hc0]
    by_cases ha0 : s.2 = 0
    · have h1 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) ≤ w (A.z s.1) :=
        hR.2.2 _ _ fun ρ hρ => by
          have e : A.z s.1 = Polynomial.aeval
              ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
              (Polynomial.C ρ * Polynomial.X) := by
            simp [ha0, mul_div_cancel₀ _ ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1)]
          have hSelection : (Polynomial.C ρ * Polynomial.X).coeff 1 = ρ := by simp
          refine le_trans (le_trans (valuation_const_le_of_norm_le _ _ _ _ ((Polynomial.C ρ * Polynomial.X).coeff 1) ?_)
            (coeff_value_le_normalized_aeval _ hρ _ ?_)) (le_of_eq (congrArg ((A.H s.1).v s.2 ρ) e.symm))
          · have h4 := hρ.2.2.2
            rw [ha0, norm_zero, max_eq_right (norm_nonneg _)] at h4
            rw [hSelection]
            exact h4.le
          · rw [Polynomial.mem_support_iff, hSelection]
            exact hρ.2.1
      have h2 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) < w (A.z s.1) := by
        refine lt_of_le_of_ne h1 fun he => reduction_main2 ?_
        rw [ha0, map_zero, sub_zero, ← he, h0]
      rw [map_div₀]
      refine lt_of_mul_lt_mul_right3 (c := w (A.z s.1)) ?_
      rw [div_mul_cancel₀ _ hwz, one_mul]
      exact h2
    · have hIn : InOpenDiscOrAnnulus (A.c s.1) s.2 := hR.1.resolve_right ha0
      have hca : ‖A.c s.1‖ < ‖s.2‖ := hIn.2.resolve_left hc0
      have hq : ‖A.c s.1 / s.2‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 ha0)]
        exact hca
      have h1 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) ≤
          w (A.z s.1 * algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2)) :=
        hR.2.2 _ _ fun ρ hρ => by
          have e : A.z s.1 * algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2) = Polynomial.aeval
              ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
              (Polynomial.C (ρ * (A.c s.1 / s.2)) * Polynomial.X + Polynomial.C (A.c s.1)) := by
            have h5 := (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1
            have h6 := (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 ha0
            simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_div₀]
            field_simp
            ring
          have hSelection : (Polynomial.C (ρ * (A.c s.1 / s.2)) * Polynomial.X +
              Polynomial.C (A.c s.1)).coeff 0 = A.c s.1 := by simp
          rw [e]
          refine le_trans (valuation_const_le_of_norm_le _ _ _ _ _ (le_of_eq (congrArg norm hSelection.symm)))
            (coeff_value_le_normalized_aeval _ hρ _ ?_)
          rw [Polynomial.mem_support_iff, hSelection]
          exact hc0
      rw [map_mul] at h1
      rw [map_div₀]
      refine lt_of_mul_lt_mul_right3 (c := w (A.z s.1)) ?_
      rw [div_mul_cancel₀ _ hwz, one_mul]
      calc _ ≤ w (A.z s.1) * w (algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2)) := h1
        _ < w (A.z s.1) * 1 := by
          rw [mul_comm, mul_comm _ (1 : Γ)]
          exact mul_lt_of_lt_one_left (zero_lt_iff.2 hwz) (hs _ hq) |>.trans_eq (one_mul _).symm
        _ = _ := mul_one _
  have hη : w η < 1 := by
    have h1 : w η ≤ 1 := by
      have h2 := hR.2.2 η 1 fun ρ hρ => by rw [map_one]; exact (hFBound2.small _ ρ hρ).le
      rwa [map_one] at h2
    obtain ⟨r, hr⟩ := hres η h1
    by_cases hr1 : ‖r‖ < 1
    · have e : η = (η - algebraMap (PadicAlgCl 2) F r) + algebraMap (PadicAlgCl 2) F r := by ring
      rw [e]
      exact Valuation.map_add_lt w hr (hs r hr1)
    exfalso
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr1
    have hWitness : ∀ ρ, AdmissibleRadius (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ (η - algebraMap (PadicAlgCl 2) F r) =
        (A.H s.1).v s.2 ρ (algebraMap (PadicAlgCl 2) F r) := fun ρ hρ =>
      Valuation.map_sub_eq_of_lt_right _ (lt_of_lt_of_le (hFBound2.small _ ρ hρ)
        (by simpa using valuation_const_le_of_norm_le (A.H s.1).toHypotheses2 s.2 ρ 1 r (by simpa using not_lt.1 hr1)))
    have hNonzero : η - algebraMap (PadicAlgCl 2) F r ≠ 0 := by
      intro h
      have h2 := hWitness hRhoPositive hRhoPos
      rw [h, map_zero] at h2
      exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hr0)) h2.symm
    have h2 : w ((η - algebraMap (PadicAlgCl 2) F r)⁻¹) ≤ w (algebraMap (PadicAlgCl 2) F r⁻¹) :=
      hR.2.2 _ _ fun ρ hρ => by
        simp only [map_inv₀]
        rw [hWitness ρ hρ]
    have h3 : w (algebraMap (PadicAlgCl 2) F r⁻¹) ≤ 1 :=
      hLeOne2 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 hr1))
    have h4 : (1 : Γ) ≤ w (η - algebraMap (PadicAlgCl 2) F r) := by
      calc (1 : Γ) = w ((η - algebraMap (PadicAlgCl 2) F r)⁻¹) *
            w (η - algebraMap (PadicAlgCl 2) F r) := by
            rw [← map_mul, inv_mul_cancel₀ hNonzero, map_one]
        _ ≤ 1 * w (η - algebraMap (PadicAlgCl 2) F r) :=
            mul_le_mul_of_nonneg_right (h2.trans h3) zero_le
        _ = _ := one_mul _
    exact (not_lt.2 h4) hr
  have hx3 : ∀ k, w (![A.z s.1, algebraMap (PadicAlgCl 2) F (A.c s.1) / A.z s.1, η] k) < 1 := by
    intro k
    fin_cases k
    · exact hLt
    · exact hcz
    · exact hη
  obtain ⟨hu1, hu0⟩ := aeval_ratio_residue_bounds w hLeOne2 hBase4 hx3 hA1 hB1 hFactorNeZero
  obtain ⟨hUnitAlg, -⟩ := aeval_ratio_residue_bounds w hLeOne2 hBase4 hx3 hA2 hTwoLe hTotalHeightAux
  rw [← he1] at hu1 hu0
  rw [← hESq] at hUnitAlg
  have hPz0 := hPz P hP0
  have hEvalPos := hPz Q hQNonneg
  have hw1 : w (g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P) = 1 := by
    refine le_antisymm hu1 (not_lt.1 fun h => ?_)
    have h2 := mul_lt_one_of_lt_of_le h hUnitAlg
    have e1 : g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P *
        (Polynomial.aeval (A.z s.1) P / (g * Polynomial.aeval (A.z s.1) Q)) = 1 := by
      field_simp
    rw [← map_mul, e1, map_one] at h2
    exact lt_irrefl _ h2
  have e : g * Polynomial.aeval (A.z s.1) Q =
      g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P *
        Polynomial.aeval (A.z s.1) P := by
    rw [div_mul_cancel₀ _ hPz0]
  obtain ⟨i, hi, hci⟩ := exists_taylor_ratio_approximation w h0 hle reduction_main2 hP0 hQNonneg e hu0 hw1 hwc hc
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), hci, ?_⟩
  have e2 : ∀ c' : PadicAlgCl 2, g - algebraMap (PadicAlgCl 2) F c' =
      (g - algebraMap (PadicAlgCl 2) F c) + algebraMap (PadicAlgCl 2) F (c - c') := by
    intro c'
    rw [map_sub]
    ring
  rw [e2]
  exact Valuation.map_add_lt w hc (hs _ hci)

theorem dim_coe_to_lex (r : ℝ) (s : ℤ) :
    size2 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold size2
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem valuation_order_coe_to_lex (r : ℝ) (s : ℤ) :
    secondaryOrder (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold secondaryOrder
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem exists_lex_coords_of_ne_zero (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem one_eq_coe_lex_zero :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem value_group_coordinate_laws (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    size2 (γ * δ) = size2 γ + size2 δ ∧ secondaryOrder (γ * δ) = secondaryOrder γ + secondaryOrder δ ∧
        size2 γ⁻¹ = -size2 γ ∧ secondaryOrder γ⁻¹ = -secondaryOrder γ ∧
    (γ ≤ δ ↔ size2 γ < size2 δ ∨ (size2 γ = size2 δ ∧ secondaryOrder δ ≤ secondaryOrder γ)) ∧
    (size2 γ = size2 δ → secondaryOrder γ = secondaryOrder δ → γ = δ) ∧ size2 1 = 0 ∧ secondaryOrder 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := exists_lex_coords_of_ne_zero γ hγ
  obtain ⟨b, n, rfl⟩ := exists_lex_coords_of_ne_zero δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, dim_coe_to_lex, dim_coe_to_lex, dim_coe_to_lex]
  · rw [hmul, valuation_order_coe_to_lex, valuation_order_coe_to_lex, valuation_order_coe_to_lex]
    ring
  · rw [hinv, dim_coe_to_lex, dim_coe_to_lex]
  · rw [hinv, valuation_order_coe_to_lex, valuation_order_coe_to_lex]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, dim_coe_to_lex,
      dim_coe_to_lex, valuation_order_coe_to_lex, valuation_order_coe_to_lex]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [dim_coe_to_lex, dim_coe_to_lex, valuation_order_coe_to_lex, valuation_order_coe_to_lex]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [one_eq_coe_lex_zero, dim_coe_to_lex]
  · rw [one_eq_coe_lex_zero, valuation_order_coe_to_lex]
    simp

theorem direction_refines_base_and_p_lt_one {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.projectedUnitValuation x ≤ S.projectedUnitValuation y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.projectedUnitValuation x ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.2 hx
    have hy0 : S.projectedUnitValuation y ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have hyStep : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := value_group_coordinate_laws _ _ hxd hyStep
    obtain ⟨-, -, -, -, hRankBound, hEqAux4, -, -⟩ := value_group_coordinate_laws _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact hRankBound.2 (Or.inl h)
    · exact (hEqAux4 h ((S.real2 x).trans (S.real2 y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.projectedUnitValuation (p : F) ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, one_le_I_one⟩ := value_group_coordinate_laws 1 (S.projectedUnitValuation (p : F)) one_ne_zero h0
    have hlg : size2 (S.projectedUnitValuation (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, one_le_I_one, S.real2]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, hFirst, -⟩ := value_group_coordinate_laws 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', hFirst, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem base_eq_of_direction_eq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.projectedUnitValuation x = S.projectedUnitValuation y :=
  le_antisymm ((direction_refines_base_and_p_lt_one S d).1 x y h.le) ((direction_refines_base_and_p_lt_one S d).1 y x h.ge)

theorem approx_square_basis_of_odd_order {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : DirectionalValuationSystem 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : Hypotheses2 D z c) (A B C : F → F)
    (hBasicBound : ∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g)
    (hDistLe5 : ∀ ρ, AdmissibleRadius c a ρ → DiophantineExamples.SquareDecompositionBounds (z - algebraMap _ F a) A B C (H.v a ρ))
    (hodd : Odd (secondaryOrder (S.w d (z - algebraMap _ F a))))
    (hRay : ∀ g h, (∀ ρ, AdmissibleRadius c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    DiophantineExamples.IsApproximateSquareBasis S.projectedUnitValuation (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (direction_refines_base_and_p_lt_one S d).1
  have exists_period_representation2 : secondaryOrder (0 : Γ) = 0 := by simp [secondaryOrder]
  have hPos12 : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, exists_period_representation2] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 hPos12
  refine ⟨hPos12, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have hNonzero : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg secondaryOrder heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (value_group_coordinate_laws _ _ hwx hwx).2.1, (value_group_coordinate_laws _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (value_group_coordinate_laws _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) hNonzero
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact base_eq_of_direction_eq S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact base_eq_of_direction_eq S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := hBasicBound g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact hRay _ _ fun ρ hρ => ((hDistLe5 ρ hρ) g).2.2

theorem ray_derivative_cross_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : Hypotheses2 D z c)
    (w : Valuation F Γ) (hRay : ∀ g h, (∀ ρ, AdmissibleRadius c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply hRay
  intro ρ hρ
  have hRhoPos : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.coneMetricMatrix a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have hWitness : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have hNonzero : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact hRhoPos
    rw [div_eq_one_iff_eq hNonzero] at hg
    exact hg
  have hl := H.profile_le_add_abs a ρ hρ g
  rw [map_mul, map_mul, hWitness]
  rw [map_mul] at hl
  exact hl

theorem base_derivative_cross_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (t : F) (hB : DiophantineExamples.IsDerivativeControlParameter2 S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.projectedUnitValuation (D (τ d)) * S.projectedUnitValuation t = S.projectedUnitValuation (τ d) *
        S.projectedUnitValuation (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (direction_refines_base_and_p_lt_one S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.projectedUnitValuation (τ d)), mul_comm (S.projectedUnitValuation (D (τ d)))]
  exact h2

theorem deriv_ne_zero_and_order_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (t : F) (hB : DiophantineExamples.IsDerivativeControlParameter2 S t)
        (hDNe : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.projectedUnitValuation (D g * t) = S.projectedUnitValuation g *
        S.projectedUnitValuation (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      secondaryOrder (S.w d g) + secondaryOrder (S.w d (D (τ d))) ≤ secondaryOrder (S.w d (D g)) + secondaryOrder (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact hDNe (map_zero D)
  have hKey : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hDNe))
      heq.symm
  refine ⟨hKey, ?_⟩
  obtain ⟨hTauNonneg, hTauUpper4⟩ := hτ d
  have hrel := base_derivative_cross_eq S t hB τ hlip d
  have hw0 : S.projectedUnitValuation (D g * τ d) = S.projectedUnitValuation (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.projectedUnitValuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.projectedUnitValuation (D g) * S.projectedUnitValuation (τ d) * S.projectedUnitValuation t =
        (S.projectedUnitValuation (D g) * S.projectedUnitValuation t) * S.projectedUnitValuation (τ d) := by ac_rfl
      _ = S.projectedUnitValuation g * (S.projectedUnitValuation (τ d) * S.projectedUnitValuation (D t)) := by rw [heq]; ac_rfl
      _ = S.projectedUnitValuation g * S.projectedUnitValuation (D (τ d)) * S.projectedUnitValuation t := by rw [← hrel]; ac_rfl
  have hlg : size2 (S.w d (D g * τ d)) = size2 (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hKey hTauNonneg)
  have hFirstBound4 : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hTauUpper4)
  rcases ((value_group_coordinate_laws _ _ n1 hFirstBound4).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (value_group_coordinate_laws _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hTauUpper4)).2.1,
      (value_group_coordinate_laws _ _ ((Valuation.ne_zero_iff _).2 hKey) ((Valuation.ne_zero_iff _).2 hTauNonneg)).2.1]
      at h
    linarith

theorem deriv_order_nonneg_of_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (t : F) (hB : DiophantineExamples.IsDerivativeControlParameter2 S t)
        (hDNe : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, secondaryOrder (S.w d (τ d)) - secondaryOrder (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.projectedUnitValuation (D g * t) = S.projectedUnitValuation g *
        S.projectedUnitValuation (D t)) (d : S.Dir)
    (hz : secondaryOrder (S.w d g) = 0) : 0 ≤ secondaryOrder (S.w d (D g)) := by
  have hKey := (deriv_ne_zero_and_order_bound S t hB hDNe τ hτ hlip g hg heq d).1
  have hValGNeZero : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact hValGNeZero hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := value_group_coordinate_laws (1 : Γ) 1 one_ne_zero one_ne_zero
  have hDimZero : size2 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have hOrderOne2 : secondaryOrder (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have hDg : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hBaseOne : S.projectedUnitValuation (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have hValConst : secondaryOrder (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have hWConstNe : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have hOneLeWidth : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have hNonzero : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (value_group_coordinate_laws _ _ hNonzero one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, hBaseOne, hDimZero]
    · rw [map_mul, (value_group_coordinate_laws _ _ hWConstNe ((Valuation.ne_zero_iff _).2 hg)).2.1, hValConst, hz,
        hOrderOne2, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq hOneLeWidth)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have hDEstimate : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, hDg]
  have hhNonneg2 : h ≠ 0 := by
    intro h0
    have := hDEstimate
    rw [h0, map_zero] at this
    exact mul_ne_zero hci hKey this.symm
  have hWNe2 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hhNonneg2
  have hDimH : size2 (S.w d h) ≤ 0 := by
    rcases ((value_group_coordinate_laws _ _ hWNe2 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have hValH2 : S.projectedUnitValuation h ≤ 1 := by
    refine ((value_group_coordinate_laws _ _ ((Valuation.ne_zero_iff _).2 hhNonneg2) one_ne_zero).2.2.2.2.1).2 ?_
    rw [hDimZero, hOrderOne2, S.real2, ← S.size d]
    rcases lt_or_eq_of_le hDimH with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have hBaseDtNe : S.projectedUnitValuation (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 hDNe
  have hBaseMulEq : S.projectedUnitValuation (D h * t) = S.projectedUnitValuation (D t) := by
    rw [hDEstimate, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, hBaseOne, one_mul]
  have hBounded3 : S.projectedUnitValuation (D h * t) ≤ S.projectedUnitValuation h * S.projectedUnitValuation (D t) := hB.2 h
  have hMulLe40 : S.projectedUnitValuation h * S.projectedUnitValuation (D t) ≤ S.projectedUnitValuation (D t) :=
      mul_le_of_le_one_left' hValH2
  have hBaseMul : S.projectedUnitValuation (D h * t) = S.projectedUnitValuation h * S.projectedUnitValuation (D t) :=
    le_antisymm hBounded3 (by rw [hBaseMulEq]; exact hMulLe40)
  have hBaseHOne : S.projectedUnitValuation h = 1 := by
    apply mul_right_cancel₀ hBaseDtNe
    rw [one_mul, ← hBaseMul, hBaseMulEq]
  have hOneLeVal2 : 1 ≤ secondaryOrder (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((value_group_coordinate_laws _ _ one_ne_zero hWNe2).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [hDimZero, S.size, hBaseHOne, hDimZero]
    · rw [hOrderOne2]; omega
  obtain ⟨-, hk⟩ := deriv_ne_zero_and_order_bound S t hB hDNe τ hτ hlip h hhNonneg2 hBaseMul d
  have hValDEq : secondaryOrder (S.w d (D h)) = secondaryOrder (S.w d (D g)) := by
    rw [hDEstimate, map_mul, (value_group_coordinate_laws _ _ hWConstNe ((Valuation.ne_zero_iff _).2 hKey)).2.1, hValConst,
      zero_add]
  have := h1 d
  linarith

theorem deriv_bounds_of_direction_parameters {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (t : F) (hB : DiophantineExamples.IsDerivativeControlParameter2 S t)
        (hDNe : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, secondaryOrder (S.w d (τ d)) - secondaryOrder (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, secondaryOrder (S.w d (τ d)) - secondaryOrder (S.w d (D (τ d))) ≤ 0) :
        DiophantineExamples.HasAdaptedDerivativeParameter S X := by
  refine ⟨t, hB, hDNe, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := deriv_ne_zero_and_order_bound S t hB hDNe τ hτ hlip g hg heq d
  have ha : secondaryOrder (S.w d g) - 1 ≤ secondaryOrder (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun hgValAux => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le hgValAux with hpos | hZeroTerm
    · linarith
    · exact deriv_order_nonneg_of_order_zero S t hB hDNe τ hτ hlip h1 g hg heq d hZeroTerm.symm
  · have := h0 d hX
    linarith

theorem atlas_coordinate_deriv_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (hA : A.HasAdmissibleFactorizations) (hfl : RegularDerivationWithConstantKernel D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)


theorem vertex_deriv_bounds_empty (hS : DiophantineExamples.ExistsControlledSquareDecomposition) {F : Type}
    [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : SquareStepRayCover l D)
    (hA : A.HasAdmissibleFactorizations) (hF : RegularDerivationWithConstantKernel D) {base : Set F} {T : A.I × PadicAlgCl 2 → Set F}
    (N : RootedSquareComplex A base T) (x : N.V) : DiophantineExamples.HasAdaptedDerivativeParameter (N.S x) ∅ := by
  set d0 := N.up x with hdNonneg
  have hRay : ∀ d, A.IsOddRayValuation (N.src ⟨x, d⟩) ((N.S x).w d) := fun d => (N.upperRay ⟨x, d⟩).1
  have hDz : ∀ d : (N.S x).Dir,
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro d
    simp
  have hNonzero : ∀ d : (N.S x).Dir,
      A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro d h
    have := (hRay d).2.1
    rw [h, map_zero] at this
    simp [secondaryOrder] at this
  obtain ⟨η, Φ, he, hMemAll, hpr⟩ := hA (N.src ⟨x, d0⟩).1
  obtain ⟨A', B', C', h1, h2, -⟩ := hS 2 F D rfl (A.z (N.src ⟨x, d0⟩).1) (A.c (N.src ⟨x, d0⟩).1)
    η Φ (A.H (N.src ⟨x, d0⟩).1).toHypotheses2 he hMemAll hpr (N.src ⟨x, d0⟩).2 (hRay d0).1
  refine deriv_bounds_of_direction_parameters (N.S x)
    (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
    (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ ∅ ?_
    (fun d hd => absurd hd (Set.notMem_empty d))
  · exact approx_square_basis_of_odd_order (N.S x) d0 (A.H _).toHypotheses2 A' B' C' h1 h2 (hRay d0).2.1 (hRay d0).2.2
  · intro g
    rw [← map_mul]
    exact (direction_refines_base_and_p_lt_one (N.S x) d0).1 _ _
      (ray_derivative_cross_bound (A.H _).toHypotheses2 _ (hRay d0).2.2 g)
  · rw [hDz]
    exact atlas_coordinate_deriv_ne_zero A hA hF _
  · intro d
    refine ⟨hNonzero d, ?_⟩
    rw [hDz]
    exact atlas_coordinate_deriv_ne_zero A hA hF _
  · intro d g
    exact ray_derivative_cross_bound (A.H _).toHypotheses2 _ (hRay d).2.2 g
  · intro d
    rw [hDz]
    exact (N.upperRay ⟨x, d⟩).2.2

theorem aeval_mem_of_nat_degree_le {K F : Type} [NormedField K] [Field F] [Algebra K F] (t : F)
    (P : Polynomial K) {k : ℕ} (hk : P.natDegree ≤ k) : Polynomial.aeval t P ∈ degreeBounded K t k := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_induction _ (· ∈ degreeBounded K t k) (fun a b ha hb => by simpa using degreeBounded.add ha hb)
    (degreeBounded.mono (by simpa using degreeBounded.c (K := K) (t := t) (0 : K)) (Nat.zero_le k)) fun i hi => ?_
  rw [Algebra.smul_def]
  have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
  have h1 : algebraMap K F (P.coeff i) ∈ degreeBounded K t 0 := degreeBounded.c (P.coeff i)
  have h2 : t ^ i ∈ degreeBounded K t (1 * i) := degreeBounded.pow degreeBounded.encoding_of_combined_input i
  have h3 := degreeBounded.mul h1 h2
  rw [zero_add, one_mul] at h3
  exact degreeBounded.mono h3 hi'

theorem mem_of_monic_relation_degree_bound {K F : Type} [NormedField K] [Field F] [Algebra K F] {t g : F}
    (n : ℕ) (a : ℕ → Polynomial K) {k : ℕ} (hk : ∀ i < n, (a i).natDegree ≤ k)
    (hg : g ^ n + ∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i = 0) :
    g ∈ degreeBounded K t k := by
  intro u hu
  by_contra hlt
  rw [not_le] at hlt
  have hM : (1 : Γ) ≤ max 1 (u t) ^ k := one_le_pow₀ (le_max_left _ _)
  have hg1 : 1 < u g := lt_of_le_of_lt hM hlt
  have hsum : u (∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i) < u (g ^ n) := by
    refine Valuation.map_sum_lt u
      (by rw [map_pow]; exact pow_ne_zero _ (lt_trans zero_lt_one hg1).ne') fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow, map_pow]
    have h1 := aeval_mem_of_nat_degree_le (K := K) t (a i) (hk i hi') u hu
    calc u (Polynomial.aeval t (a i)) * u g ^ i < u g * u g ^ i :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 hlt)
            (pow_pos (lt_trans zero_lt_one hg1) i)
      _ = u g ^ (i + 1) := by rw [pow_succ, mul_comm]
      _ ≤ u g ^ n := pow_le_pow_right₀ hg1.le hi'
  have he : g ^ n = -∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i :=
    eq_neg_of_add_eq_zero_left hg
  rw [he, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem valuation_order_mul11 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : secondaryOrder (γ * δ) = secondaryOrder γ + secondaryOrder δ := by
  rw [eq_mk_dim_valuation_order γ hγ, eq_mk_dim_valuation_order δ hδ, mk_mul_mk2, valuation_order_mk,
      valuation_order_mk, valuation_order_mk]

theorem valuation_order_pow8 (γ : Γ) (n : ℕ) : secondaryOrder (γ ^ n) = n * secondaryOrder γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp [secondaryOrder]; rfl
    · simp [secondaryOrder]
  · induction n with
    | zero => simp [secondaryOrder]; rfl
    | succ n ih =>
      rw [pow_succ, valuation_order_mul11 (pow_ne_zero _ h) h, ih]
      push_cast; ring

theorem valuation_order_algebra_map_zero {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (c : K) : secondaryOrder (w (algebraMap K F c)) = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c
    (show 0 < (secondaryOrder (w (algebraMap K F c))).natAbs + 1 by omega)
  have e := valuation_order_pow8 (w (algebraMap K F d)) ((secondaryOrder (w (algebraMap K F c))).natAbs + 1)
  rw [← map_pow, ← map_pow, hd] at e
  set m := secondaryOrder (w (algebraMap K F c))
  set m' := secondaryOrder (w (algebraMap K F d))
  push_cast at e
  rcases eq_or_ne m' 0 with h0 | h0
  · simpa [h0] using e
  · exfalso
    have a := congrArg abs e
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < |m| + 1)] at a
    have : 1 ≤ |m'| := Int.one_le_abs h0
    nlinarith [abs_nonneg m]

namespace finite_gauss_separators

theorem algebraic_of_transcendental_exchange {K F : Type} [Field K] [Field F] [Algebra K F] {t t₀ : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K ({t₀} : Set F)) F)
    (ht : Transcendental K t) : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) t₀ := by
  classical
  by_contra h
  have h1 : Transcendental (Algebra.adjoin K ({t} : Set F)) t₀ := by
    open IntermediateField.algebraAdjoinAdjoin in
    exact IntermediateField.transcendental_adjoin_iff.mp h
  have hx : AlgebraicIndependent K (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have h2 : AlgebraicIndependent K (fun o : Option Unit => o.elim t₀ (fun _ => t)) := by
    refine AlgebraicIndependent.option_iff.mpr ⟨hx, ?_⟩
    have e : Set.range (fun _ : Unit => t) = {t} := Set.range_const
    rw [e]
    exact h1
  have h3 := h2.cardinalMk_le_trdeg
  have ha : Algebra.IsAlgebraic (IntermediateField.adjoin K ({t₀} : Set F)) F := inferInstance
  have hb : Algebra.IsAlgebraic (Algebra.adjoin K ({t₀} : Set F)) F := by
    open IntermediateField.algebraAdjoinAdjoin in
    exact IntermediateField.isAlgebraic_adjoin_iff_top.mp ha
  have h4 := Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({t₀} : Set F)
  have h5 := h3.trans h4
  simp at h5

theorem finite_dimensional_of_generator_swap {K F : Type} [Field K] [Field F] [Algebra K F] {t t₀ : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K ({t₀} : Set F)) F)
    (halg : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) t₀) :
    FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F := by
  set E := IntermediateField.adjoin K ({t} : Set F)
  set hCastNonneg2 := IntermediateField.adjoin K ({t₀} : Set F)
  set M : IntermediateField E F := IntermediateField.adjoin E ({t₀} : Set F)
  have hM : FiniteDimensional E M := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have hle : hCastNonneg2 ≤ M.restrictScalars K := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self E t₀
  let _ : SMul hCastNonneg2 M := ⟨fun r m => ⟨(r : F) * m, M.mul_mem (hle r.2) m.2⟩⟩
  have : IsScalarTower hCastNonneg2 M F := ⟨fun r m x => by
    show ((r : F) * m) * x = r * (m * x)
    exact mul_assoc _ _ _⟩
  have : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite hCastNonneg2 M F
  exact Module.Finite.trans M F

theorem exists_common_gauss_constant {K F : Type} [NormedField K] [Field F] [Algebra K F] (t : F)
    (P : Polynomial K) :
    ∃ c : K, ∀ w ∈ gaussValuations K t, w (Polynomial.aeval t P) = w (algebraMap K F c) := by
  rcases eq_or_ne P 0 with rfl | hP
  · exact ⟨0, fun w _ => by simp⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image P.support (fun m => ‖P.coeff m‖)
    (Polynomial.support_nonempty.2 hP)
  refine ⟨P.coeff n, fun w hw => ?_⟩
  rw [hw.2 P]
  exact le_antisymm (Finset.sup_le fun m hm => (hw.1 _ _).2 (hmax m hm))
    (Finset.le_sup (f := fun m => w (algebraMap K F (P.coeff m))) hn)

theorem gauss_aeval_le_iff {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {w w' : Valuation F Γ} (hw : w ∈ gaussValuations K t) (hw' : w' ∈ gaussValuations K t) (P R : Polynomial K) :
    w (Polynomial.aeval t P) ≤ w (Polynomial.aeval t R) ↔
      w' (Polynomial.aeval t P) ≤ w' (Polynomial.aeval t R) := by
  obtain ⟨c, hc⟩ := exists_common_gauss_constant t P
  obtain ⟨d, hd⟩ := exists_common_gauss_constant t R
  rw [hc w hw, hd w hw, hc w' hw', hd w' hw', hw.1, hw'.1]

theorem valuation_div_le_div_iff {F : Type} [Field F] (v : Valuation F Γ) {a b c d : F}
    (hb : b ≠ 0) (hd : d ≠ 0) : v (a / b) ≤ v (c / d) ↔ v (a * d) ≤ v (c * b) := by
  have hpos : 0 < v (b * d) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff v).2 (mul_ne_zero hb hd)
  rw [← mul_le_mul_iff_of_pos_right hpos, ← map_mul, ← map_mul]
  have e1 : a / b * (b * d) = a * d := by field_simp
  have e2 : c / d * (b * d) = c * b := by field_simp
  rw [e1, e2]

theorem gauss_le_iff_on_adjoin {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {w w' : Valuation F Γ} (hw : w ∈ gaussValuations K t) (hw' : w' ∈ gaussValuations K t) {x y : F}
    (hx : x ∈ IntermediateField.adjoin K ({t} : Set F))
    (hy : y ∈ IntermediateField.adjoin K ({t} : Set F)) :
    w x ≤ w y ↔ w' x ≤ w' y := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).1 hx
  obtain ⟨R, S, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K y).1 hy
  rcases eq_or_ne (Polynomial.aeval t Q) 0 with hQ | hQ
  · simp [hQ]
  rcases eq_or_ne (Polynomial.aeval t S) 0 with hS | hS
  · simp only [hS, div_zero, map_zero, le_zero_iff, Valuation.zero_iff]
  rw [valuation_div_le_div_iff w hQ hS, valuation_div_le_div_iff w' hQ hS, ← map_mul, ← map_mul]
  exact gauss_aeval_le_iff hw hw' _ _

theorem gauss_aeval_order_zero {K F : Type} [NormedField K] [IsAlgClosed K] [Field F]
    [Algebra K F] {t : F} {w : Valuation F Γ} (hw : w ∈ gaussValuations K t) (P : Polynomial K) :
    secondaryOrder (w (Polynomial.aeval t P)) = 0 := by
  rw [hw.2 P]
  refine Finset.sup_induction (p := fun γ : Γ => secondaryOrder γ = 0) ?_ ?_ ?_
  · show secondaryOrder (⊥ : Γ) = 0
    have h : (⊥ : Γ) = 0 := rfl
    rw [h]; simp [secondaryOrder]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_of_le_right h]; exact hb
    · rw [sup_of_le_left h]; exact ha
  · intro n _
    exact valuation_order_algebra_map_zero w (P.coeff n)

theorem valuation_order_div10 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    secondaryOrder (γ / δ) = secondaryOrder γ - secondaryOrder δ := by
  have h1 : secondaryOrder (δ * δ⁻¹) = 0 := by rw [mul_inv_cancel₀ hδ, one_eq_mk_zero_zero, valuation_order_mk]
  rw [valuation_order_mul11 hδ (inv_ne_zero hδ)] at h1
  rw [div_eq_mul_inv, valuation_order_mul11 hγ (inv_ne_zero hδ)]
  omega

theorem gauss_order_zero_on_adjoin {K F : Type} [NormedField K] [IsAlgClosed K] [Field F]
    [Algebra K F] {t : F} {w : Valuation F Γ} (hw : w ∈ gaussValuations K t) {x : F}
    (hx : x ∈ IntermediateField.adjoin K ({t} : Set F)) : secondaryOrder (w x) = 0 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).1 hx
  rcases eq_or_ne (Polynomial.aeval t r) 0 with hr | hr
  · rw [hr, zero_div, map_zero]; simp [secondaryOrder]
  rcases eq_or_ne (Polynomial.aeval t s) 0 with hs | hs
  · rw [hs, div_zero, map_zero]; simp [secondaryOrder]
  rw [map_div₀, valuation_order_div10 ((w.ne_zero_iff).2 hr) ((w.ne_zero_iff).2 hs),
    gauss_aeval_order_zero hw, gauss_aeval_order_zero hw, sub_zero]

theorem gauss_order_zero_of_finite_extension {K F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F]
    {t : F} (hfin : FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F)
    {w : Valuation F Γ} (hw : w ∈ gaussValuations K t) (g : F) : secondaryOrder (w g) = 0 := by
  classical
  set E := IntermediateField.adjoin K ({t} : Set F)
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; simp [secondaryOrder]
  by_contra hm
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set p := minpoly E g
  have hMon : p.Monic := minpoly.monic hint
  have hp : Polynomial.aeval g p = 0 := minpoly.aeval E g
  set n := p.natDegree
  set T : ℕ → F := fun i => ((p.coeff i : E) : F) * g ^ i
  have hsum : ∑ i ∈ Finset.range (n + 1), T i = 0 := by
    rw [← hp, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have hGauge : w g ≠ 0 := (w.ne_zero_iff).2 hg
  have reduction_main2 : ∀ i, T i ≠ 0 → secondaryOrder (w (T i)) = i * secondaryOrder (w g) := by
    intro i hi
    have hc : ((p.coeff i : E) : F) ≠ 0 := fun h => hi (by simp only [T, h, zero_mul])
    simp only [T]
    rw [map_mul, map_pow, valuation_order_mul11 ((w.ne_zero_iff).2 hc) (pow_ne_zero _ hGauge),
      valuation_order_pow8, gauss_order_zero_on_adjoin hw (p.coeff i).2, zero_add]
  have hTPow2 : T n ≠ 0 := by
    simp only [T]
    rw [show ((p.coeff n : E) : F) = 1 by
      rw [show p.coeff n = 1 from hMon.coeff_natDegree]; rfl, one_mul]
    exact pow_ne_zero _ hg
  obtain ⟨i0, hiBound3, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun i => w (T i))
    ⟨n, Finset.self_mem_range_succ n⟩
  have hpos : w (T i0) ≠ 0 := by
    intro h0
    have := hmax n (Finset.self_mem_range_succ n)
    rw [h0] at this
    exact (w.ne_zero_iff).2 hTPow2 (le_antisymm this zero_le')
  have hT0 : T i0 ≠ 0 := (w.ne_zero_iff).1 hpos
  have hlt : ∀ i ∈ (Finset.range (n + 1)).erase i0, w (T i) < w (T i0) := by
    intro i hi
    obtain ⟨hNonzero, hi'⟩ := Finset.mem_erase.1 hi
    refine lt_of_le_of_ne (hmax i hi') fun heq => ?_
    by_cases hTi : T i = 0
    · exact hpos (by rw [← heq, hTi, map_zero])
    · have h1 := reduction_main2 i hTi
      rw [heq, reduction_main2 i0 hT0] at h1
      have h2 : ((i0 : ℤ) - i) * secondaryOrder (w g) = 0 := by rw [sub_mul]; omega
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hNonzero (by omega)
      · exact hm h3
  have hRest := Valuation.map_sum_lt w hpos hlt
  have hw0 := congrArg w hsum
  rw [← Finset.add_sum_erase _ _ hiBound3, Valuation.map_add_eq_of_lt_left w hRest, map_zero] at hw0
  exact hpos hw0

theorem value_eq_mk_of_order_zero {F : Type} [Field F] {w : Valuation F Γ} (h : ∀ g, secondaryOrder (w g) = 0)
    {g : F} (hg : g ≠ 0) : w g = mk (size2 (w g)) 0 := by
  conv_lhs => rw [eq_mk_dim_valuation_order (w g) ((Valuation.ne_zero_iff w).mpr hg), h g]

theorem lt_one_iff_dim_neg_of_order_zero {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, secondaryOrder (w g) = 0) {g : F} (hg : g ≠ 0) : w g < 1 ↔ size2 (w g) < 0 := by
  have e := value_eq_mk_of_order_zero h hg
  generalize size2 (w g) = a at e ⊢
  rw [e, one_eq_mk_zero_zero, ← not_le, mk_le_mk_iff2]
  constructor
  · intro hh
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · exact h1
    · exact absurd (Or.inr ⟨h1.symm, le_rfl⟩) hh
    · exact absurd (Or.inl h1) hh
  · rintro hh (h1 | ⟨h1, -⟩) <;> linarith

theorem one_lt_iff_dim_pos_of_order_zero {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, secondaryOrder (w g) = 0) {g : F} (hg : g ≠ 0) : 1 < w g ↔ 0 < size2 (w g) := by
  have e := value_eq_mk_of_order_zero h hg
  generalize size2 (w g) = a at e ⊢
  rw [e, one_eq_mk_zero_zero, ← not_le, mk_le_mk_iff2]
  constructor
  · intro hh
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · exact absurd (Or.inl h1) hh
    · exact absurd (Or.inr ⟨h1, le_rfl⟩) hh
    · exact h1
  · rintro hh (h1 | ⟨h1, -⟩) <;> linarith

theorem dim_map_mul_of_order_zero {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, secondaryOrder (w g) = 0) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    size2 (w (g * k)) = size2 (w g) + size2 (w k) := by
  have eg := value_eq_mk_of_order_zero h hg
  have hRewrite7 := value_eq_mk_of_order_zero h hk
  generalize size2 (w g) = a at eg ⊢
  generalize size2 (w k) = b at hRewrite7 ⊢
  rw [map_mul, eg, hRewrite7, mk_mul_mk2, dim_mk]

theorem dim_map_inv_of_order_zero {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, secondaryOrder (w g) = 0) {g : F} (hg : g ≠ 0) : size2 (w g⁻¹) = -size2 (w g) := by
  have e := dim_map_mul_of_order_zero h hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one, one_eq_mk_zero_zero, dim_mk] at e
  linarith

theorem dim_map_mul_pow_of_order_zero {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, secondaryOrder (w g) = 0) {b x : F} (hb : b ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    size2 (w (b * x ^ n)) = size2 (w b) + n * size2 (w x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, dim_map_mul_of_order_zero h (mul_ne_zero hb (pow_ne_zero _ hx)) hx,
      ih]
    push_cast; ring

theorem exists_separator_of_not_equiv {F : Type} [Field F] {w₁ w₂ : Valuation F Γ}
    (h₁ : ∀ g, secondaryOrder (w₁ g) = 0) (h₂ : ∀ g, secondaryOrder (w₂ g) = 0)
    (n₁ : ∃ g, g ≠ 0 ∧ w₁ g < 1) (n₂ : ∃ g, g ≠ 0 ∧ w₂ g < 1)
    (hNonzero : ¬ w₁.IsEquiv w₂) : ∃ c, w₁ c < 1 ∧ 1 < w₂ c := by
  have key : ∃ x, (w₁ x ≤ 1 ∧ 1 < w₂ x) ∨ (1 < w₁ x ∧ w₂ x ≤ 1) := by
    by_contra hc
    push_neg at hc
    apply hNonzero
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rcases hc x with ⟨h1, h2⟩
    constructor
    · intro hx
      by_contra hx'
      exact (not_le.mp hx') |> fun hx'' => absurd (h1 hx) (not_le.mpr hx'')
    · intro hx
      by_contra hx'
      exact absurd hx (not_le.mpr (h2 (not_le.mp hx')))
  obtain ⟨x, hx⟩ := key
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have x0 : x ≠ 0 := by
      rintro rfl
      simp at hx2
    obtain ⟨b, prodB, hb⟩ := n₁
    have s2 := (one_lt_iff_dim_pos_of_order_zero h₂ x0).mp hx2
    have s1 := dim_nonpos_of_le_one2 hx1
    have t1 := (lt_one_iff_dim_neg_of_order_zero h₁ prodB).mp hb
    obtain ⟨n, hn⟩ := exists_nat_gt (-size2 (w₂ b) / size2 (w₂ x))
    have c0 : b * x ^ n ≠ 0 := mul_ne_zero prodB (pow_ne_zero _ x0)
    refine ⟨b * x ^ n, ?_, ?_⟩
    · rw [lt_one_iff_dim_neg_of_order_zero h₁ c0, dim_map_mul_pow_of_order_zero h₁ prodB x0]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith
    · rw [one_lt_iff_dim_pos_of_order_zero h₂ c0, dim_map_mul_pow_of_order_zero h₂ prodB x0]
      rw [div_lt_iff₀ s2] at hn
      linarith
  · have x0 : x ≠ 0 := by
      rintro rfl
      simp at hx1
    obtain ⟨b, prodB, hb⟩ := n₂
    have s1 := (one_lt_iff_dim_pos_of_order_zero h₁ x0).mp hx1
    have s2 := dim_nonpos_of_le_one2 hx2
    have t2 := (lt_one_iff_dim_neg_of_order_zero h₂ prodB).mp hb
    obtain ⟨n, hn⟩ := exists_nat_gt (-size2 (w₁ b) / size2 (w₁ x))
    have bi : b⁻¹ ≠ 0 := inv_ne_zero prodB
    have residue_partition_sum_mem : x⁻¹ ≠ 0 := inv_ne_zero x0
    have c0 : b⁻¹ * x⁻¹ ^ n ≠ 0 := mul_ne_zero bi (pow_ne_zero _ residue_partition_sum_mem)
    refine ⟨b⁻¹ * x⁻¹ ^ n, ?_, ?_⟩
    · rw [lt_one_iff_dim_neg_of_order_zero h₁ c0, dim_map_mul_pow_of_order_zero h₁ bi residue_partition_sum_mem,
        dim_map_inv_of_order_zero h₁ prodB, dim_map_inv_of_order_zero h₁ x0]
      rw [div_lt_iff₀ s1] at hn
      rw [mul_neg]
      linarith
    · rw [one_lt_iff_dim_pos_of_order_zero h₂ c0, dim_map_mul_pow_of_order_zero h₂ bi residue_partition_sum_mem,
        dim_map_inv_of_order_zero h₂ prodB, dim_map_inv_of_order_zero h₂ x0]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith

theorem eventually_pow_mul_lt_one {a b : Γ} (ha : a < 1) (hOrderEq8 : secondaryOrder a = 0) (hLogDeriv : secondaryOrder b = 0) :
    ∀ᶠ n : ℕ in Filter.atTop, a ^ n * b < 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact Filter.Eventually.of_forall fun n => by simp
  rcases eq_or_ne a 0 with rfl | ha0
  · exact Filter.eventually_atTop.2 ⟨1, fun n hn => by simp [zero_pow (by omega : n ≠ 0)]⟩
  obtain ⟨α, rfl⟩ : ∃ α, a = mk α 0 := ⟨size2 a, hOrderEq8 ▸ eq_mk_dim_valuation_order a ha0⟩
  obtain ⟨β, rfl⟩ : ∃ β, b = mk β 0 := ⟨size2 b, hLogDeriv ▸ eq_mk_dim_valuation_order b hb⟩
  have hα : α < 0 := by
    by_contra h
    replace h := not_lt.1 h
    refine ha.not_ge ?_
    rw [one_eq_mk_zero_zero, mk_le_mk_iff2]
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (β / -α)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hPowBound8 : mk α 0 ^ n = mk (n * α) 0 := by
    rw [← zpow_natCast, mk_zpow]
    simp
  have hβ : β < n * -α := by
    have h1 := (div_lt_iff₀ (neg_pos.2 hα)).1 hN
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [hPowBound8, mk_mul_mk2, add_zero]
  refine lt_of_not_ge fun h => ?_
  rw [one_eq_mk_zero_zero, mk_le_mk_iff2] at h
  rcases h with h | ⟨h, -⟩ <;> linarith

theorem exists_separator_from_finset {F : Type} [Field F] {m : ℕ} (ws : Fin m → Valuation F Γ)
    (hr : ∀ i g, secondaryOrder (ws i g) = 0) (hn : ∀ i, ∃ g, g ≠ 0 ∧ ws i g < 1)
    (hNonzero : ∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) (i : Fin m) (S : Finset (Fin m))
    (hS : i ∉ S) : ∃ z, 1 < ws i z ∧ ∀ j ∈ S, ws j z < 1 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg0, hg⟩ := hn i
    refine ⟨g⁻¹, ?_, by simp⟩
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((ws i).ne_zero_iff.2 hg0))).2 hg
  | insert k S hk ih =>
    obtain ⟨z, hzi, hzLeS⟩ := ih (fun h => hS (Finset.mem_insert_of_mem h))
    have hki : k ≠ i := fun h => hS (h ▸ Finset.mem_insert_self k S)
    obtain ⟨y, hyk, hyi⟩ := exists_separator_of_not_equiv (hr k) (hr i) (hn k) (hn i) (hNonzero k i hki)
    have hRealization : ∀ᶠ n : ℕ in Filter.atTop, ∀ j ∈ S, ws j z ^ n * ws j y < 1 :=
      (Filter.eventually_all_finset S).2 fun j hj =>
        eventually_pow_mul_lt_one (hzLeS j hj) (hr j z) (hr j y)
    obtain ⟨n, hnS, hn1⟩ := (hRealization.and (Filter.eventually_ge_atTop 1)).exists
    have hNeZero28 : ws i z ≠ 0 := (zero_lt_one.trans hzi).ne'
    rcases lt_trichotomy (ws k z) 1 with h | h | h
    · refine ⟨z, hzi, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [h, hzLeS j hj]
    · refine ⟨z ^ n * y, ?_, fun j hj => ?_⟩
      · rw [map_mul, map_pow]
        exact lt_of_lt_of_le hyi (le_mul_of_one_le_left' (one_le_pow₀ hzi.le))
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [map_mul, map_pow, h, one_pow, one_mul]
          exact hyk
        · rw [map_mul, map_pow]
          exact hnS j hj
    · have hPowLe : ∀ l, 1 < ws l z → ws l (z ^ n * y / (1 + z ^ n)) = ws l y := by
        intro l hl
        have hLowerBound : ws l z ^ n ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hl).ne'
        have hLamBound2 : ws l 1 < ws l (z ^ n) := by
          rw [map_one, map_pow]
          exact one_lt_pow₀ hl (by omega)
        have e : ws l (1 + z ^ n) = ws l z ^ n := by
          rw [(ws l).map_add_eq_of_lt_right hLamBound2, map_pow]
        rw [map_div₀, map_mul, map_pow, e, mul_comm, mul_div_assoc, div_self hLowerBound, mul_one]
      refine ⟨z ^ n * y / (1 + z ^ n), by rw [hPowLe i hzi]; exact hyi, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [hPowLe j h]
        exact hyk
      · have hj1 : ws j (z ^ n) < ws j 1 := by
          rw [map_one, map_pow]
          exact pow_lt_one₀ zero_le (hzLeS j hj) (by omega)
        have e : ws j (1 + z ^ n) = 1 := by
          rw [(ws j).map_add_eq_of_lt_left hj1, map_one]
        rw [map_div₀, e, div_one, map_mul, map_pow]
        exact hnS j hj

theorem exists_valuation_indicator {F : Type} [Field F] {m : ℕ} (ws : Fin m → Valuation F Γ)
    (hr : ∀ i g, secondaryOrder (ws i g) = 0) (hn : ∀ i, ∃ g, g ≠ 0 ∧ ws i g < 1)
    (hNonzero : ∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) (i : Fin m) :
    ∃ f, ws i (f - 1) < 1 ∧ ∀ j, j ≠ i → ws j f < 1 := by
  obtain ⟨z, hzi, hzLeS⟩ := exists_separator_from_finset ws hr hn hNonzero i (Finset.univ.erase i) (by simp)
  have hZero : ws i z ≠ 0 := (zero_lt_one.trans hzi).ne'
  have hi1 : ws i 1 < ws i z := by rw [map_one]; exact hzi
  have h1 : ws i (1 + z) = ws i z := (ws i).map_add_eq_of_lt_right hi1
  have hAux2 : (1 + z) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact hZero h1.symm
  refine ⟨z / (1 + z), ?_, fun j hj => ?_⟩
  · have e : z / (1 + z) - 1 = -(1 + z)⁻¹ := by
      field_simp
      ring
    rw [e, Valuation.map_neg, map_inv₀, h1]
    exact (inv_lt_one₀ (zero_lt_iff.2 hZero)).2 hzi
  · have hj' := hzLeS j (by simp [hj])
    have hj1 : ws j z < ws j 1 := by rw [map_one]; exact hj'
    have e : ws j (1 + z) = 1 := by rw [(ws j).map_add_eq_of_lt_left hj1, map_one]
    rw [map_div₀, e, div_one]
    exact hj'

theorem linear_independent_of_gauss_indicators {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} {m : ℕ}
    (ws : Fin m → Valuation F Γ) (hw : ∀ i, ws i ∈ gaussValuations K t) (f : Fin m → F)
    (h1 : ∀ i, ws i (f i - 1) < 1) (h2 : ∀ i j, j ≠ i → ws j (f i) < 1) :
    LinearIndependent (IntermediateField.adjoin K ({t} : Set F)) f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a hsum
  by_contra hNonzero
  push Not at hNonzero
  obtain ⟨k, hk⟩ := hNonzero
  have hVal2 : ∀ i j, ws j (a i • f i) = ws j (a i : F) * ws j (f i) := fun i j => by
    rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply]
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ws k (a i : F))
    ⟨k, Finset.mem_univ _⟩
  have hle : ∀ i, ws i0 (a i : F) ≤ ws i0 (a i0 : F) := fun i =>
    (gauss_le_iff_on_adjoin (hw k) (hw i0) (a i).2 (a i0).2).1 (hmax i (Finset.mem_univ _))
  have hkReal : (a k : F) ≠ 0 := fun h => hk (Subtype.ext h)
  have hpos : ws i0 (a i0 : F) ≠ 0 := by
    intro h0
    have h' : ws i0 (a k : F) = 0 := le_antisymm (h0 ▸ hle k) zero_le
    exact hkReal ((Valuation.zero_iff _).1 h')
  have hf1 : ws i0 (f i0) = 1 := by
    have := Valuation.map_eq_of_sub_lt (ws i0) (x := 1) (y := f i0) (by rw [map_one]; exact h1 i0)
    simpa using this
  have hT : ws i0 (a i0 • f i0) = ws i0 (a i0 : F) := by rw [hVal2, hf1, mul_one]
  have hRest : ws i0 (∑ i ∈ Finset.univ.erase i0, a i • f i) < ws i0 (a i0 : F) := by
    refine Valuation.map_sum_lt _ hpos fun i hi => ?_
    have hiBound3 : i ≠ i0 := Finset.ne_of_mem_erase hi
    rw [hVal2]
    rcases eq_or_ne (ws i0 (a i : F)) 0 with h0 | h0
    · rw [h0, zero_mul]; exact lt_of_le_of_ne zero_le (Ne.symm hpos)
    · calc ws i0 (a i : F) * ws i0 (f i) < ws i0 (a i : F) * 1 :=
            mul_lt_mul_of_pos_left (h2 i i0 (Ne.symm hiBound3)) (lt_of_le_of_ne zero_le (Ne.symm h0))
        _ ≤ ws i0 (a i0 : F) := by rw [mul_one]; exact hle i
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => a i • f i) (Finset.mem_univ i0)
  rw [hsum] at hsplit
  have he : a i0 • f i0 = -∑ i ∈ Finset.univ.erase i0, a i • f i :=
    eq_neg_of_add_eq_zero_left hsplit
  rw [← hT, he, Valuation.map_neg] at hRest
  exact lt_irrefl _ hRest

theorem exists_finite_valuation_reps_of_bound {F : Type} [Field F] (S : Set (Valuation F Γ)) (N : ℕ)
    (hN : ∀ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ S) →
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) → m ≤ N) :
    ∃ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ S) ∧
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) ∧ ∀ w ∈ S, ∃ i, (ws i).IsEquiv w := by
  classical
  let P : ℕ → Prop := fun m => ∃ ws : Fin m → Valuation F Γ, (∀ i, ws i ∈ S) ∧
    (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j))
  have h0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨ws, hS, hNonzero⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨_, ws, hS, hNonzero, ?_⟩
  intro w hw
  by_contra hc
  push Not at hc
  have hP1 : P (Nat.findGreatest P N + 1) := by
    refine ⟨Fin.snoc (α := fun _ => Valuation F Γ) ws w, ?_, ?_⟩
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · simpa only [Fin.snoc_castSucc] using hS i
      · simpa only [Fin.snoc_last] using hw
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        exact hNonzero i j (fun h => hij (by rw [h]))
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact hc i
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact fun h => hc j h.symm
      · exact absurd rfl hij
  obtain ⟨ws', hS', hne'⟩ := hP1
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hN _ ws' hS' hne') ⟨ws', hS', hne'⟩

theorem exists_denominator_of_mem_adjoin {K F : Type} [Field K] [Field F] [Algebra K F] {t x : F}
    (ht : Transcendental K t) (hx : x ∈ IntermediateField.adjoin K ({t} : Set F)) :
    ∃ Q P : Polynomial K, Q ≠ 0 ∧ x * Polynomial.aeval t Q = Polynomial.aeval t P := by
  rw [IntermediateField.mem_adjoin_simple_iff] at hx
  obtain ⟨r, s, rfl⟩ := hx
  by_cases hs : s = 0
  · exact ⟨1, 0, one_ne_zero, by simp [hs]⟩
  · have h0 : Polynomial.aeval t s ≠ 0 := fun h => ht ⟨s, hs, h⟩
    exact ⟨s, r, hs, div_mul_cancel₀ _ h0⟩

theorem exists_common_polynomial_denominator4 {K F : Type} [Field K] [Field F] [Algebra K F] {t : F}
    (ht : Transcendental K t) (n : ℕ) (c : ℕ → F)
    (hc : ∀ i, c i ∈ IntermediateField.adjoin K ({t} : Set F)) :
    ∃ Δ : Polynomial K, Δ ≠ 0 ∧ ∀ i ∈ Finset.range n, ∃ b : Polynomial K,
      c i * Polynomial.aeval t Δ = Polynomial.aeval t b := by
  choose Q P hQ hP using fun i => exists_denominator_of_mem_adjoin ht (hc i)
  refine ⟨∏ i ∈ Finset.range n, Q i, Finset.prod_ne_zero_iff.mpr fun i _ => hQ i,
    fun i hi => ⟨P i * ∏ j ∈ (Finset.range n).erase i, Q j, ?_⟩⟩
  rw [← Finset.mul_prod_erase _ _ hi, map_mul, map_mul, ← mul_assoc, hP]

theorem exists_scaled_monic_relation {K F : Type} [Field K] [Field F] [Algebra K F] {t f : F}
    (ht : Transcendental K t) (hf : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) f) :
    ∃ (Δ : Polynomial K) (n : ℕ) (a : ℕ → Polynomial K), Δ ≠ 0 ∧
      (Polynomial.aeval t Δ * f) ^ n + ∑ i ∈ Finset.range n,
        Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i = 0 := by
  classical
  have hi : IsIntegral (IntermediateField.adjoin K ({t} : Set F)) f := hf.isIntegral
  obtain ⟨q, hqBound⟩ : ∃ q, q = minpoly (IntermediateField.adjoin K ({t} : Set F)) f := ⟨_, rfl⟩
  have hm : q.Monic := hqBound ▸ minpoly.monic hi
  have hq : f ^ q.natDegree + ∑ i ∈ Finset.range q.natDegree,
      algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i) * f ^ i = 0 := by
    have h : Polynomial.aeval f q = 0 := hqBound ▸ minpoly.aeval _ f
    rw [hm.as_sum] at h
    simpa only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul,
      Polynomial.aeval_C] using h
  obtain ⟨Δ, hΔ, hb⟩ := exists_common_polynomial_denominator4 ht q.natDegree
    (fun i => algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i))
    (fun i => (q.coeff i).2)
  choose! b hb using hb
  refine ⟨Δ, q.natDegree, fun i => b i * Δ ^ (q.natDegree - 1 - i), hΔ, ?_⟩
  have key : ∀ i ∈ Finset.range q.natDegree,
      Polynomial.aeval t (b i * Δ ^ (q.natDegree - 1 - i)) * (Polynomial.aeval t Δ * f) ^ i =
      Polynomial.aeval t Δ ^ q.natDegree *
        (algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i) * f ^ i) := by
    intro i hi
    have hBounds2 := Finset.mem_range.mp hi
    have e : Polynomial.aeval t Δ ^ q.natDegree = Polynomial.aeval t Δ ^ (q.natDegree - 1 - i) *
        Polynomial.aeval t Δ ^ i * Polynomial.aeval t Δ := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [map_mul, map_pow, ← hb i hi, mul_pow, e]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add, hq, mul_zero]

theorem exists_gauss_unit_scaled_bound {K F : Type} [NormedField K] [Field F] [Algebra K F] {t f : F}
    (Δ : Polynomial K) (n : ℕ) (a : ℕ → Polynomial K) (hΔ : Δ ≠ 0)
    (he : (Polynomial.aeval t Δ * f) ^ n + ∑ i ∈ Finset.range n,
        Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i = 0) :
    ∃ (D : F) (k : ℕ), (∀ w ∈ gaussValuations K t, w D = 1) ∧ D * f ∈ degreeBounded K t k := by
  classical
  obtain ⟨i0, hiBound3, hmax⟩ := Finset.exists_max_image Δ.support (fun i => ‖Δ.coeff i‖)
    (Polynomial.support_nonempty.2 hΔ)
  have hc0 : Δ.coeff i0 ≠ 0 := Polynomial.mem_support_iff.1 hiBound3
  refine ⟨algebraMap K F (Δ.coeff i0)⁻¹ * Polynomial.aeval t Δ,
    (Finset.range n).sup fun i => (a i).natDegree, ?_, ?_⟩
  · intro w hw
    have hs : w (Polynomial.aeval t Δ) = w (algebraMap K F (Δ.coeff i0)) := by
      rw [hw.2 Δ]
      apply le_antisymm
      · exact Finset.sup_le fun i hi => (hw.1 _ _).2 (hmax i hi)
      · exact Finset.le_sup (f := fun m => w (algebraMap K F (Δ.coeff m))) hiBound3
    have hNonzero : w (algebraMap K F (Δ.coeff i0)) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc0
    rw [map_mul, hs, map_inv₀, map_inv₀, inv_mul_cancel₀ hNonzero]
  · apply mem_of_monic_relation_degree_bound n (fun i => a i * Polynomial.C ((Δ.coeff i0)⁻¹ ^ (n - i)))
    · intro i hi
      exact (Polynomial.natDegree_mul_C_le _ _).trans
        (Finset.le_sup (f := fun m => (a m).natDegree) (Finset.mem_range.2 hi))
    · have key : ∀ i ∈ Finset.range n,
          Polynomial.aeval t (a i * Polynomial.C ((Δ.coeff i0)⁻¹ ^ (n - i))) *
            (algebraMap K F (Δ.coeff i0)⁻¹ * Polynomial.aeval t Δ * f) ^ i =
          algebraMap K F (Δ.coeff i0)⁻¹ ^ n *
            (Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i) := by
        intro i hi
        rw [map_mul, Polynomial.aeval_C, map_pow]
        conv_rhs => rw [← Nat.sub_add_cancel (Finset.mem_range.1 hi).le]
        ring
      rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_assoc, mul_pow, ← mul_add, he,
        mul_zero]

theorem gauss_two_lt_one {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {t : F}
    {w : Valuation F Γ} (hw : w ∈ gaussValuations (PadicAlgCl 2) t) :
    w (algebraMap (PadicAlgCl 2) F 2) < 1 := by
  obtain ⟨hN, -⟩ := hw
  have h2 : ‖(2 : PadicAlgCl 2)‖ < 1 := by
    have e : (2 : PadicAlgCl 2) = algebraMap ℚ_[2] (PadicAlgCl 2) ((2 : ℕ) : ℚ_[2]) := by
      rw [map_natCast]; norm_num
    rw [e, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have h := (hN 1 2).not.2 (by rw [norm_one]; exact not_le.2 h2)
  rw [map_one, map_one] at h
  exact not_le.1 h

end finite_gauss_separators

theorem finite_gauss_separators {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    (hC : IsCurveFunctionField (PadicAlgCl 2) F) (t : F) (ht : Transcendental (PadicAlgCl 2) t) :
    ∃ E : Finset (ℕ × F), ∀ w ∈ gaussValuations (PadicAlgCl 2) t, ∃ q ∈ E,
      q.2 ∈ degreeBounded (PadicAlgCl 2) t q.1 ∧ Le (PadicAlgCl 2) t q.2 1 ∧ w q.2 = 1 ∧
      ∀ w' ∈ gaussValuations (PadicAlgCl 2) t, w' q.2 = 1 → w'.IsEquiv w := by
  classical
  obtain ⟨⟨t₀, -, hBaseSpec⟩, -⟩ := hC
  have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) F :=
    finite_gauss_separators.finite_dimensional_of_generator_swap hBaseSpec
        (finite_gauss_separators.algebraic_of_transcendental_exchange hBaseSpec ht)
  have hr : ∀ w ∈ gaussValuations (PadicAlgCl 2) t, ∀ g, secondaryOrder (w g) = 0 :=
    fun w hw g => finite_gauss_separators.gauss_order_zero_of_finite_extension hfin hw g
  have hn : ∀ w ∈ gaussValuations (PadicAlgCl 2) t, ∃ g : F, g ≠ 0 ∧ w g < 1 := fun w hw =>
    ⟨algebraMap (PadicAlgCl 2) F 2, (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 two_ne_zero,
      finite_gauss_separators.gauss_two_lt_one hw⟩
  have hbound : ∀ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ gaussValuations (PadicAlgCl 2) t) →
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) →
      m ≤ Module.finrank (IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) F := by
    intro m ws hws hNonzero
    choose f hf1 hf2 using fun i =>
      finite_gauss_separators.exists_valuation_indicator ws (fun i => hr _ (hws i)) (fun i => hn _ (hws i)) hNonzero i
    have hli := finite_gauss_separators.linear_independent_of_gauss_indicators ws hws f hf1 hf2
    simpa using hli.fintype_card_le_finrank
  obtain ⟨m, ws, hws, hNonzero, imported_bound_spec⟩ := finite_gauss_separators.exists_finite_valuation_reps_of_bound _ _ hbound
  choose f hf1 hf2 using fun i =>
    finite_gauss_separators.exists_valuation_indicator ws (fun i => hr _ (hws i)) (fun i => hn _ (hws i)) hNonzero i
  choose Δ n a hΔ he using fun i =>
    finite_gauss_separators.exists_scaled_monic_relation ht (Algebra.IsAlgebraic.isAlgebraic (R :=
      IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) (f i))
  choose D k hD hk using fun i => finite_gauss_separators.exists_gauss_unit_scaled_bound (Δ i) (n i) (a i) (hΔ i) (he i)
  have hfi : ∀ i, ws i (f i) = 1 := fun i => by
    have h := (ws i).map_eq_of_sub_lt (x := 1) (y := f i) (by rw [map_one]; exact hf1 i)
    rwa [map_one] at h
  have hVal2 : ∀ i, ∀ w' ∈ gaussValuations (PadicAlgCl 2) t, w' (D i * f i) = w' (f i) := fun i w' hw' => by
    rw [map_mul, hD i w' hw', one_mul]
  have hle : ∀ i, ∀ w' ∈ gaussValuations (PadicAlgCl 2) t, w' (f i) ≤ 1 := by
    intro i w' hw'
    obtain ⟨j, hj⟩ := imported_bound_spec w' hw'
    have h1 : ws j (f i) ≤ ws j 1 := by
      rw [map_one]
      by_cases hji : j = i
      · subst hji; exact (hfi j).le
      · exact (hf2 i j hji).le
    simpa using (hj (f i) 1).1 h1
  refine ⟨Finset.univ.image (fun i => (k i, D i * f i)), ?_⟩
  intro w hw
  obtain ⟨i, hi⟩ := imported_bound_spec w hw
  refine ⟨(k i, D i * f i), Finset.mem_image_of_mem _ (Finset.mem_univ i), hk i, ?_, ?_, ?_⟩
  · intro w' hw' c hc
    rw [hVal2 i w' hw']
    have h1 : w' (algebraMap (PadicAlgCl 2) F 1) ≤ w' (algebraMap (PadicAlgCl 2) F c) :=
      (hw'.1 1 c).2 (by simpa using hc)
    rw [map_one, map_one] at h1
    exact (hle i w' hw').trans h1
  · show w (D i * f i) = 1
    rw [hVal2 i w hw]
    refine le_antisymm (hle i w hw) ?_
    have h1 : ws i 1 ≤ ws i (f i) := by rw [hfi i, map_one]
    simpa using (hi 1 (f i)).1 h1
  · intro w' hw' h1
    rw [hVal2 i w' hw'] at h1
    obtain ⟨j, hj⟩ := imported_bound_spec w' hw'
    have hji : j = i := by
      by_contra hji
      have h2 : w' 1 ≤ w' (f i) := by rw [h1, map_one]
      have h3 := (hj 1 (f i)).2 h2
      rw [map_one] at h3
      exact absurd (hf2 i j hji) (not_lt.2 h3)
    subst hji
    exact hj.symm.trans hi

theorem dim_nonneg_of_one_le {γ : Γ} (h : 1 ≤ γ) : 0 ≤ size2 γ := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    exact absurd h (not_le.2 zero_lt_one)
  rw [eq_mk_dim_valuation_order γ h0, one_eq_mk_zero_zero, mk_le_mk_iff2] at h
  rcases h with h | ⟨h, _⟩ <;> linarith

theorem exists_lam_nonneg_of_place_residues {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : SquareStepRayCover l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : RootedSquareComplex A base T)
    (hn : ∀ x, isNormCompatible (PadicAlgCl 2) (N.S x).projectedUnitValuation) (s t : F) (k : ℕ) (b c : PadicAlgCl 2)
    (u : Valuation F Γ) (hu : IsGeometricValuation (PadicAlgCl 2) u) (hb : ‖b‖ ≤ 1) (hc : 1 ≤ ‖c‖)
    (hut : u (t - algebraMap (PadicAlgCl 2) F b) < 1)
    (hus : u (s - algebraMap (PadicAlgCl 2) F c) < 1)
    (hbase : t - algebraMap (PadicAlgCl 2) F b ∈ base)
    (hNonzero : t - algebraMap (PadicAlgCl 2) F b ≠ 0) (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) :
    ∃ x, 0 ≤ lam (N.S x) s t k := by
  set g := t - algebraMap (PadicAlgCl 2) F b with hg
  obtain ⟨i, a, hIn, hiff⟩ := A.all u hu ⟨g, fun h0 => by
    have h1 := valuation_eq_one_of_order_eq_zero2 hu hNonzero h0
    rw [h1] at hut
    exact lt_irrefl _ hut⟩
  have hWitness : u.IsEquiv ((A.H i).u a) := Valuation.isEquiv_of_val_le_one hiff
  have hLabelBound := ((A.H i).place a hIn).1
  have hGH2 : (A.H i).u a g < 1 := hWitness.lt_one_iff_lt_one.1 hut
  have hValNe10 : secondaryOrder ((A.H i).u a g) ≠ 0 := fun h0 => by
    have h1 := valuation_eq_one_of_order_eq_zero2 hLabelBound hNonzero h0
    rw [h1] at hGH2
    exact lt_irrefl _ hGH2
  obtain ⟨e, -, productConfig⟩ := N.marks i a hIn ⟨g, hbase, hValNe10⟩
  obtain ⟨-, hE⟩ := productConfig
  refine ⟨e.1, ?_⟩
  have hS := (N.S e.1).size e.2
  have hTs := hT (i, a)
  have hcNeZero : c ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hc
    linarith
  have hws : (N.S e.1).w e.2 s = (N.S e.1).w e.2 (algebraMap (PadicAlgCl 2) F c) :=
    (hE s hTs.1).2.2 c hcNeZero (hWitness.lt_one_iff_lt_one.1 hus)
  have hs0 : 0 ≤ size2 ((N.S e.1).projectedUnitValuation s) := by
    rw [← hS s, hws, hS]
    apply dim_nonneg_of_one_le
    have := ((hn e.1) 1 c).2 (by simpa using hc)
    simpa using this
  have hPos12 : size2 ((N.S e.1).projectedUnitValuation t) ≤ 0 := by
    rw [← hS t]
    by_cases hNonneg6 : b = 0
    · have h1 : (A.H i).u a (t - 1 - algebraMap (PadicAlgCl 2) F (-1)) < 1 := by
        have : t - 1 - algebraMap (PadicAlgCl 2) F (-1) = g := by simp [hg, hNonneg6]
        rw [this]
        exact hGH2
      have h2 := (hE (t - 1) hTs.2.2).2.2 (-1) (neg_ne_zero.2 one_ne_zero) h1
      apply dim_nonpos_of_le_one2
      have : t = (t - 1) + 1 := by ring
      rw [this]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [h2]
        simp
      · simp
    · have h2 := (hE t hTs.2.1).2.2 b hNonneg6 hGH2
      rw [h2, hS]
      apply dim_nonpos_of_le_one2
      have := ((hn e.1) b 1).2 (by simpa using hb)
      simpa using this
  unfold lam
  rw [max_eq_left hPos12, mul_zero, sub_zero]
  exact hs0

theorem direction_le_one_of_zero_order {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {S : DirectionalValuationSystem 2 (PadicAlgCl 2) F D} (d : S.Dir) {g : F}
    (h : S.projectedUnitValuation g ≤ 1) (ho : secondaryOrder (S.w d g) = 0) : S.w d g ≤ 1 := by
  by_cases hStepAux5 : g = 0
  · simp [hStepAux5]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hStepAux5
  have hx0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hStepAux5
  rw [le_iff_dim_lt_or_eq_and_order_ge2 hx0 one_ne_zero] at h
  rw [le_iff_dim_lt_or_eq_and_order_ge2 hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.real2 g] at h'⟩

theorem direction_dichotomy_of_failed_gauss {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : DirectionalValuationSystem 2 (PadicAlgCl 2) F D) {t : F}
    (homogeneous_eq_span_variable_pow : ¬ (S.projectedUnitValuation t = 1 ∧ ∀ c : PadicAlgCl 2,
        ¬ S.projectedUnitValuation (t - algebraMap (PadicAlgCl 2) F c) < 1)) :
    (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.projectedUnitValuation t) 1 with h | h | h
  · exact Or.inl fun d => (dir_lt_one_of_base_lt_one (S := S) d h).le
  · push_neg at homogeneous_eq_span_variable_pow
    obtain ⟨c, hc⟩ := homogeneous_eq_span_variable_pow h
    left
    intro d
    have hc1 : S.projectedUnitValuation (algebraMap (PadicAlgCl 2) F c) ≤ 1 := by
      have := S.projectedUnitValuation.map_sub t (t - algebraMap (PadicAlgCl 2) F c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - algebraMap (PadicAlgCl 2) F c) (algebraMap (PadicAlgCl 2) F c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (dir_lt_one_of_base_lt_one (S := S) d hc).le (direction_le_one_of_zero_order d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using dir_lt_of_base_lt2 (S := S) d (show S.projectedUnitValuation 1 <
      S.projectedUnitValuation t by simpa using h)

theorem exists_gauss_vertex2 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : SquareStepRayCover l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : RootedSquareComplex A base T) (hF :
        RegularDerivationWithConstantKernel D) (t : F)
    (hStepError : Transcendental (PadicAlgCl 2) t) (h1 : (1 : F) ∈ base) (htBound5 : t ∈ base)
    (hT : ∀ σ, t ∈ T σ) : ∃ x, IsGaussPoint (N.S x) t := by
  have hD : D t ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := hF.ker t h
    exact hStepError (by rw [hc]; exact isAlgebraic_algebraMap c)
  have t0 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  by_contra hno
  have sg : ∀ x, (∀ d, (N.S x).w d t ≤ 1) ∨ ∀ d, 1 < (N.S x).w d t :=
    fun x => direction_dichotomy_of_failed_gauss (N.S x) fun h => hno ⟨x, h⟩
  obtain ⟨x, d, hx⟩ := N.full t htBound5 1 h1 (by rwa [div_one])
  obtain ⟨x', d', hx'⟩ := N.full 1 h1 t htBound5 (by
    intro h
    have := D.leibniz t (1 / t)
    rw [mul_one_div_cancel t0, D.map_one_eq_zero, h, smul_zero, zero_add, smul_eq_mul] at this
    exact hD (by simpa [t0] using this.symm))
  rw [map_one] at hx hx'
  have step : ∀ y z, (∃ d d', N.Edge ⟨y, d⟩ ⟨z, d'⟩) →
      ((∀ d, (N.S y).w d t ≤ 1) ↔ ∀ d, (N.S z).w d t ≤ 1) := by
    rintro y z ⟨e1, e2, he⟩
    obtain ⟨-, len, -, hl⟩ := N.edge _ _ he
    have key := (hl t (hT _)).2.2
    constructor
    · intro hy
      exact (sg z).resolve_right fun h => not_le.2 (h e2) (key.1 (hy e1))
    · intro hz
      exact (sg y).resolve_right fun h => not_le.2 (h e1) (key.2 (hz e2))
  have imported_bound_spec : ∀ z, ((∀ d, (N.S N.root).w d t ≤ 1) ↔ ∀ d, (N.S z).w d t ≤ 1) := by
    intro z
    have hz := N.conn z
    induction hz with
    | refl => exact Iff.rfl
    | tail _ hyz ih => exact ih.trans (step _ _ hyz)
  have projectiveNumerator : ∀ d, (N.S x).w d t ≤ 1 := (sg x).resolve_right fun h => lt_asymm hx (h d)
  exact not_lt.2 ((imported_bound_spec x').1 ((imported_bound_spec x).2 projectiveNumerator) d') hx'

theorem dim_nonneg_of_one_lt {γ : Γ} (h : 1 < γ) : 0 ≤ size2 γ := by
  have h0 : γ ≠ 0 := (zero_lt_one.trans h).ne'
  have h1 := not_le.2 h
  rw [eq_mk_dim_valuation_order γ h0, one_eq_mk_zero_zero, mk_le_mk_iff2] at h1
  push_neg at h1
  exact h1.1

theorem direction_le_one_of_base_and_order {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : DirectionalValuationSystem 2 (PadicAlgCl 2) F D) (d : S.Dir) {g : F}
    (h : S.projectedUnitValuation g ≤ 1) (ho : secondaryOrder (S.w d g) = 0) : S.w d g ≤ 1 := by
  by_cases hStepAux5 : g = 0
  · simp [hStepAux5]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hStepAux5
  have hx0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hStepAux5
  rw [le_iff_dim_lt_or_eq_and_order_ge2 hx0 one_ne_zero] at h
  rw [le_iff_dim_lt_or_eq_and_order_ge2 hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.real2 g] at h'⟩

theorem direction_dichotomy_of_not_gauss {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : DirectionalValuationSystem 2 (PadicAlgCl 2) F D) {t : F}
    (homogeneous_eq_span_variable_pow : ¬ IsGaussPoint S t) : (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.projectedUnitValuation t) 1 with h | h | h
  · exact Or.inl fun d => (dir_lt_one_of_base_lt_one S d h).le
  · have hc : ∃ c : PadicAlgCl 2, S.projectedUnitValuation (t - algebraMap (PadicAlgCl 2) F c) < 1 := by
      by_contra hn
      push_neg at hn
      exact homogeneous_eq_span_variable_pow ⟨h, fun c => not_lt.2 (hn c)⟩
    obtain ⟨c, hc⟩ := hc
    left
    intro d
    have hc1 : S.projectedUnitValuation (algebraMap (PadicAlgCl 2) F c) ≤ 1 := by
      have := S.projectedUnitValuation.map_sub t (t - algebraMap (PadicAlgCl 2) F c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - algebraMap (PadicAlgCl 2) F c) (algebraMap (PadicAlgCl 2) F c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (dir_lt_one_of_base_lt_one S d hc).le (direction_le_one_of_base_and_order S d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using dir_lt_of_base_lt2 S d (show S.projectedUnitValuation 1 <
      S.projectedUnitValuation t by simpa using h)

theorem valuation_order_mul_neg_pow {F : Type} [Field F] (w : Valuation F Γ) {s t : F} (hs : s ≠ 0)
    (ht : t ≠ 0) (k : ℕ) : secondaryOrder (w (s * t ^ (-(k : ℤ)))) = secondaryOrder (w s) - k * secondaryOrder (w t) := by
  have e1 := eq_mk_dim_valuation_order (w s) ((Valuation.ne_zero_iff w).2 hs)
  have e2 := eq_mk_dim_valuation_order (w t) ((Valuation.ne_zero_iff w).2 ht)
  rw [map_mul, map_zpow₀, e1, e2, mk_zpow, mk_mul_mk2]
  simp only [valuation_order_mk]
  ring

theorem eq_zero_of_nonneg_finsum_zero {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (hnn : ∀ d, 0 ≤ f d) (d : α) : f d = 0 :=
  le_antisymm (hsum ▸ single_le_finsum d hfin hnn) (hnn d)

theorem order_bound_of_place_le_pow {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {u : Valuation F Γ}
    (hu : IsGeometricValuation (PadicAlgCl 2) u) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) {k : ℕ}
    (h : u s ≤ u t ^ k) : k * secondaryOrder (u t) ≤ secondaryOrder (u s) := by
  rw [eq_mk_dim_valuation_order (u s) ((Valuation.ne_zero_iff _).2 hs), eq_mk_dim_valuation_order (u t) ((Valuation.ne_zero_iff _).2 ht),
    hu.1, hu.1, ← zpow_natCast, mk_zpow, mk_le_mk_iff2] at h
  rcases h with h | ⟨-, h⟩
  · simp at h
  · exact h

theorem lam_edge_of_direction_le_one {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : SquareStepRayCover l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : RootedSquareComplex A base T) {s t : F} {k : ℕ}
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) {x : N.V} {d : (N.S x).Dir}
    {e' : Σ y, (N.S y).Dir} (he : N.Edge ⟨x, d⟩ e') (h1 : (N.S x).w d t ≤ 1) :
    ∃ len : ℝ, 0 < len ∧
      lam (N.S e'.1) s t k = lam (N.S x) s t k - len * secondaryOrder ((N.S x).w d s) := by
  obtain ⟨-, len, hlen, hg⟩ := N.edge _ _ he
  obtain ⟨-, hSqrtLe4, -⟩ := hg s (hT _).1
  obtain ⟨-, -, hCube2⟩ := hg t (hT _).2.1
  refine ⟨len, hlen, ?_⟩
  have ex : size2 ((N.S x).projectedUnitValuation t) ≤ 0 := by rw [← (N.S x).size d t]; exact dim_nonpos_of_le_one2 h1
  have hScale8 : size2 ((N.S e'.1).projectedUnitValuation t) ≤ 0 := by
    rw [← (N.S e'.1).size e'.2 t]; exact dim_nonpos_of_le_one2 (hCube2.1 h1)
  have hNegS : size2 ((N.S e'.1).projectedUnitValuation s) = size2 ((N.S x).projectedUnitValuation s) - len *
      secondaryOrder ((N.S x).w d s) := by
    rw [← (N.S e'.1).size e'.2 s, ← (N.S x).size d s]; exact hSqrtLe4
  unfold lam
  rw [max_eq_left ex, max_eq_left hScale8, hNegS]
  ring

theorem lam_edge_of_direction_gt_one {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : SquareStepRayCover l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : RootedSquareComplex A base T) {s t : F} {k : ℕ}
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) {x : N.V} {d : (N.S x).Dir}
    {e' : Σ y, (N.S y).Dir} (he : N.Edge ⟨x, d⟩ e') (h1 : 1 < (N.S x).w d t) :
    ∃ len : ℝ, 0 < len ∧ lam (N.S e'.1) s t k =
      lam (N.S x) s t k - len * (secondaryOrder ((N.S x).w d s) - k * secondaryOrder ((N.S x).w d t)) := by
  obtain ⟨-, len, hlen, hg⟩ := N.edge _ _ he
  obtain ⟨-, hSqrtLe4, -⟩ := hg s (hT _).1
  obtain ⟨-, hSq, hCube2⟩ := hg t (hT _).2.1
  refine ⟨len, hlen, ?_⟩
  have hFirst : 1 < (N.S e'.1).w e'.2 t := lt_of_not_ge fun h => not_le.2 h1 (hCube2.2 h)
  have ex : 0 ≤ size2 ((N.S x).projectedUnitValuation t) := by
    rw [← (N.S x).size d t]; exact dim_nonneg_of_one_lt h1
  have hScale8 : 0 ≤ size2 ((N.S e'.1).projectedUnitValuation t) := by
    rw [← (N.S e'.1).size e'.2 t]; exact dim_nonneg_of_one_lt hFirst
  have hNegS : size2 ((N.S e'.1).projectedUnitValuation s) = size2 ((N.S x).projectedUnitValuation s) - len *
      secondaryOrder ((N.S x).w d s) := by
    rw [← (N.S e'.1).size e'.2 s, ← (N.S x).size d s]; exact hSqrtLe4
  have intervalProjection2 : size2 ((N.S e'.1).projectedUnitValuation t) = size2 ((N.S x).projectedUnitValuation t) -
      len * secondaryOrder ((N.S x).w d t) := by
    rw [← (N.S e'.1).size e'.2 t, ← (N.S x).size d t]; exact hSq
  unfold lam
  rw [max_eq_right ex, max_eq_right hScale8, hNegS, intervalProjection2]
  ring

theorem lam_eq_neighbor_of_non_gauss_max {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : SquareStepRayCover l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : RootedSquareComplex A base T) (s t : F) (k : ℕ)
    (hs0 : s ≠ 0) (hPos12 : t ≠ 0) (hsb : s ∈ base) (htBound5 : t ∈ base)
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) (hMulHeight : s ∈ degreeBounded (PadicAlgCl 2) t k) (x : N.V)
    (hmax : ∀ y, lam (N.S y) s t k ≤ lam (N.S x) s t k) (homogeneous_eq_span_variable_pow : ¬ IsGaussPoint (N.S x) t) :
    ∀ d y d', N.Edge ⟨x, d⟩ ⟨y, d'⟩ → lam (N.S y) s t k = lam (N.S x) s t k := by
  intro d y d' he
  have hLabelBound : ∀ (i : A.I) (a : PadicAlgCl 2), InOpenDiscOrAnnulus (A.c i) a → IsGeometricValuation (PadicAlgCl 2) ((A.H i).u a) :=
    fun i a h => ((A.H i).place a h).1
  rcases direction_dichotomy_of_not_gauss (N.S x) homogeneous_eq_span_variable_pow with h1 | h1
  · have hnn : ∀ d0, 0 ≤ secondaryOrder ((N.S x).w d0 s) := by
      intro d0
      rcases N.kinds ⟨x, d0⟩ with ⟨e', heBound2⟩ | ⟨P, hP, hw⟩ | ⟨hIn, hT'⟩
      · obtain ⟨len, hlen, hl⟩ := lam_edge_of_direction_le_one N hT heBound2 (h1 d0)
        have hm := hmax e'.1
        by_contra hneg
        push_neg at hneg
        have hNegReal : ((secondaryOrder ((N.S x).w d0 s) : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
        linarith [mul_neg_of_pos_of_neg hlen hNegReal]
      · exact hw s fun b hb => (valuation_eq_one_of_order_eq_zero2 (hLabelBound _ b (hP b hb).1) hs0 ((hP b hb).2 s hsb)).le
      · have hu := hLabelBound _ _ hIn
        obtain ⟨toHeightOne, -, -⟩ := hT' s (hT _).1
        obtain ⟨-, hut, -⟩ := hT' t (hT _).2.1
        have hus := hMulHeight _ hu
        rw [max_eq_left (hut (h1 d0)), one_pow] at hus
        have hValS2 : secondaryOrder ((N.S x).w d0 s) = _ := toHeightOne
        rw [hValS2]
        exact (le_one_iff_order_nonneg_of_dim_zero _ (hu.1 s)).1 hus
    have h0 := eq_zero_of_nonneg_finsum_zero _ ((N.S x).fin s) ((N.S x).sum s) hnn d
    obtain ⟨len, -, hl⟩ := lam_edge_of_direction_le_one N hT he (h1 d)
    rw [h0, Int.cast_zero, mul_zero, sub_zero] at hl
    exact hl
  · have hf : ∀ w : Valuation F Γ, secondaryOrder (w (s * t ^ (-(k : ℤ)))) = secondaryOrder (w s) - k * secondaryOrder (w t) :=
      fun w => valuation_order_mul_neg_pow w hs0 hPos12 k
    have hnn : ∀ d0, 0 ≤ secondaryOrder ((N.S x).w d0 (s * t ^ (-(k : ℤ)))) := by
      intro d0
      rcases N.kinds ⟨x, d0⟩ with ⟨e', heBound2⟩ | ⟨P, hP, hw⟩ | ⟨hIn, hT'⟩
      · rw [hf]
        obtain ⟨len, hlen, hl⟩ := lam_edge_of_direction_gt_one N hT heBound2 (h1 d0)
        have hm := hmax e'.1
        by_contra hneg
        push_neg at hneg
        have hNegReal : ((secondaryOrder ((N.S x).w d0 s) - k * secondaryOrder ((N.S x).w d0 t) : ℤ) : ℝ) < 0 := by
          exact_mod_cast hneg
        push_cast at hNegReal
        linarith [mul_neg_of_pos_of_neg hlen hNegReal]
      · refine hw _ fun b hb => ?_
        have hu := hLabelBound _ b (hP b hb).1
        rw [map_mul, map_zpow₀, valuation_eq_one_of_order_eq_zero2 hu hs0 ((hP b hb).2 s hsb),
          valuation_eq_one_of_order_eq_zero2 hu hPos12 ((hP b hb).2 t htBound5)]
        simp
      · have hu := hLabelBound _ _ hIn
        obtain ⟨toHeightOne, -, -⟩ := hT' s (hT _).1
        obtain ⟨hCoeffZero2, -, -⟩ := hT' t (hT _).2.1
        obtain ⟨hoLeOne, -, -⟩ := hT' (t - 1) (hT _).2.2
        have hValS2 : secondaryOrder ((N.S x).w d0 s) = _ := toHeightOne
        have hValT : secondaryOrder ((N.S x).w d0 t) = _ := hCoeffZero2
        have hValTSub : secondaryOrder ((N.S x).w d0 (t - 1)) = _ := hoLeOne
        have htLower : 1 ≤ (A.H (N.src ⟨x, d0⟩).1).u (N.src ⟨x, d0⟩).2 t := by
          by_contra hlt
          push_neg at hlt
          have e1 : (A.H (N.src ⟨x, d0⟩).1).u (N.src ⟨x, d0⟩).2 (t - 1) = 1 := by
            rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
          have e2 : (N.S x).w d0 (t - 1) = (N.S x).w d0 t :=
            Valuation.map_sub_eq_of_lt_left _ (by rw [map_one]; exact h1 d0)
          refine hlt.ne (valuation_eq_one_of_order_eq_zero2 hu hPos12 ?_)
          rw [← hValT, ← e2, hValTSub, e1, one_eq_mk_zero_zero, valuation_order_mk]
        rw [hf, hValS2, hValT]
        have hus := hMulHeight _ hu
        rw [max_eq_right htLower] at hus
        linarith [order_bound_of_place_le_pow hu hs0 hPos12 hus]
    have h0 := eq_zero_of_nonneg_finsum_zero _ ((N.S x).fin _) ((N.S x).sum _) hnn d
    rw [hf] at h0
    obtain ⟨len, -, hl⟩ := lam_edge_of_direction_gt_one N hT he (h1 d)
    have hAtZero : ((secondaryOrder ((N.S x).w d s) : ℝ) - k * secondaryOrder ((N.S x).w d t)) = 0 := by exact_mod_cast h0
    rw [hAtZero, mul_zero, sub_zero] at hl
    exact hl

theorem refl_trans_gen_symm_of_symmetric {V : Type} (R : V → V → Prop) (hsymm : ∀ x y, R x y → R y x)
    {a b : V} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih

theorem exists_max_on_of_neighbor_eq {V : Type} [Finite V] (R : V → V → Prop) (root : V)
    (hsymm : ∀ x y, R x y → R y x) (hconn : ∀ x, Relation.ReflTransGen R root x) (f : V → ℝ)
    (G : V → Prop) (hG : ∃ x, G x)
    (hStep17 : ∀ x, (∀ y, f y ≤ f x) → ¬ G x → ∀ y, R x y → f y = f x) :
    ∃ x, G x ∧ ∀ y, f y ≤ f x := by
  classical
  obtain ⟨x0, hx0⟩ := hG
  obtain ⟨m, hm⟩ : ∃ m, ∀ y, f y ≤ f m := by
    haveI := Fintype.ofFinite V
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ f ⟨x0, Finset.mem_univ _⟩
    exact ⟨m, fun y => hm y (Finset.mem_univ _)⟩
  by_contra hno
  have key : ∀ x, (∀ y, f y ≤ f x) → ¬ G x := fun x hx hg => hno ⟨x, hg, hx⟩
  have hCont5 : Relation.ReflTransGen R m x0 :=
    (refl_trans_gen_symm_of_symmetric R hsymm (hconn m)).trans (hconn x0)
  have imported_bound_spec : ∀ z, Relation.ReflTransGen R m z → ∀ y, f y ≤ f z := by
    intro z hz
    induction hz with
    | refl => exact hm
    | tail _ hbc ih =>
      intro y
      rw [hStep17 _ ih (key _ ih) _ hbc]
      exact ih y
  exact key x0 (imported_bound_spec x0 hCont5) hx0

theorem padic_alg_cl_two_norm_two : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := by
  have h := PadicAlgCl.norm_extends (p := 2) ((2 : ℕ) : ℚ_[2])
  rw [map_natCast, Padic.norm_p] at h
  rw [show (2 : PadicAlgCl 2) = ((2 : ℕ) : PadicAlgCl 2) by norm_num, h]
  norm_num

end complex_existence_reduction

namespace complex_existence_reduction

theorem complex_existence_of_atlas (hSp : TranscendentalCoordinateSpec) (hN : LabeledRadiusGraphExistence)
    (hSBound2 : DiophantineExamples.ExistsControlledSquareDecomposition) {F : Type} [Field F]
    [Algebra (PadicAlgCl 2) F] {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F}
    (A : SquareStepRayCover l D) (hA : A.HasAdmissibleFactorizations) (hF : RegularDerivationWithConstantKernel D)
        (hC : IsCurveFunctionField (PadicAlgCl 2) F) : ComplexExists D := by
  classical
  intro base pairing_radical_bound hb ht
  let ι := algebraMap (PadicAlgCl 2) F
  let Q : Set F := (fun q : F × F => q.1 / q.2) '' (base ×ˢ base)
  have hQ : Q.Finite := (hb.prod hb).image _
  let E : F → Finset (ℕ × F) := fun t =>
    if h : Transcendental (PadicAlgCl 2) t then (finite_gauss_separators hC t h).choose else ∅
  let pick2 : F → F → PadicAlgCl 2 := fun t s =>
    if h : ∃ b : PadicAlgCl 2, ∃ (u : Valuation F Γ) (c : PadicAlgCl 2), IsGeometricValuation (PadicAlgCl 2) u ∧
      u (t - ι b) < 1 ∧ ‖b‖ ≤ 1 ∧ u (s - ι c) < 1 ∧ 1 ≤ ‖c‖ then h.choose else 0
  let X : Set F := ⋃ t ∈ Q, ⋃ q ∈ (E t : Set (ℕ × F)), ({t, q.2, t - ι (pick2 t q.2), t - 1} : Set F)
  have hX : X.Finite := hQ.biUnion fun t _ => (E t).finite_toSet.biUnion fun q _ =>
    (((Set.finite_singleton _).insert _).insert _).insert _
  let base' : Set F := insert 1 (base ∪ X)
  have hb' : base'.Finite := (hb.union hX).insert _
  have hsub : base ⊆ base' := fun g hg => Set.mem_insert_of_mem _ (Or.inl hg)
  let cand : A.I × PadicAlgCl 2 → F → Finset (PadicAlgCl 2) := fun σ g =>
    (exists_finite_residue_representatives A hA σ g).choose
  let T : A.I × PadicAlgCl 2 → Set F := fun σ => pairing_radical_bound ((A.H σ.1).δ σ.2) ∪ X ∪
    ⋃ g ∈ pairing_radical_bound ((A.H σ.1).δ σ.2), (fun c => g - ι c) '' (cand σ g : Set (PadicAlgCl 2))
  have hT : ∀ σ, (T σ).Finite := fun σ => ((ht _).union hX).union ((ht _).biUnion fun g _ =>
    (cand σ g).finite_toSet.image _)
  have hSubset27 : ∀ σ, pairing_radical_bound ((A.H σ.1).δ σ.2) ⊆ T σ := fun σ g hg => Or.inl (Or.inl hg)
  have hTLe2 : ∀ σ, X ⊆ T σ := fun σ g hg => Or.inl (Or.inr hg)
  obtain ⟨N⟩ := hN 2 F D l A hF base' T hb' hT
  have hn : ∀ x, isNormCompatible (PadicAlgCl 2) (N.S x).projectedUnitValuation := fun x => vertex_respects_constant_norm N x
  have hUpper : ∀ (x : N.V) (d : (N.S x).Dir) (c : PadicAlgCl 2), ‖c‖ < 1 → (N.S x).w d (ι c) < 1 := by
    intro x d c hc
    refine dir_lt_one_of_base_lt_one (N.S x) d ?_
    have : ¬ (N.S x).projectedUnitValuation (ι 1) ≤ (N.S x).projectedUnitValuation (ι c) := fun h =>
        (not_le.2 hc) (by simpa using (hn x 1 c).1 h)
    simpa [ι] using lt_of_not_ge this
  refine ⟨restrictedComplex hF hsub hSubset27 N, ⟨restrictedCore hF hsub hSubset27 N⟩,
    fun x => ⟨vertex_deriv_bounds_empty hSBound2 A hA hF N x, hn x⟩, ?_, ?_⟩
  · intro g hg h hh w hw
    have hLocalAux4 : g / h ∈ Q := ⟨(g, h), ⟨hg, hh⟩, rfl⟩
    by_cases hStepError : Transcendental (PadicAlgCl 2) (g / h)
    swap
    · obtain ⟨c, hc⟩ := hC.2 (g / h) (not_not.1 hStepError)
      rw [← hc] at hw
      exact (not_gauss_at_constant hw).elim
    set t := g / h with htDef
    obtain ⟨q, hqAux6, hqLower, hTwoLe7, hq3, hq4⟩ := (finite_gauss_separators hC t hStepError).choose_spec w hw
    have hqMem11 : q ∈ E t := by simp only [E, dif_pos hStepError]; exact hqAux6
    have h2 : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := padic_alg_cl_two_norm_two
    have hspec : Spec (PadicAlgCl 2) t := by
      have := hSp (PadicAlgCl 2) F D ![t, t, t, t] 0 h2 hC (by simpa using hStepError)
      simpa using this
    have hnlt : ¬ StrictLe (PadicAlgCl 2) t q.2 1 := by
      rintro ⟨r, hr, hle⟩
      obtain ⟨c, hc1, hcBound3⟩ := exists_norm_ge_lt_one h2 hr
      have h3 := hle w hw c hc1
      rw [hq3] at h3
      have h4 : ¬ w (ι 1) ≤ w (ι c) := fun h' => (not_le.2 hcBound3) (by simpa using (hw.1 1 c).1 h')
      exact h4 (by simpa [ι] using h3)
    obtain ⟨u0, prodB, c0, hu0, hut, hNonneg6, hus, hc0⟩ := hspec.residue_structure q.1 q.2 hqLower hnlt
    have hExists14 : ∃ b : PadicAlgCl 2, ∃ (u : Valuation F Γ) (c : PadicAlgCl 2), IsGeometricValuation (PadicAlgCl 2) u ∧
        u (t - ι b) < 1 ∧ ‖b‖ ≤ 1 ∧ u (q.2 - ι c) < 1 ∧ 1 ≤ ‖c‖ :=
      ⟨prodB, u0, c0, hu0, hut, hNonneg6, hus, hc0⟩
    have hPickEq2 : pick2 t q.2 = hExists14.choose := by simp only [pick2, dif_pos hExists14]
    obtain ⟨u1, c1, hu1, hbVal3, hb1, hcNorm, hc1⟩ := hExists14.choose_spec
    rw [← hPickEq2] at hbVal3 hb1
    have hXm : ∀ y ∈ ({t, q.2, t - ι (pick2 t q.2), t - 1} : Set F), y ∈ X := fun y hy =>
      Set.mem_iUnion₂.2 ⟨t, hLocalAux4, Set.mem_iUnion₂.2 ⟨q, hqMem11, hy⟩⟩
    have hXAux6 : t ∈ X := hXm _ (by simp)
    have hXs : q.2 ∈ X := hXm _ (by simp)
    have hBAux2 : t - ι (pick2 t q.2) ∈ X := hXm _ (by simp)
    have hX1 : t - 1 ∈ X := hXm _ (by simp)
    have hB : ∀ y ∈ X, y ∈ base' := fun y hy => Set.mem_insert_of_mem _ (Or.inr hy)
    have hTm : ∀ σ, q.2 ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ := fun σ =>
      ⟨hTLe2 σ hXs, hTLe2 σ hXAux6, hTLe2 σ hX1⟩
    have hPos12 : t ≠ 0 := fun h0 => hStepError (by rw [h0]; exact isAlgebraic_zero)
    have hSubNe4 : t - ι (pick2 t q.2) ≠ 0 := fun h0 => hStepError (by
      rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
    have hs0 : q.2 ≠ 0 := fun h0 => by rw [h0, map_zero] at hq3; exact zero_ne_one hq3
    obtain ⟨x1, hx1⟩ := exists_lam_nonneg_of_place_residues N hn q.2 t q.1 (pick2 t q.2) c1 u1 hu1 hb1 hc1 hbVal3 hcNorm
      (hB _ hBAux2) hSubNe4 hTm
    haveI := N.finite
    obtain ⟨x, hxs, hMax6⟩ := exists_max_on_of_neighbor_eq (fun y z => ∃ d d', N.Edge ⟨y, d⟩ ⟨z, d'⟩) N.root
      (fun y z ⟨d, d', he⟩ => ⟨d', d, N.symm _ _ he⟩) N.conn (fun y => lam (N.S y) q.2 t q.1)
      (fun y => IsGaussPoint (N.S y) t)
      (exists_gauss_vertex2 N hF t hStepError (Set.mem_insert _ _) (hB _ hXAux6) fun σ => hTLe2 σ hXAux6)
      (fun y hy hny z ⟨d, d', he⟩ => lam_eq_neighbor_of_non_gauss_max N q.2 t q.1 hs0 hPos12 (hB _ hXs) (hB _ hXAux6) hTm hqLower
        y hy hny d z d' he)
    have hgx : (N.S x).projectedUnitValuation ∈ gaussValuations (PadicAlgCl 2) t := mem_centered_of_sub_not_lt_one _ (hn x) hxs.1 hxs.2
    have hLamBound : lam (N.S x) q.2 t q.1 = size2 ((N.S x).projectedUnitValuation q.2) := by
      simp [lam, hxs.1, one_eq_mk_zero_zero, dim_mk]
    have hLeOne2 : (N.S x).projectedUnitValuation q.2 ≤ 1 := by
      have := hTwoLe7 _ hgx 1 (by simp)
      simpa using this
    have hlg : size2 ((N.S x).projectedUnitValuation q.2) = 0 :=
      le_antisymm (dim_nonpos_of_le_one2 hLeOne2) (by have := hMax6 x1; linarith)
    have hFirst : (N.S x).projectedUnitValuation q.2 = 1 :=
      eq_one_of_dim_order_zero7 ((Valuation.ne_zero_iff _).2 hs0) hlg ((N.S x).real2 _)
    exact ⟨x, hq4 _ hgx hFirst⟩
  · intro e e' hE g hg c hle hlt
    obtain ⟨hs, len, hlen, hl⟩ := N.edge e e' hE
    have hδ : (N.S e.1).δ e.2 = (A.H (N.src e).1).δ (N.src e).2 := (N.upperRay e).2.1
    have hg' : g ∈ pairing_radical_bound ((A.H (N.src e).1).δ (N.src e).2) := by rw [← hδ]; exact hg
    obtain ⟨c', hcPrimeMem, hcc, hwNe2⟩ := (exists_finite_residue_representatives A hA (N.src e) g).choose_spec ((N.S e.1).w e.2)
      (N.upperRay e).1 ((N.S e.1).const e.2) (hUpper e.1 e.2) ((N.S e.1).value e.2) hle c hlt
    have hmem : g - ι c' ∈ T (N.src e) :=
      Or.inr (Set.mem_iUnion₂.2 ⟨g, hg', ⟨c', hcPrimeMem, rfl⟩⟩)
    have hlt' : (N.S e'.1).w e'.2 (g - ι c') < 1 := by
      by_cases h0 : g - ι c' = 0
      · rw [h0, map_zero]; exact zero_lt_one
      obtain ⟨one_le_I_one, three_le_two_pow_I_one, one_le_Co⟩ := hl _ hmem
      exact lt_one_of_edge_transport len ((Valuation.ne_zero_iff _).2 h0) one_le_I_one three_le_two_pow_I_one one_le_Co hwNe2
    have hcs : (N.S e'.1).w e'.2 (ι (c' - c)) < 1 := hUpper e'.1 e'.2 _ (by rwa [norm_sub_rev])
    have he : g - ι c = (g - ι c') + ι (c' - c) := by rw [map_sub]; ring
    show (N.S e'.1).w e'.2 (g - ι c) < 1
    rw [he]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt' hcs)

end complex_existence_reduction

theorem complex_existence_reduction : AtlasReductionFromGraphAndDiscriminant := by
  intro hSp hN hSBound2 p _ F _ _ D hp l A hA hF hC
  subst hp
  exact complex_existence_reduction.complex_existence_of_atlas hSp hN hSBound2 A hA hF hC

end ArithmeticCore.GaussNorm
