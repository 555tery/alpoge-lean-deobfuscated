/- Reading edition
Constructs a bounded Fourier system from products of base and fibre coordinates and powers
of a scalar form, and proves the product coordinates detect tangent directions.
-/

import P.AdditionalResults.S.ScalarBihomogeneousFourierSystem
import P.AdditionalResults.B.BoundedFourierExpansionArithmetic

namespace HeightConstants

variable {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype S] {k m : ℕ}
  (X : ScalarBihomogeneousSystem σ α β γ S k m)

private theorem fourier_monomial_ne_zero (d : σ →₀ ℕ) (ξ : σ → ℂ) : fourierMonomial d ξ ≠ 0 := Complex.exp_ne_zero _

private theorem exists_bounded_fourier_expansion_prod {ι : Type} [Fintype ι] {H : Set (σ → ℂ)} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i, ∃ B, HasBoundedFourierExpansion H B (F i)) : ∃ B, HasBoundedFourierExpansion H B fun ξ => ∏ i, F i ξ := by
  choose B hB using h
  obtain ⟨A, hA⟩ := Finite.exists_le B
  exact ⟨_, HasBoundedFourierExpansion.abelianProd fun i _ => (hB i).mono (hA i)⟩

private theorem fourier_monomial_norm_shift_le (d : σ →₀ ℕ) (ξ : σ → ℂ) {B : ℕ} (hB : 0 < B) {t : ℂ} (ht : t.im = -1 / B) :
    ‖fourierMonomial d fun j => ξ j + t‖ ≤ ‖fourierMonomial d ξ‖ * Real.exp Real.pi ^ d.degree := by
  have b : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rw [fourier_monomial_diagonal_shift, norm_mul, norm_pow, Complex.norm_exp]
  gcongr
  have : (Real.pi * Complex.I * t).re = Real.pi / B := by simp [ht]; ring
  rw [this]
  exact div_le_self Real.pi_pos.le b

private theorem HasBoundedFourierExpansion.differentiableAt_line_zero {H : Set (σ → ℂ)} {B : ℕ} {F : (σ → ℂ) → ℂ} (h : HasBoundedFourierExpansion H B F)
    (hH : IsOpen H) {ξ : σ → ℂ} (hξ : ξ ∈ H) (v : σ → ℂ) : DifferentiableAt ℂ (fun t : ℂ => F (ξ + t • v)) 0 := by
  obtain ⟨a, ha, -⟩ := h
  exact DifferentiableAt.comp (g := F) 0 (by simpa using (ha.analytic_on_nhd hH ξ hξ).differentiableAt) (by fun_prop)

private theorem hasDerivAt_of_mul_eq_scalar_mul {G f : ℂ → ℂ} {c : ℂ} (hG : DifferentiableAt ℂ G 0) (hGZeroNe3 : G 0 ≠ 0)
    (hf : DifferentiableAt ℂ f 0) (h : HasDerivAt (fun t => G t * f t) (c * (G 0 * f 0)) 0) :
    HasDerivAt f ((c - deriv G 0 / G 0) * f 0) 0 := by
  have e := (hG.hasDerivAt.fun_mul hf.hasDerivAt).unique h
  convert hf.hasDerivAt using 1
  field_simp
  linear_combination -e

omit [Fintype γ] [Fintype S] in
private theorem ScalarBihomogeneousSystem.exists_bound_scaled_product_coordinate (e : ℕ) (s : S) (o) :
    ∃ B, HasBoundedFourierExpansion X.domain B fun ξ => X.abelian_unit_and_product_data (k * e) (m * e) e s ξ o := by
  cases o with
  | none =>
    obtain ⟨B, h⟩ := X.hasBoundedFourierExpansion_frame s
    exact ⟨_, (h.pow e).congr fun ξ _ => by simp [ScalarBihomogeneousSystem.abelian_unit_and_product_data, mul_pow, pow_mul]⟩
  | some u =>
    obtain ⟨A, h₁⟩ := exists_bounded_fourier_expansion_prod fun i => X.leftFourier s (u.1 i)
    obtain ⟨B, h₂⟩ := exists_bounded_fourier_expansion_prod fun i => X.rightFourier s (u.2 i)
    exact ⟨_, (h₁.mul h₂).congr fun ξ _ => by simp [ScalarBihomogeneousSystem.abelian_unit_and_product_data, Finset.prod_mul_distrib, mul_left_comm]⟩

omit [Fintype γ] [Fintype S] in
private theorem ScalarBihomogeneousSystem.exists_smul_product_data_of_proportional (e : ℕ) {s s' : S} {ξ compositeMap : σ → ℂ} (h : ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
    X.base s ξ = c • X.base s' compositeMap ∧ X.fibre s ξ = d • X.fibre s' compositeMap ∧ X.form s ξ = c ^ k * d ^ m * X.form s' compositeMap) :
    ∃ c : ℂ, c ≠ 0 ∧ X.abelian_unit_and_product_data (k * e) (m * e) e s ξ = c • X.abelian_unit_and_product_data (k * e) (m * e) e s' compositeMap := by
  obtain ⟨c, d, hc, hd, h₁, h₂, h₃⟩ := h
  have n := fourier_monomial_ne_zero X.denominator ξ
  have n' := fourier_monomial_ne_zero X.denominator compositeMap
  refine ⟨(fourierMonomial X.denominator ξ / fourierMonomial X.denominator compositeMap) ^ (m * e) * c ^ (k * e) * d ^ (m * e),
    by positivity, funext fun o => ?_⟩
  cases o <;>
  · simp only [ScalarBihomogeneousSystem.abelian_unit_and_product_data, h₁, h₂, h₃, Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, div_pow,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    field_simp

omit [Fintype γ] [Fintype S] in
private theorem ScalarBihomogeneousSystem.norm_product_data_le (K L e : ℕ) (s : S) {ξ : σ → ℂ} {C : ℝ} (hC : 1 ≤ C)
    (h₁ : ∀ a, ‖X.base s ξ a‖ ≤ C) (h₂ : ∀ b, ‖X.fibre s ξ b‖ ≤ C) (h₃ : ‖X.form s ξ‖ ≤ C) :
    ‖X.abelian_unit_and_product_data K L e s ξ‖ ≤ ‖fourierMonomial X.denominator ξ‖ ^ L * C ^ (K + L + e) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => ?_
  rw [ScalarBihomogeneousSystem.abelian_unit_and_product_data, norm_mul, norm_pow]
  gcongr
  cases o with
  | none =>
    rw [Option.elim, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h₃ e).trans (pow_le_pow_right₀ hC (by omega))
  | some u =>
    rw [Option.elim, norm_mul, norm_prod, norm_prod]
    calc _ ≤ (∏ _i : Fin K, C) * ∏ _i : Fin L, C := by gcongr <;> simp [h₁, h₂]
      _ = C ^ (K + L) := by simp [pow_add]
      _ ≤ _ := pow_le_pow_right₀ hC (by omega)

omit [Fintype γ] [Fintype S] in
theorem ScalarBihomogeneousSystem.denominator_pow_le_norm_product_coordinates (K L e : ℕ) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    ‖fourierMonomial X.denominator ξ‖ ^ L ≤ 2 ^ (K + L) * ‖X.abelian_unit_and_product_data K L e s ξ ∘ some‖ := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s ξ hξ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (fun _ => a, fun _ => b)) (by positivity))
  simp only [Function.comp, ScalarBihomogeneousSystem.abelian_unit_and_product_data, Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_mul, norm_pow]
  calc _ = 2 ^ (K + L) * (‖fourierMonomial X.denominator ξ‖ ^ L * ((1 / 2) ^ K * (1 / 2) ^ L)) := by
        rw [← pow_add, mul_left_comm, ← mul_pow]
        simp
    _ ≤ _ := by gcongr

omit [Fintype γ] in
theorem ScalarBihomogeneousSystem.exists_system_of_scaled_products (e A : ℕ) : ∃ B, A ≤ B ∧ ∃ Y : System σ _ S B, Y.domain = X.domain ∧
    Y.reduced = X.reduced ∧ Y.value = X.abelian_unit_and_product_data (k * e) (m * e) e := by
  obtain ⟨R, C, U, -, hU, hR, hC⟩ := X.upper
  choose E hE using fun p : S × _ => X.exists_bound_scaled_product_coordinate e p.1 p.2
  obtain ⟨E₀, hEZero⟩ := Finite.exists_le E
  obtain ⟨T, hT⟩ := exists_nat_ge
    ((Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) * max C 1 ^ (k * e + m * e + e) * 2 ^ (k * e + m * e))
  refine ⟨A + 1 + Fintype.card σ + Fintype.card S + R + E₀ + T, by omega,
    { domain := X.domain
      reduced := X.reduced
      value := X.abelian_unit_and_product_data (k * e) (m * e) e
      pos := by omega
      hCard19 := by omega
      cardBound3 := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      hSiegel4 := X.hSiegel4
      hPeriodShift := X.hPeriodShift
      exists_bound_comp_null_form := fun s o => (hE (s, o)).mono ((hEZero _).trans (by omega))
      conjugate := fun s s' ξ hξ => (X.conjugate s s' ξ hξ).imp fun _ h => ⟨h.1, X.exists_smul_product_data_of_proportional e h.2⟩
      reduce := fun s ξ hξ => (X.reduce s ξ hξ).imp fun _ h => h.imp fun _ h => ⟨h.1, X.exists_smul_product_data_of_proportional e h.2⟩
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, rfl⟩
  have mem := hR ξ hξ _ (by omega) t ht
  refine ⟨hU mem, fun s => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hC s _ mem
  have l₁ := X.norm_product_data_le (k * e) (m * e) e s (le_max_right C 1) (fun a => le_max_of_le_left (h₁ a))
    (fun b => le_max_of_le_left (h₂ b)) (le_max_of_le_left h₃)
  have l₂ := fourier_monomial_norm_shift_le X.denominator ξ (by omega) ht
  have l₃ := X.denominator_pow_le_norm_product_coordinates (k * e) (m * e) e s hξ
  have l₄ : ‖X.abelian_unit_and_product_data (k * e) (m * e) e s ξ ∘ some‖ ≤ ‖X.abelian_unit_and_product_data (k * e) (m * e) e s ξ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => norm_le_pi_norm _ (some u)
  calc _ ≤ (‖fourierMonomial X.denominator ξ‖ * Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) *
        max C 1 ^ (k * e + m * e + e) := l₁.trans (by gcongr)
    _ ≤ 2 ^ (k * e + m * e) * ‖X.abelian_unit_and_product_data (k * e) (m * e) e s ξ‖ *
        (Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) * max C 1 ^ (k * e + m * e + e) := by
      rw [mul_pow]
      gcongr
      exact l₃.trans (by gcongr)
    _ = _ * ‖X.abelian_unit_and_product_data (k * e) (m * e) e s ξ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT.trans (Nat.cast_le.2 (by omega))) (norm_nonneg _)

omit [Fintype γ] [Fintype S] in
theorem ScalarBihomogeneousSystem.eq_zero_of_product_deriv_proportional {K L : ℕ} (hK : K ≠ 0) (hL : L ≠ 0) (e : ℕ) (s : S) {ξ v : σ → ℂ}
    (hξ : ξ ∈ X.reduced) {c : ℂ} (h : ∀ u, HasDerivAt (fun t : ℂ => X.abelian_unit_and_product_data K L e s (ξ + t • v) (some u))
      (c * X.abelian_unit_and_product_data K L e s ξ (some u)) 0) : v = 0 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  obtain ⟨⟨a₀, ha⟩, b₀, hb⟩ := X.lower s ξ hξ
  have mem := X.hSiegel4 hξ
  have a0 : X.base s ξ a₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le ha)
  have prodB : X.fibre s ξ b₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le hb)
  have n := fourier_monomial_ne_zero X.denominator
  have standardPencil : DifferentiableAt ℂ (fun t : ℂ => fourierMonomial X.denominator (ξ + t • v)) 0 := by
    unfold fourierMonomial
    fun_prop
  have dA (a) : DifferentiableAt ℂ (fun t : ℂ => X.base s (ξ + t • v) a) 0 :=
    (X.leftFourier s a).choose_spec.differentiableAt_line_zero X.isOpen mem v
  have hMAux (b) : DifferentiableAt ℂ (fun t : ℂ => X.fibre s (ξ + t • v) b) 0 := by
    simpa only [mul_div_cancel_left₀ _ (n _)] using
      ((X.rightFourier s b).choose_spec.differentiableAt_line_zero X.isOpen mem v).fun_div standardPencil (n _)
  have key (i j : ℕ) {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) := hasDerivAt_of_mul_eq_scalar_mul (c := c)
    (((standardPencil.fun_pow (L + 1)).fun_mul ((dA a₀).fun_pow i)).fun_mul ((hMAux b₀).fun_pow j)) (by simp [n, a0, prodB]) hf
  have hA (a) := key K (L + 1) (dA a) (by
    convert h (Fin.cons a fun _ => a₀, fun _ => b₀) using 2 <;>
    · simp [ScalarBihomogeneousSystem.abelian_unit_and_product_data, Fin.prod_univ_succ]
      ring)
  have hB (b) := key (K + 1) L (hMAux b) (by
    convert h (fun _ => a₀, Fin.cons b fun _ => b₀) using 2 <;>
    · simp [ScalarBihomogeneousSystem.abelian_unit_and_product_data, Fin.prod_univ_succ]
      ring)
  simp only [zero_smul, add_zero] at hA hB
  exact X.phaseBound s ξ hξ _ _ v hA hB

end HeightConstants
