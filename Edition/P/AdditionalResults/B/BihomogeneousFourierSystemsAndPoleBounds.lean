/- Reading edition
Constructs bounded Fourier systems from denominator-cleared products of base and fibre
coordinates and derives a uniform pole bound under cyclotomic coefficient hypotheses.
-/

import P.AdditionalResults.F.FourierCoefficientSubringsAndRelations
import P.AdditionalResults.S.ScalarFormProductFourierSystem
import P.AdditionalResults.E.ExplicitVectorFormFourierSystemBounds

namespace HeightConstants

open PeriodLatticeRealization MvPolynomial

open private ScalarBihomogeneousSystem.combined_eq_smul_of_rescaling ScalarBihomogeneousSystem.lift_degree_le fourier_monomial_norm_shift_le
  from P.AdditionalResults.S.ScalarFormProductFourierSystem
open private exp_pi_le_25 base_le_bound from P.AdditionalResults.E.ExplicitVectorFormFourierSystemBounds

variable {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] {k m : ℕ} (X : ScalarBihomogeneousSystem σ α β γ S k m)

structure ScalarBihomogeneousSystem.Sized2 [Fintype S] (A : ℕ) : Prop where
  card : Fintype.card σ ≤ A ∧ Fintype.card α ≤ A ∧ Fintype.card β ≤ A ∧ Fintype.card S ≤ A
  degree : X.denominator.degree ≤ A
  base : ∀ s a, HasBoundedFourierExpansion X.domain A fun ξ => X.base s ξ a
  fibre : ∀ s b, HasBoundedFourierExpansion X.domain A fun ξ => fourierMonomial X.denominator ξ * X.fibre s ξ b
  form : ∀ s, HasBoundedFourierExpansion X.domain A fun ξ => fourierMonomial X.denominator ξ ^ m * X.form s ξ
  upper : ∀ ξ ∈ X.reduced, ∀ B : ℕ, A ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ X.domain ∧ ∀ s,
    (∀ a, ‖X.base s (fun j => ξ j + t) a‖ ≤ A) ∧ (∀ b, ‖X.fibre s (fun j => ξ j + t) b‖ ≤ A) ∧
      ‖X.form s fun j => ξ j + t‖ ≤ A

structure ScalarBihomogeneousSystem.Over (O : Subring ℂ) : Prop where
  base : ∀ s a, (fun ξ => X.base s ξ a) ∈ fourierFunctionsOver O X.domain
  fibre : ∀ s b, (fun ξ => fourierMonomial X.denominator ξ * X.fibre s ξ b) ∈ fourierFunctionsOver O X.domain
  form : ∀ s, (fun ξ => fourierMonomial X.denominator ξ ^ m * X.form s ξ) ∈ fourierFunctionsOver O X.domain

private theorem fourier_monomial_ne_zero (d : σ →₀ ℕ) (ξ : σ → ℂ) : fourierMonomial d ξ ≠ 0 := Complex.exp_ne_zero _

private theorem ScalarBihomogeneousSystem.product_coord_mem_expansion_ring {O : Subring ℂ} (hO : X.Over O) (e : ℕ) (s : S) (o) :
    (fun ξ => X.abelian_unit_and_product_data (k * e) (m * e) e s ξ o) ∈ fourierFunctionsOver O X.domain := by
  cases o with
  | none =>
    exact mem_fourierFunctionsOver_of_eqOn (pow_mem (hO.form s) e) fun ξ _ => by simp [ScalarBihomogeneousSystem.abelian_unit_and_product_data, mul_pow, pow_mul]
  | some u =>
    exact mem_fourierFunctionsOver_of_eqOn (mul_mem (prod_mem (t := Finset.univ) fun i _ => hO.base s (u.1 i))
      (prod_mem (t := Finset.univ) fun i _ => hO.fibre s (u.2 i))) fun ξ _ => by
        simp [ScalarBihomogeneousSystem.abelian_unit_and_product_data, Finset.prod_mul_distrib, mul_left_comm]

private theorem ScalarBihomogeneousSystem.product_coord_bounded_expansion [Fintype S] {A : ℕ} (hA : X.Sized2 A) (e : ℕ) (s : S) (o) :
    HasBoundedFourierExpansion X.domain (combinedSystemBound A k m e) fun ξ => X.abelian_unit_and_product_data (k * e) (m * e) e s ξ o := by
  have hσ := hA.card.1
  have bound : ∀ i, i * (A + Fintype.card σ) ≤ i * (2 * A) := fun i => Nat.mul_le_mul_left _ (by omega)
  refine HasBoundedFourierExpansion.mono ?_ (base_le_bound A k m e)
  cases o with
  | none =>
    refine (((hA.form s).pow e).congr fun ξ _ => by simp [ScalarBihomogeneousSystem.abelian_unit_and_product_data, mul_pow, pow_mul]).mono ?_
    nlinarith [bound e, Nat.zero_le (A * (k * e)), Nat.zero_le (A * (m * e)), Nat.zero_le ((k + m + 1) * e)]
  | some u =>
    refine (((HasBoundedFourierExpansion.abelianProd (s := Finset.univ) fun i _ => hA.base s (u.1 i)).mul
      (HasBoundedFourierExpansion.abelianProd (s := Finset.univ) fun i _ => hA.fibre s (u.2 i))).congr fun ξ _ => by
        simp [ScalarBihomogeneousSystem.abelian_unit_and_product_data, Finset.prod_mul_distrib, mul_left_comm]).mono ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    nlinarith [bound (k * e), bound (m * e), Nat.zero_le (A * e), Nat.zero_le ((k + m + 1) * e)]

private theorem ScalarBihomogeneousSystem.exists_product_coordinate_system [Fintype S] {A : ℕ} (hA : X.Sized2 A) (e : ℕ) :
    ∃ Y : System σ _ S (combinedSystemBound A k m e),
      Y.domain = X.domain ∧ Y.reduced = X.reduced ∧ Y.value = X.abelian_unit_and_product_data (k * e) (m * e) e := by
  have exists_cubic_dominant : A + 1 ≤ combinedSystemBound A k m e := (Nat.le_mul_of_pos_right _ (by omega)).trans (base_le_bound A k m e)
  have hσ := hA.card.1
  have hS := hA.card.2.2.2
  refine ⟨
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
      exists_bound_comp_null_form := X.product_coord_bounded_expansion hA e
      conjugate := fun s s' ξ hξ => (X.conjugate s s' ξ hξ).imp fun _ h =>
        ⟨h.1, ScalarBihomogeneousSystem.combined_eq_smul_of_rescaling X e h.2⟩
      reduce := fun s ξ hξ => (X.reduce s ξ hξ).imp fun _ h => h.imp fun _ h =>
        ⟨h.1, ScalarBihomogeneousSystem.combined_eq_smul_of_rescaling X e h.2⟩
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, rfl⟩
  obtain ⟨mem, hC⟩ := hA.upper ξ hξ _ (by omega) t ht
  refine ⟨mem, fun s => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hC s
  have one : (1 : ℝ) ≤ A + 1 := le_add_of_nonneg_left A.cast_nonneg
  have succ : (A : ℝ) ≤ A + 1 := (lt_add_one _).le
  have l₁ := ScalarBihomogeneousSystem.lift_degree_le X (k * e) (m * e) e s one (fun a => (h₁ a).trans succ)
    (fun b => (h₂ b).trans succ) (h₃.trans succ)
  have l₂ : ‖fourierMonomial X.denominator fun j => ξ j + t‖ ≤ ‖fourierMonomial X.denominator ξ‖ * 48 ^ A :=
    (fourier_monomial_norm_shift_le X.denominator ξ (by omega) ht).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (Real.exp_pos _).le exp_pi_le_25 _).trans (pow_le_pow_right₀ (by norm_num) hA.degree))
      (norm_nonneg _))
  have l₃ := X.denominator_pow_le_norm_product_coordinates (k * e) (m * e) e s hξ
  have l₄ : ‖X.abelian_unit_and_product_data (k * e) (m * e) e s ξ ∘ some‖ ≤ ‖X.abelian_unit_and_product_data (k * e) (m * e) e s ξ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => norm_le_pi_norm _ (some u)
  have split : (k + m + 1) * e = k * e + m * e + e := by ring
  calc _ ≤ (‖fourierMonomial X.denominator ξ‖ * 48 ^ A) ^ (m * e) * (A + 1) ^ (k * e + m * e + e) := l₁.trans (by gcongr)
    _ ≤ 2 ^ (k * e + m * e) * ‖X.abelian_unit_and_product_data (k * e) (m * e) e s ξ‖ * (48 ^ A) ^ (m * e) *
        (A + 1) ^ (k * e + m * e + e) := by
      rw [mul_pow]
      gcongr
      exact l₃.trans (by gcongr)
    _ ≤ 48 ^ ((k + m + 1) * e + 5) * ‖X.abelian_unit_and_product_data (k * e) (m * e) e s ξ‖ * (48 ^ A) ^ ((k + m + 1) * e + 5) *
        (A + 1) ^ ((k + m + 1) * e + 5) := by
      gcongr ?_ * _ * ?_ * ?_
      · exact (pow_le_pow_left₀ zero_le_two (by norm_num) _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      · exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
      · exact pow_le_pow_right₀ one (by omega)
    _ = _ := by
      simp only [combinedSystemBound, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ 48 A,
        mul_pow]
      ring

private theorem card_product_indices_le {A : ℕ} (h₁ : Fintype.card α ≤ A) (h₂ : Fintype.card β ≤ A) (k m e : ℕ) :
    Fintype.card ((Fin (k * e) → α) × (Fin (m * e) → β)) ≤ combinedSystemBound A k m e := by
  have split : (k + m + 1) * e = k * e + m * e + e := by ring
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, combinedSystemBound]
  calc _ ≤ (A + 1) ^ (k * e) * (A + 1) ^ (m * e) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    _ ≤ (A + 1) ^ ((k + m + 1) * e + 5) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right A.succ_pos (by omega)
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by positivity)) _

private theorem ScalarBihomogeneousSystem.exists_base_ne_zero_and_fibre_ne_zero (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.domain) :
    (∃ a, X.base s ξ a ≠ 0) ∧ ∃ b, X.fibre s ξ b ≠ 0 := by
  obtain ⟨s', combined, h', c, d, hc, hd, h₁, h₂, -⟩ := X.reduce s ξ hξ
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s' combined h'
  refine ⟨⟨a, ?_⟩, b, ?_⟩
  · rw [h₁]
    exact mul_ne_zero hc (norm_pos_iff.1 (one_half_pos.trans_le ha))
  · rw [h₂]
    exact mul_ne_zero hd (norm_pos_iff.1 (one_half_pos.trans_le hb))

private theorem ScalarBihomogeneousSystem.product_coord_ne_zero {K L : ℕ} (e : ℕ) {s : S} {ξ : σ → ℂ}
    {u : (Fin K → α) × (Fin L → β)} (h₁ : ∀ i, X.base s ξ (u.1 i) ≠ 0) (h₂ : ∀ i, X.fibre s ξ (u.2 i) ≠ 0) :
    X.abelian_unit_and_product_data K L e s ξ (some u) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (fourier_monomial_ne_zero _ _))
    (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => h₁ i) (Finset.prod_ne_zero_iff.2 fun i _ => h₂ i))

private theorem ScalarBihomogeneousSystem.exists_uniform_bound_on_reduced : ∃ C : ℝ, 1 ≤ C ∧ ∀ s, ∀ ξ ∈ X.reduced,
    (∀ a, ‖X.base s ξ a‖ ≤ C) ∧ (∀ b, ‖X.fibre s ξ b‖ ≤ C) ∧ ‖X.form s ξ‖ ≤ C := by
  obtain ⟨-, C, U, hU, -, -, h⟩ := X.upper
  refine ⟨max 1 C, le_max_left _ _, fun s ξ hξ => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h s ξ (hU hξ)
  exact ⟨fun a => le_max_of_le_right (h₁ a), fun b => le_max_of_le_right (h₂ b), le_max_of_le_right h₃⟩

private theorem ScalarBihomogeneousSystem.norm_product_coord_le_base_factor {K L : ℕ} (e : ℕ) {s : S} {ξ : σ → ℂ} {C : ℝ} (hC : 1 ≤ C)
    (h₁ : ∀ a, ‖X.base s ξ a‖ ≤ C) (h₂ : ∀ b, ‖X.fibre s ξ b‖ ≤ C) (u : (Fin K → α) × (Fin L → β)) (i : Fin K) :
    ‖X.abelian_unit_and_product_data K L e s ξ (some u)‖ ≤
      ‖fourierMonomial X.denominator ξ‖ ^ L * (‖X.base s ξ (u.1 i)‖ * C ^ (K + L)) := by
  have a : ∏ j ∈ Finset.univ.erase i, ‖X.base s ξ (u.1 j)‖ ≤ C ^ K :=
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h₁ _).trans <| (Finset.prod_const C).trans_le
      (pow_le_pow_right₀ hC ((Finset.card_le_univ _).trans_eq (Fintype.card_fin K)))
  have b : ∏ j, ‖X.fibre s ξ (u.2 j)‖ ≤ C ^ L :=
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h₂ _).trans_eq (by simp)
  simp only [ScalarBihomogeneousSystem.abelian_unit_and_product_data, Option.elim_some, norm_mul, norm_pow, norm_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc, pow_add]
  gcongr

theorem ScalarBihomogeneousSystem.bounded_relation_of_cyclotomic_coefficients [Fintype γ] [Fintype S] {A e n : ℕ} {ζ : ℂ} (hA : X.Sized2 A) (hn : n ≠ 0) (hζ : ζ ^ n = 1)
    (hO : X.Over (Algebra.adjoin ℤ {ζ}).toSubring) (hk : k ≠ 0) (hm : m ≠ 0) (he : e ≠ 0)
    (hγ : Fintype.card γ ≤ k * e) (s : S) :
    IsBoundedIntegralRelation (dependenceHeightBound (combinedSystemBound A k m e) ^ n) (algebraic_dependence_degree (combinedSystemBound A k m e) * n * e)
      {d : (σ → ℂ) × ℂˣ × ℂˣ | d.1 ∈ X.domain}
      (fun d => Sum.elim (fun a => d.2.1 * X.base s d.1 a) fun b => d.2.2 * X.fibre s d.1 b)
      fun d => d.2.1 ^ k * d.2.2 ^ m * X.form s d.1 := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (hγ.trans_eq (Fintype.card_fin (k * e)).symm)
  obtain ⟨Y, hd, hr, hWitness⟩ := X.exists_product_coordinate_system hA e
  obtain ⟨s₀, pZero, h₀, hc⟩ := X.nonempty4
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.exists_base_ne_zero_and_fibre_ne_zero s₀ h₀
  obtain ⟨C, hC, rowSchedule⟩ := X.exists_uniform_bound_on_reduced
  have key := Y.bounded_relation_of_cyclotomic_coefficients hn hζ (hd ▸ hWitness ▸ X.product_coord_mem_expansion_ring hO e) (y := some) (f := none)
    (l := (Function.extend j X.map19 fun _ => a, fun _ => b)) (C := C ^ e * 2 ^ (k * e + m * e))
    (card_product_indices_le hA.card.2.1 hA.card.2.2.1 k m e) ?_ ?_ ?_ ?_
  · refine (IsBoundedIntegralRelation.of_nat_mul_pow one_ne_zero he (key.transfer
      (fun u => (∏ i, MvPolynomial.X (.inl (u.1 i))) * ∏ i, MvPolynomial.X (.inr (u.2 i)))
        fun ⟨ξ, c, d⟩ hξ => ?_)).mono (by rw [one_pow, mul_one]) le_rfl
    have hE := pow_ne_zero (m * e) (fourier_monomial_ne_zero X.denominator ξ)
    refine ⟨_, ⟨s, ξ, hd ▸ hξ, _, mul_ne_zero (mul_ne_zero (pow_ne_zero (k * e) c.ne_zero)
      (pow_ne_zero (m * e) d.ne_zero)) (inv_ne_zero hE), rfl⟩, ?_, fun u => ?_⟩
    · simp only [hWitness, ScalarBihomogeneousSystem.abelian_unit_and_product_data, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hE,
        Option.elim, Nat.cast_one]
      ring
    · simp only [hWitness, ScalarBihomogeneousSystem.abelian_unit_and_product_data, Function.comp, Pi.smul_apply, smul_eq_mul, mul_assoc,
        inv_mul_cancel_left₀ hE, Option.elim, map_mul, map_prod, aeval_X, Sum.elim_inl, Sum.elim_inr,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
  · intro s ξ hξ c v h
    rw [hWitness] at h
    exact X.eq_zero_of_product_deriv_proportional (mul_ne_zero hk he) (mul_ne_zero hm he) e s (hr ▸ hξ) h
  · intro s δ hδ
    obtain ⟨K, hK, hPairwise, h⟩ := X.compact (δ / (2 ^ (k * e + m * e) * C ^ (k * e + m * e))) (by positivity)
    rw [hd, hr, hWitness]
    refine ⟨K, hK, hPairwise, fun ξ hξ h0 => ?_, fun ξ hξ hDeltaPos => h s ξ hξ fun c => ?_⟩
    · obtain ⟨⟨a, ha⟩, b, hb⟩ := X.exists_base_ne_zero_and_fibre_ne_zero s (hPairwise hξ)
      exact X.product_coord_ne_zero e (u := (fun _ => a, fun _ => b)) (fun _ => ha) (fun _ => hb) (congrFun h0 _)
    · have h₁ := hDeltaPos.trans (X.norm_product_coord_le_base_factor e hC (rowSchedule s ξ hξ).1 (rowSchedule s ξ hξ).2.1 _ (j c))
      have h₂ := mul_le_mul_of_nonneg_left (X.denominator_pow_le_norm_product_coordinates (k * e) (m * e) e s hξ) hδ.le
      have hE := pow_pos (norm_pos_iff.2 (fourier_monomial_ne_zero X.denominator ξ)) (m * e)
      simp only [j.injective.extend_apply] at h₁
      rw [div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hE
      have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 2 ^ (k * e + m * e) by positivity)
      linarith
  · refine ⟨_, ⟨s₀, pZero, hd ▸ h₀, 1, one_ne_zero, rfl⟩, ?_⟩
    rw [one_smul, hWitness]
    refine X.product_coord_ne_zero e (fun i => ?_) fun _ => hb
    dsimp only
    by_cases h : ∃ c, j c = i
    · obtain ⟨c, rfl⟩ := h
      rw [j.injective.extend_apply]
      exact hc c
    · rw [Function.extend_apply' _ _ _ h]
      exact ha
  · intro s ξ hξ
    rw [hr] at hξ
    rw [hWitness, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (X.denominator_pow_le_norm_product_coordinates (k * e) (m * e) e s hξ) (by positivity))
    simp only [ScalarBihomogeneousSystem.abelian_unit_and_product_data, Option.elim_none, norm_mul, norm_pow]
    rw [mul_comm]
    gcongr
    exact (rowSchedule s ξ hξ).2.2

end HeightConstants
