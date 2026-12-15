/- Reading edition
Uses integrality of scaled coefficients and the short Weierstrass discriminant to show
that simultaneous invariant divisibility on a minimal model is bounded by the order of 6.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WithZero WeierstrassCurve

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_nat_cast_le_one (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma valuation_short_discr_le_one {a b : F} (ha : v.valuation F a ≤ 1)
    (hb : v.valuation F b ≤ 1) : v.valuation F (-16 * (4 * a ^ 3 + 27 * b ^ 2)) ≤ 1 := by
  have hn (n : ℕ) : (n : F) ∈ (v.valuation F).integer :=
    (Valuation.mem_integer_iff _ _).2 (valuation_nat_cast_le_one v n)
  have hSixteenLe : (16 : F) ∈ (v.valuation F).integer := by exact_mod_cast hn 16
  have h4 : (4 : F) ∈ (v.valuation F).integer := by exact_mod_cast hn 4
  have hPow27 : (27 : F) ∈ (v.valuation F).integer := by exact_mod_cast hn 27
  have ha' : a ∈ (v.valuation F).integer := (Valuation.mem_integer_iff _ _).2 ha
  have hb' : b ∈ (v.valuation F).integer := (Valuation.mem_integer_iff _ _).2 hb
  exact (Valuation.mem_integer_iff _ _).1 <| Subring.mul_mem _ (Subring.neg_mem _ hSixteenLe)
    (Subring.add_mem _ (Subring.mul_mem _ h4 (Subring.pow_mem _ ha' 3))
      (Subring.mul_mem _ hPow27 (Subring.pow_mem _ hb' 2)))

private lemma valuation_nat_mul_div_pow_le_one {ρ c : F} {t : ℕ}
    (hρ : v.valuation F ρ = exp (-(t : ℤ))) {n : ℕ}
    (hc : v.valuation F c ≤ exp (-((n * t : ℕ) : ℤ))) (k : ℕ) :
    v.valuation F (k * c / ρ ^ n) ≤ 1 := by
  rw [div_eq_mul_inv, map_mul, map_mul, map_inv₀, map_pow, hρ, ← exp_nsmul, inv_exp]
  calc v.valuation F k * v.valuation F c * exp (-(n • -(t : ℤ)))
      ≤ 1 * exp (-((n * t : ℕ) : ℤ)) * exp (-(n • -(t : ℤ))) :=
        mul_le_mul' (mul_le_mul' (valuation_nat_cast_le_one v k) hc) le_rfl
    _ = 1 := by rw [one_mul, ← exp_add, exp_eq_one]; push_cast; simp

theorem divAt_six_of_minimal_invariants : LocalMinimalScaleBound := by
  intro F _ _ v W W' hΔ hW' hMin2 t h4 h6
  by_contra htEstimate
  obtain ⟨⟨C, rfl⟩, -⟩ := hW'
  set m := minDiscOrd2 v W
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hPiNeZero : π ≠ 0 := by rintro rfl; simp only [map_zero] at hπ; exact exp_ne_zero hπ.symm
  set ρ := π ^ t with hRhoDef
  have hRhoPos : ρ ≠ 0 := hRhoDef ▸ pow_ne_zero _ hPiNeZero
  have hρ : v.valuation F ρ = exp (-(t : ℤ)) := by
    rw [hRhoDef, map_pow, hπ, ← exp_nsmul]; congr 1; simp
  have hScaleSixty : (6 : F) ≠ 0 := by norm_num
  have hμ : ρ / 6 ≠ 0 := div_ne_zero hRhoPos hScaleSixty
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  obtain ⟨C₀, hC₀⟩ := (C • W).exists_variableChange_isShortNF
  let D : VariableChange F := ⟨Units.mk0 (ρ / 6) hμ * C₀.u⁻¹, 0, 0, 0⟩
  have hu : ((D.u⁻¹ : Fˣ) : F) * ((C₀.u⁻¹ : Fˣ) : F) = 6 / ρ := by
    simp only [D, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0]
    field_simp
  have hS : (D • C₀ • C • W).IsShortNF := by
    constructor <;> simp [D, variableChange_a₁, variableChange_a₂, variableChange_a₃]
  have hcFour : (D • C₀ • C • W).c₄ = (6 / ρ) ^ 4 * (C • W).c₄ := by
    rw [variableChange_c₄, variableChange_c₄, ← mul_assoc, ← mul_pow, hu]
  have hSixAux : (D • C₀ • C • W).c₆ = (6 / ρ) ^ 6 * (C • W).c₆ := by
    rw [variableChange_c₆, variableChange_c₆, ← mul_assoc, ← mul_pow, hu]
  have hDiscrEq : (D • C₀ • C • W).Δ = (6 / ρ) ^ 12 * (C • W).Δ := by
    rw [variableChange_Δ, variableChange_Δ, ← mul_assoc, ← mul_pow, hu]
  have ha4 : (D • C₀ • C • W).a₄ = -(27 * (C • W).c₄ / ρ ^ 4) := by
    have e := (D • C₀ • C • W).c₄_of_isShortNF
    rw [hcFour, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hRhoPos)] at e
    rw [eq_comm, neg_eq_iff_eq_neg, div_eq_iff (pow_ne_zero _ hRhoPos)]
    linear_combination (1 / 48 : F) * e
  have haSix2 : (D • C₀ • C • W).a₆ = -(54 * (C • W).c₆ / ρ ^ 6) := by
    have e := (D • C₀ • C • W).c₆_of_isShortNF
    rw [hSixAux, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hRhoPos)] at e
    rw [eq_comm, neg_eq_iff_eq_neg, div_eq_iff (pow_ne_zero _ hRhoPos)]
    linear_combination (1 / 864 : F) * e
  have hFourth2 : v.valuation F (D • C₀ • C • W).a₄ ≤ 1 := by
    rw [ha4, Valuation.map_neg]
    exact_mod_cast valuation_nat_mul_div_pow_le_one v hρ (n := 4) h4 27
  have hvSix : v.valuation F (D • C₀ • C • W).a₆ ≤ 1 := by
    rw [haSix2, Valuation.map_neg]
    exact_mod_cast valuation_nat_mul_div_pow_le_one v hρ (n := 6) h6 54
  have hImported : IsModelAt2 v W (D • C₀ • C • W) := by
    refine ⟨⟨D * C₀ * C, by rw [mul_smul, mul_smul]⟩, ?_⟩
    simp only [IntegralAt2, DivAt2, CharP.cast_eq_zero, neg_zero, exp_zero]
    exact ⟨by simp, by simp, by simp, hFourth2, hvSix⟩
  have hle (k : ℕ) (hk : ¬ DivAt2 v (D • C₀ • C • W).Δ (k + 1)) : m ≤ k :=
    Nat.sInf_le ⟨_, hImported, hk⟩
  have hint : v.valuation F (D • C₀ • C • W).Δ ≤ 1 := by
    rw [(D • C₀ • C • W).Δ_of_isShortNF]
    exact valuation_short_discr_le_one v hFourth2 hvSix
  have hDeltaAux : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  have hValDelta : v.valuation F (C • W).Δ = exp (log (v.valuation F (C • W).Δ)) :=
    (exp_log ((Valuation.ne_zero_iff _).2 hDeltaAux)).symm
  have hValEq8 : v.valuation F 6 = exp (log (v.valuation F 6)) :=
    (exp_log ((Valuation.ne_zero_iff _).2 hScaleSixty)).symm
  set L := log (v.valuation F (C • W).Δ)
  set e := log (v.valuation F (6 : F))
  have hVal2 : v.valuation F (D • C₀ • C • W).Δ = exp (12 • (e - -(t : ℤ)) + L) := by
    rw [hDiscrEq, map_mul, map_pow, map_div₀, hρ, hValEq8, hValDelta, ← exp_sub, ← exp_nsmul,
      ← exp_add]
  unfold DivAt2 at hMin2 htEstimate hle
  rw [hValDelta, exp_le_exp] at hMin2
  rw [hValEq8, exp_le_exp] at htEstimate
  rw [hVal2, ← exp_zero, exp_le_exp] at hint
  rw [nsmul_eq_mul] at hint
  have h12 : 12 ≤ m := by push_cast at hint; omega
  have := hle (m - 12) (by
    rw [hVal2, exp_le_exp, nsmul_eq_mul]; push_cast [h12]; omega)
  omega

end ArithmeticResults

end
