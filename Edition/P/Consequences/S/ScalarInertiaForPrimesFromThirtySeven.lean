/- Reading edition
Combines modular function results and valuation identities to prove scalar inertia action
on p-torsion for p ≥ 37 when 6p, j and j − 1728 are local units.
-/

module
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart2
public import P.Consequences.T.TorsionCoordinateUnitsFromThirtySeven
public import P.Consequences.R.RamificationSumOverPrimesAbovePart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section NumberFieldBounds5

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma vanishing_order_nonneg_of_val_le_one {x : K} (h : u.valuation K x ≤ 1) :
    0 ≤ projectiveVanishingOrder u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  have hWitness : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hWitness, WithZero.exp_zero]
    exact h
  unfold projectiveVanishingOrder
  omega

private lemma vanishing_order_zero_of_val_one {x : K} (h : u.valuation K x = 1) :
    projectiveVanishingOrder u x = 0 := by
  simp [projectiveVanishingOrder, h]

private lemma val_one_of_vanishing_order_zero {x : K} (hx : x ≠ 0) (h : projectiveVanishingOrder u x = 0) :
    u.valuation K x = 1 := by
  have hWitness : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [projectiveVanishingOrder] using h
  rw [← WithZero.exp_log hWitness, hl, WithZero.exp_zero]

private lemma prime_valuation_nat_cast_le_one (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

end NumberFieldBounds5

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma point_map_x_rep {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma point_map_ne_zero {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) :
    WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · rw [WeierstrassCurve.Affine.Point.map_some]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _

end Torsion

private lemma c4_c6_div_disc_pow_twelve {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = jInv2 W ^ 4 * (jInv2 W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : jInv2 W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [jInv2, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, jInv2]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma valuation_algebra_map_eq_one3 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) {x : F} (hx : v.valuation F x = 1) :
    w.valuation L (algebraMap F L x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact zero_ne_one hx
  refine val_one_of_vanishing_order_zero w ((map_ne_zero _).2 hx0) ?_
  rw [vanishing_order_algebraMap_eq_mul_ramification hwv, vanishing_order_zero_of_val_one v hx, mul_zero]

theorem inertia_action_scalar_of_j_nonexceptional
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hWAux4 : frickeRelations) (hScale : wpDifferenceUnits)
    (hTranslate2 : orbitPolynomialIntegral) (hHoms : matrixAgreementRigidity) (hGen4 : jSurjectiveOrbits) (hIndexJ : latticeJEqJ)
    (hQLower : QExpansionPolynomialInJ) (hQProp : SymmetricFunctionsPolynomialInJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hvSix : projectiveVanishingOrder v (6 * p : F) = 0)
    (hj₁ : v.valuation F (jInv2 W) ≤ 1) (hjZero : ¬ v.valuation F (jInv2 W) < 1)
    (hj₂ : ¬ v.valuation F (jInv2 W - 1728) < 1) {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : IsInertiaAt2 w σ) (hM : RepresentsTorsionAction P.e σ M) :
    ∃ s : ZMod p, M = s • 1 := by
  have hj : 0 ≤ projectiveVanishingOrder v (jInv2 W) := vanishing_order_nonneg_of_val_le_one v hj₁
  have hjNe : v.valuation F (jInv2 W) = 1 := le_antisymm hj₁ (not_lt.1 hjZero)
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    exact_mod_cast prime_valuation_nat_cast_le_one v 1728
  have hvJSub : v.valuation F (jInv2 W - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hj₁ h1728)) (not_lt.1 hj₂)
  obtain ⟨isAction_right, hjSpec⟩ : ∃ isAction_right : L, isAction_right = algebraMap F L (jInv2 W) := ⟨_, rfl⟩
  have hValAux3 : w.valuation L isAction_right = 1 := by rw [hjSpec]; exact valuation_algebra_map_eq_one3 hwv hjNe
  have hwJSub : w.valuation L (isAction_right - 1728) = 1 := by
    rw [hjSpec, ← map_ofNat (algebraMap F L) 1728, ← map_sub]
    exact valuation_algebra_map_eq_one3 hwv hvJSub
  set X : (Fin 2 → ZMod p) → L := fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set C : L := algebraMap F L (W.c₄ * W.c₆ / W.Δ) with hC
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have hCAux15 : C ^ 12 = isAction_right ^ 4 * (isAction_right - 1728) ^ 6 / D := by
    rw [hC, ← map_pow, c4_c6_div_disc_pow_twelve W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, hjSpec]
  have hStd : w.valuation L (C ^ 12) * w.valuation L D = 1 := by
    have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
    rw [← map_mul, hCAux15, div_mul_cancel₀ _ hD0, map_mul, map_pow, map_pow, hValAux3, hwJSub]
    simp
  have hint : ∀ a, a ≠ 0 → w.valuation L (C * X a) ≤ 1 := by
    intro a ha
    have hY := valuation_normalized_torsion_x_le_one hW8 hWBound hWAux4 hScale hTranslate2 hHoms hGen4 hIndexJ hΔ hp hζ P hwv hvSix
      hj a ha
    have h12 : w.valuation L ((C * X a) ^ 12) ≤ 1 := by
      have e : (C * X a) ^ 12 = C ^ 12 * D * (X a ^ 12 / D) := by
        have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
        field_simp
      rw [e, map_mul, map_mul, hStd, one_mul]
      exact hY
    rw [map_pow] at h12
    exact (pow_le_one_iff (by norm_num)).1 h12
  have hSigmaX2 : ∀ a, σ (X a) = X (M.mulVec a) := by
    intro a
    simp only [hX]
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← point_map_x_rep σ, hM a]
  have hApprox2 : ∀ a, a ≠ 0 → w.valuation L (C * X (M.mulVec a) - C * X a) < 1 := by
    intro a ha
    have h := hσ (C * X a) (hint a ha)
    rwa [map_mul, hC, AlgEquiv.commutes, ← hC, hSigmaX2] at h
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w.valuation L (C * X a - C * X b) = 1 := by
    intro a b ha hb hab hab'
    have hU := valuation_normalized_x_difference_eq_one hW8 hWBound hWAux4 hScale hTranslate2 hHoms hGen4 hIndexJ hΔ hp hζ P hwv hvSix
      hj a b ha hb hab hab'
    have e : (C * X a - C * X b) ^ 12 =
        C ^ 12 * D * (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) := by
      have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
      rw [← hD]
      simp only [hX]
      field_simp
      ring
    have h12 : w.valuation L (C * X a - C * X b) ^ 12 = 1 := by
      rw [← map_pow, e, map_mul, map_mul, hStd, one_mul, hU]
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 h12
  have hpPow : ∀ a, M.mulVec a = a ∨ M.mulVec a = -a := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · left
      simp
    have hMEstimate : M.mulVec a ≠ 0 := by
      intro h0
      have h := hM a
      rw [h0, map_zero] at h
      exact point_map_ne_zero σ
        (fun h' => ha (P.embed_injective2 (by rw [h', map_zero]))) h
    by_contra hNonzero
    push Not at hNonzero
    have h1 := hsep _ _ hMEstimate ha hNonzero.1 hNonzero.2
    have h2 := hApprox2 a ha
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hSeventh : 7 ≤ p := by omega
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := hHoms p {1, -1} M 1 hSeventh hμ fun a => by
    rcases hpPow a with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, by simp [hMU]⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨-1, by simp [hMU]⟩

end ArithmeticResults
