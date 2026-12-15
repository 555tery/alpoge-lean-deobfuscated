/- Reading edition
For primes p ≥ 1000 away from residue characteristics dividing 6p, derives nonscalar
inertia on p-torsion from positive orders of j or j − 1728 failing the respective
divisibility conditions.
-/

module
public import P.Consequences.I.InertiaAndRamificationIndexPart3
public import P.Consequences.R.RamificationSumOverPrimesAbovePart3
public import P.Consequences.T.TorsionXValuationUnitPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section NumberFieldBounds5

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma projective_order_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder u (x * y) = projectiveVanishingOrder u x + projectiveVanishingOrder u y := by
  simp only [projectiveVanishingOrder, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma projective_order_pow (x : K) (n : ℕ) : projectiveVanishingOrder u (x ^ n) = n * projectiveVanishingOrder u x := by
  simp [projectiveVanishingOrder, WithZero.log_pow]

private lemma vanishing_order_eq_zero_of_valuation_eq_one {x : K} (h : u.valuation K x = 1) : projectiveVanishingOrder u x = 0 := by
  simp [projectiveVanishingOrder, h]

private lemma valuation_eq_one_of_vanishing_order_eq_zero {x : K} (hx : x ≠ 0) (h : projectiveVanishingOrder u x = 0) :
    u.valuation K x = 1 := by
  have hWitness : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [projectiveVanishingOrder] using h
  rw [← WithZero.exp_log hWitness, hl, WithZero.exp_zero]

private lemma valuation_lt_one_of_order_pos3 {x : K} (h : 0 < projectiveVanishingOrder u x) : u.valuation K x < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [projectiveVanishingOrder] at h
  have hWitness : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) < 0 := by simp only [projectiveVanishingOrder] at h; omega
  rwa [WithZero.log_lt_iff_lt_exp hWitness, WithZero.exp_zero] at hl

private lemma valuation_nat_cast_le_one (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

private lemma eq_one_of_mul_eq_one_of_le_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_p_and_1728_of_order_six_p {p : ℕ} [Fact p.Prime] (h : projectiveVanishingOrder u (6 * p : K) = 0) :
    u.valuation K p = 1 ∧ u.valuation K 1728 = 1 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hSixP : u.valuation K (6 * p) = 1 :=
    valuation_eq_one_of_vanishing_order_eq_zero u (mul_ne_zero (by norm_num) hp0) h
  have hValSixLe2 : u.valuation K 6 ≤ 1 := by exact_mod_cast valuation_nat_cast_le_one u 6
  have hTwoLe2 : u.valuation K 2 ≤ 1 := by exact_mod_cast valuation_nat_cast_le_one u 2
  have hValThree : u.valuation K 3 ≤ 1 := by exact_mod_cast valuation_nat_cast_le_one u 3
  rw [map_mul] at hSixP
  have h6 : u.valuation K 6 = 1 := eq_one_of_mul_eq_one_of_le_one hValSixLe2 (valuation_nat_cast_le_one u p) hSixP
  have h2 : u.valuation K 2 = 1 := by
    refine eq_one_of_mul_eq_one_of_le_one hTwoLe2 hValThree ?_
    rw [← map_mul]
    norm_num [h6]
  refine ⟨eq_one_of_mul_eq_one_of_le_one (valuation_nat_cast_le_one u p) hValSixLe2 (by rw [mul_comm]; exact hSixP), ?_⟩
  have : (1728 : K) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, h6, h2]
  simp

private lemma valuation_sub_1728_eq_one_of_order_pos {j : K} (h1728 : u.valuation K 1728 = 1) (hj : 0 < projectiveVanishingOrder u j) :
    u.valuation K (j - 1728) = 1 := by
  rw [Valuation.map_sub_eq_of_lt_right _ (by rw [h1728]; exact valuation_lt_one_of_order_pos3 u hj),
    h1728]

private lemma valuation_j_of_sub_1728_order_pos {j : K} (h1728 : u.valuation K 1728 = 1)
    (hj : 0 < projectiveVanishingOrder u (j - 1728)) : u.valuation K j = 1 := by
  have : j = (j - 1728) + 1728 := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h1728]; exact valuation_lt_one_of_order_pos3 u hj),
    h1728]

private lemma valuation_eq_one_of_pow_eq_one2 {x : K} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    u.valuation K x = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [zero_pow hn] at hx
  have hWitness : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hl : n • WithZero.log (u.valuation K x) = 0 := by
    rw [← WithZero.log_pow, ← map_pow, hx, map_one, WithZero.log_one]
  have hLowerBound : WithZero.log (u.valuation K x) = 0 := by
    simpa [hn] using hl
  rw [← WithZero.exp_log hWitness, hLowerBound, WithZero.exp_zero]

private lemma valuation_root_sub_one_of_unit_p {p : ℕ} (hp : p ≠ 0) {μ : K} (hμ : μ ^ p = 1) (hμ1 : μ ≠ 1)
    (hpu : u.valuation K p = 1) : u.valuation K (μ - 1) = 1 := by
  have hg : ∑ i ∈ Finset.range p, μ ^ i = 0 := by
    have := geom_sum_mul μ p
    rw [hμ, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hμ1)
  have hsum : (p : K) = ∑ i ∈ Finset.range p, (1 - μ ^ i) := by
    rw [Finset.sum_sub_distrib, hg]
    simp
  have hLeOne2 : ∀ i, u.valuation K (∑ j ∈ Finset.range i, μ ^ j) ≤ 1 := fun i =>
    Valuation.map_sum_le _ fun j _ => by rw [map_pow, valuation_eq_one_of_pow_eq_one2 u hp hμ, one_pow]
  have hPointwise : ∀ i ∈ Finset.range p, u.valuation K (1 - μ ^ i) ≤ u.valuation K (μ - 1) := by
    intro i _
    have : 1 - μ ^ i = -((∑ j ∈ Finset.range i, μ ^ j) * (μ - 1)) := by
      rw [geom_sum_mul]; ring
    rw [this, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left' (hLeOne2 i)
  have hControl4 : 1 ≤ u.valuation K (μ - 1) := by
    rw [← hpu, hsum]
    exact Valuation.map_sum_le _ hPointwise
  refine le_antisymm ?_ hControl4
  calc u.valuation K (μ - 1) ≤ max (u.valuation K μ) (u.valuation K 1) := Valuation.map_sub _ _ _
    _ = 1 := by rw [valuation_eq_one_of_pow_eq_one2 u hp hμ, map_one, max_self]

end NumberFieldBounds5


section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma map_base_change_point2 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma exists_matrix_representing_torsion_action {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : CompatibleTorsionBasis F L W p ι ζ) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), RepresentsTorsionAction P.e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ a, ∃ b, P.e b = φ (P.e a) := fun a => by
    refine P.torsionMemRange _ ?_
    rw [← map_nsmul, ← map_nsmul]
    have : p • a = 0 := by
      ext i
      simp
    rw [this, map_zero, map_zero]
  choose g hg using hmem
  let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := P.embed_injective2 (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => P.embed_injective2 (by rw [hg, map_add, map_add, map_add, hg, hg]) }
  refine ⟨LinearMap.toMatrix' (G.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg a).symm

end Torsion

private lemma c4_c6_div_discr_pow_twelve {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = jInv2 W ^ 4 * (jInv2 W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : jInv2 W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [jInv2, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, jInv2]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem exists_nonscalar_inertia_of_j_order
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hWAux4 : frickeRelations) (hScale : wpDifferenceUnits)
    (hTranslate2 : orbitPolynomialIntegral) (hHoms : matrixAgreementRigidity) (hGen4 : jSurjectiveOrbits) (hIndexJ : latticeJEqJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hvSix : projectiveVanishingOrder v (6 * p : F) = 0)
    (hWitness : (0 < projectiveVanishingOrder v (jInv2 W) ∧ ¬ (3 : ℤ) ∣ projectiveVanishingOrder v (jInv2 W)) ∨
      (0 < projectiveVanishingOrder v (jInv2 W - 1728) ∧ ¬ (2 : ℤ) ∣ projectiveVanishingOrder v (jInv2 W - 1728))) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt2 w σ ∧
      RepresentsTorsionAction P.e σ M ∧ ∀ s : ZMod p, M ≠ s • 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hvUnit := (valuation_p_and_1728_of_order_six_p v hvSix).2
  have hOrderWSixP : projectiveVanishingOrder w (6 * p : L) = 0 := by
    have := vanishing_order_algebraMap_eq_mul_ramification hwv (6 * p : F)
    rw [hvSix, mul_zero, map_mul, map_natCast, map_ofNat] at this
    exact this
  obtain ⟨hAux3, hwUnit⟩ := valuation_p_and_1728_of_order_six_p w hOrderWSixP
  have hj0 : 0 ≤ projectiveVanishingOrder v (jInv2 W) := by
    rcases hWitness with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.le
    · rw [vanishing_order_eq_zero_of_valuation_eq_one v (valuation_j_of_sub_1728_order_pos v hvUnit h)]
  obtain ⟨a, -, ha⟩ := exists_torsion_x_valuation_unit hW8 hWBound hWAux4 hScale hTranslate2 hHoms hGen4 hIndexJ hΔ hp
    hζ P hwv hvSix hj0
  obtain ⟨X, hX⟩ : ∃ X : (Fin 2 → ZMod p) → L,
      X = fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 := ⟨_, rfl⟩
  obtain ⟨isAction_right, hjSpec⟩ : ∃ isAction_right : L, isAction_right = algebraMap F L (jInv2 W) := ⟨_, rfl⟩
  have he0 : 0 < relativeRamificationIndex (F := F) w := Ideal.ramificationIdx_pos _ _
  have hY : w.valuation L (X a ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by rw [hX]; exact ha
  have hYNonneg : X a ^ 12 / algebraMap F L W.Δ ^ 2 ≠ 0 := fun h => by
    rw [h, map_zero] at hY
    exact zero_ne_one hY
  set ξ := algebraMap F L (W.c₄ * W.c₆ / W.Δ) * X a with hξ
  have hPowBound8 : ξ ^ 12 = isAction_right ^ 4 * (isAction_right - 1728) ^ 6 * (X a ^ 12 / algebraMap F L W.Δ ^ 2) := by
    rw [hξ, mul_pow, ← map_pow, c4_c6_div_discr_pow_twelve W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, hjSpec]
    ring
  have h12 : isAction_right ≠ 0 → isAction_right - 1728 ≠ 0 →
      12 * projectiveVanishingOrder w ξ = 4 * projectiveVanishingOrder w isAction_right + 6 * projectiveVanishingOrder w (isAction_right - 1728) := fun h0 h1 => by
    have := projective_order_pow w ξ 12
    rw [hPowBound8, projective_order_mul w (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)) hYNonneg,
      projective_order_mul w (pow_ne_zero _ h0) (pow_ne_zero _ h1), projective_order_pow, projective_order_pow,
      vanishing_order_eq_zero_of_valuation_eq_one w hY] at this
    push_cast at this
    linarith
  have hNotDvd2 : ¬ (relativeRamificationIndex (F := F) w : ℤ) ∣ projectiveVanishingOrder w ξ := by
    rintro ⟨k, hk⟩
    have he : (relativeRamificationIndex (F := F) w : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    rcases hWitness with ⟨hpos, h3⟩ | ⟨hpos, h2⟩
    · have hValAux3 : projectiveVanishingOrder w isAction_right = relativeRamificationIndex (F := F) w * projectiveVanishingOrder v (jInv2 W) := by
        rw [hjSpec]; exact vanishing_order_algebraMap_eq_mul_ramification hwv _
      have hjNonneg : 0 < projectiveVanishingOrder w isAction_right := by rw [hValAux3]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := valuation_sub_1728_eq_one_of_order_pos w hwUnit hjNonneg
      have h0 : isAction_right ≠ 0 := by
        rintro rfl
        simp [projectiveVanishingOrder] at hjNonneg
      have h1 : isAction_right - 1728 ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have := h12 h0 h1
      rw [vanishing_order_eq_zero_of_valuation_eq_one w hj1, hValAux3, hk] at this
      refine h3 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
    · have hValAux3 : projectiveVanishingOrder w (isAction_right - 1728) =
          relativeRamificationIndex (F := F) w * projectiveVanishingOrder v (jInv2 W - 1728) := by
        rw [← vanishing_order_algebraMap_eq_mul_ramification hwv, map_sub, map_ofNat, hjSpec]
      have hjNonneg : 0 < projectiveVanishingOrder w (isAction_right - 1728) := by
        rw [hValAux3]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := valuation_j_of_sub_1728_order_pos w hwUnit hjNonneg
      have h0 : isAction_right ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have h1 : isAction_right - 1728 ≠ 0 := by
        intro h
        rw [h] at hjNonneg
        simp [projectiveVanishingOrder] at hjNonneg
      have := h12 h0 h1
      rw [vanishing_order_eq_zero_of_valuation_eq_one w hj1, hValAux3, hk] at this
      refine h2 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
  obtain ⟨σ, hσ, hDist8⟩ := inertia_of_ramification_nondivisibility hwv ξ hNotDvd2
  obtain ⟨M, hM⟩ := exists_matrix_representing_torsion_action P σ
  refine ⟨σ, M, hσ, hM, fun s hs => ?_⟩
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  have hZetaAux11 : w.valuation L ζ = 1 := valuation_eq_one_of_pow_eq_one2 w hp0 hζ1
  have hSigmaZeta2 : σ ζ = ζ := by
    by_contra hNonzero
    have hZeta : ζ ≠ 0 := hζ.ne_zero hp0
    have hμ : (σ ζ * ζ⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hζ1, map_one, inv_one, mul_one]
    have hμ1 : σ ζ * ζ⁻¹ ≠ 1 := fun h => hNonzero (by rwa [mul_inv_eq_one₀ hZeta] at h)
    have hdiff : σ ζ - ζ = ζ * (σ ζ * ζ⁻¹ - 1) := by
      field_simp
    have hlt := hσ ζ hZetaAux11.le
    rw [hdiff, map_mul, hZetaAux11, one_mul, valuation_root_sub_one_of_unit_p w hp0 hμ hμ1 hAux3] at hlt
    exact lt_irrefl _ hlt
  have hDetAux4 : M.det = 1 := by
    have hc := P.cyclotomic σ M hM
    rw [hSigmaZeta2] at hc
    have hVal2 : M.det.val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) (Fact.out : p.Prime).one_lt (by rw [pow_one]; exact hc.symm)
    rw [← ZMod.natCast_zmod_val M.det, hVal2, Nat.cast_one]
  rw [hs, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, sq] at hDetAux4
  have hMEstimate : M.mulVec a = a ∨ M.mulVec a = -a := by
    rcases mul_self_eq_one_iff.1 hDetAux4 with rfl | rfl
    · left
      simp [hs]
    · right
      funext i
      fin_cases i <;> simp [hs]
  apply hDist8
  have hSigmaX2 : σ (X a) = X (M.mulVec a) := by
    rw [hX]
    simp only
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← map_base_change_point2 σ, hM a]
  rw [hξ, map_mul, AlgEquiv.commutes, hSigmaX2]
  rcases hMEstimate with h | h
  · rw [h]
  · rw [h, hX]
    simp


end ArithmeticResults
