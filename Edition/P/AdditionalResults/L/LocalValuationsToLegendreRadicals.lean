/- Reading edition
Relates additive valuations to local absolute values under field extensions and combines
local subgroup estimates with height bounds to control the normalized Legendre radical.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds
import P.AdditionalResults.L.LegendreArithmeticReductionStatements
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings
import P.AdditionalResults.L.LocalEstimatesForLambdaRadicals
import P.AdditionalResults.S.SubgroupPolynomialDescentFromFrames
import P.AdditionalResults.L.LegendrePointFieldEmbedding
import P.AdditionalResults.L.LegendreFrameCoordinateEquivalence
import P.AdditionalResults.L.LegendreValuationSubgroupBound
import P.AdditionalResults.L.LegendreSubgroupProductArithmetic
import P.AdditionalResults.S.SubgroupProductHeightBoundInstance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F.LocalRadicalEstimates

open NumberField IsDedekindDomain

noncomputable section

section FrobeniusCompatibility

variable {E : Type} [Field E] [NumberField E]

open Classical in
def additiveValuation (w : HeightOneSpectrum (𝓞 E)) : AddValuation E (WithTop ℤ) :=
  AddValuation.of
    (fun x => if x = 0 then ⊤ else (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, if_false]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      have hValAddNeZero : w.valuation E (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
      have hle := (w.valuation E).map_add x y
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      rcases le_total (w.valuation E x) (w.valuation E y) with h | h
      · rw [max_eq_right h] at hle
        have := (WithZero.log_le_log hValAddNeZero hvy).mpr hle
        have := min_le_right (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega
      · rw [max_eq_left h] at hle
        have := (WithZero.log_le_log hValAddNeZero hvx).mpr hle
        have := min_le_left (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      simp only [hx, hy, mul_eq_zero, or_self, if_false, map_mul, WithZero.log_mul hvx hvy]
      rw [← WithTop.coe_add]
      congr 1
      ring)

theorem additive_valuation_of_ne_zero (w : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    additiveValuation w x = (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ) := by
  simp [additiveValuation, AddValuation.of_apply, hx]

variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem exists_liesOver (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨Q, hQ, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have hQNeBot : Q ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [hlo.over, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨⟨Q, hQ.isPrime, hQNeBot⟩, hlo⟩

theorem additive_valuation_algebraMap (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] {x : F} (hx : x ≠ 0) :
    additiveValuation w (algebraMap F E x) =
      ((((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℤ) * (-(WithZero.log (v.valuation F x))) : ℤ) :
        WithTop ℤ) := by
  rw [additive_valuation_of_ne_zero w ((map_ne_zero _).mpr hx), ← HeightOneSpectrum.valuation_liesOver E v w,
    WithZero.log_pow]
  congr 1
  simp

theorem ramification_index_pos2 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] : 0 < v.asIdeal.ramificationIdx' w.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)

end FrobeniusCompatibility

end

end CyclicIsogenyBounds.F.LocalRadicalEstimates

namespace CyclicIsogenyBounds.F.LocalRadicalEstimates

open CyclicIsogenyBounds CyclicIsogenyBounds.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem adic_abs_eq_norm_pow_log {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : Core.adicAbs2 v x =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((WithZero.log (v.valuation F x) : ℤ) : ℝ) := by
  have hValXNeZero : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv F v) x = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ hValXNeZero]
  have : (WithZero.unzero hValXNeZero).toAdd = WithZero.log (v.valuation F x) := by
    revert hValXNeZero
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this, Real.rpow_intCast]
  push_cast
  rfl

theorem exists_small_subgroup_value (hCore13 : CyclicIsogenyBounds.C.ValuativeCertificate) (hCAux10 : CyclicIsogenyBounds.C.subgroupProductInSubfield) (hCOrder : CyclicIsogenyBounds.C.subgroupProductValuation) (hValuation3 : V.SubgroupProductHeightBound) (hVAux10 : CyclicIsogenyBounds.F.SubgroupDataMapCompatibility)
    {F L Target9 : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [DecidableEq L] [Field Target9] [CharZero Target9] [DecidableEq Target9] (φ : L →+* Target9) (ψ : F →+* Target9)
    (hψ : ∀ x, φ (algebraMap F L x) = ψ x)
    (lam3 : F) (h0 : lam3 ≠ 0) (h1 : lam3 ≠ 1) (lL : L) (hAlgMap4 : algebraMap F L lam3 = lL)
    (N : ℕ) (hN : 0 < N)
    (torsionPoint3 : (legendreCurveAt lL).toAffine.Point) (hOrder11 : addOrderOf torsionPoint3 = N)
    (m : (legendreCurveAt lL).toAffine.Point →+ (legendreCurveAt (φ lL)).toAffine.Point)
    (hm : Function.Injective m)
    (hms : ∀ (x y : L) (h : (legendreCurveAt lL).toAffine.Nonsingular x y),
        ∃ h' : (legendreCurveAt (φ lL)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h')
    (hCoeffs3 : ∀ n, n ∣ N → ∀ i, ∃ c : F, ψ c =
      (subgroupXProduct (φ lL) (AddSubgroup.zmultiples ((N / n) • m torsionPoint3))).coeff i)
    (v : HeightOneSpectrum (𝓞 F)) (hValTwoN2 : v.valuation F (2 * (N : F)) = 1)
    (hValLt7 : v.valuation F lam3 < 1) :
    ∃ α, α ∣ N ∧ ∃ γ : F, γ ≠ 0 ∧
      ψ γ = V.indicatorWeight (φ lL) (AddSubgroup.zmultiples ((N / α) • m torsionPoint3)) ∧
      Core.adicAbs2 v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
      affineHeight2 γ ≤ 2 * affineHeight2 lam3 + 20 * Real.log (2 * N) := by
  have hAlgMapInj : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  have hlLNeZero : lL ≠ 0 := by rw [← hAlgMap4]; exact (_root_.map_ne_zero _).mpr h0
  have hlLNeOne : lL ≠ 1 := fun h => h1 (hAlgMapInj (by rw [hAlgMap4, h, map_one]))
  set cyclicSubgroup := AddSubgroup.zmultiples torsionPoint3 with hDepth8
  have hCardC2 : Nat.card cyclicSubgroup = N := by rw [hDepth8, Nat.card_zmultiples, hOrder11]
  have : Finite cyclicSubgroup := Nat.finite_of_card_ne_zero (by omega)
  have hOrderC : legendreSubgroupCard lL cyclicSubgroup = N := hCardC2
  have hMapC2 : cyclicSubgroup.map m = AddSubgroup.zmultiples (m torsionPoint3) := by
    rw [hDepth8, AddMonoidHom.map_zmultiples]
  have hOrderImage : addOrderOf (m torsionPoint3) = N := by rw [addOrderOf_injective m hm torsionPoint3, hOrder11]
  set K0 : Subfield L := (algebraMap F L).fieldRange with hK0
  have hDescend2 : ∀ c : L, (∃ f : F, ψ f = φ c) → c ∈ K0 := by
    rintro c ⟨f, hf⟩
    refine ⟨f, φ.injective ?_⟩
    rw [hψ, hf]
  have hCoeffMem8 : ∀ i, (subgroupXProduct lL cyclicSubgroup).coeff i ∈ K0 := by
    intro i
    apply hDescend2
    obtain ⟨c, hc⟩ := hCoeffs3 N dvd_rfl i
    refine ⟨c, ?_⟩
    rw [hc, Nat.div_self hN, one_smul, ← hMapC2, (hVAux10 L Target9 φ lL m hms cyclicSubgroup).2.2.1,
      Polynomial.coeff_map]
  obtain ⟨w, hw⟩ := exists_liesOver (E := L) v
  set e := v.asIdeal.ramificationIdx' w.asIdeal with he
  have hePos : 0 < e := ramification_index_pos2 v w
  have hValSlopeNeZero : v.valuation F lam3 ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hLogValNeg : WithZero.log (v.valuation F lam3) < 0 := by
    have := (WithZero.log_lt_log hValSlopeNeZero one_ne_zero).mpr hValLt7
    simpa using this
  set o : ℕ := (-(WithZero.log (v.valuation F lam3))).toNat with ho
  have hOrderEqNegLog : ((o : ℕ) : ℤ) = -(WithZero.log (v.valuation F lam3)) := by
    rw [ho, Int.toNat_of_nonneg (by omega)]
  have hoPos : 0 < o := by omega
  have hwl : additiveValuation w lL = ((((e * o : ℕ)) : ℤ) : WithTop ℤ) := by
    rw [← hAlgMap4, additive_valuation_algebraMap v w h0]
    congr 1
    push_cast
    rw [hOrderEqNegLog]
  have hAbsTwoN : additiveValuation w (2 * (legendreSubgroupCard lL cyclicSubgroup : L)) = 0 := by
    have h2 : (2 * (legendreSubgroupCard lL cyclicSubgroup : L)) = algebraMap F L (2 * (N : F)) := by
      rw [hOrderC, map_mul, map_natCast, map_ofNat]
    have hTwoMulNNeZero : (2 * (N : F)) ≠ 0 := by
      have : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      exact mul_ne_zero two_ne_zero this
    rw [h2, additive_valuation_algebraMap v w hTwoMulNNeZero, hValTwoN2]
    simp
  have hValMultiple : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, additiveValuation w x = (((e : ℤ) * k : ℤ) : WithTop ℤ) := by
    rintro x ⟨f, rfl⟩ hx
    have hf : f ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact ⟨_, additive_valuation_algebraMap v w hf⟩
  obtain ⟨C0, hCSub, he0, hineq⟩ := hCore13 L (additiveValuation w) lL hlLNeZero hlLNeOne cyclicSubgroup K0 e (e * o) hAbsTwoN hwl
    (Nat.mul_pos hePos hoPos) ⟨lam3, hAlgMap4⟩ hCoeffMem8 hValMultiple
  have hCZeroLe : C0 ≤ cyclicSubgroup := fun T hT => ((hCSub T).mp hT).1
  have : Finite C0 := Finite.of_injective _ (AddSubgroup.inclusion_injective hCZeroLe)
  set α := Nat.card C0 with hα
  have hAlphaPos : 0 < α := Nat.card_pos
  have hAlphaN : α ∣ N := hCardC2 ▸ AddSubgroup.card_dvd_of_le hCZeroLe
  have hNUpper : N ≤ 4 * o * α ^ 2 := by
    rw [hOrderC] at hineq
    have : N * e ≤ (4 * o * α ^ 2) * e := by
      calc N * e ≤ 4 * (e * o) * α ^ 2 := hineq
        _ = (4 * o * α ^ 2) * e := by ring
    exact Nat.le_of_mul_le_mul_right this hePos
  have hMapCZero : C0.map m = AddSubgroup.zmultiples ((N / α) • m torsionPoint3) := by
    have hle : C0.map m ≤ AddSubgroup.zmultiples (m torsionPoint3) := hMapC2 ▸ AddSubgroup.map_mono hCZeroLe
    have := subgroup_eq_zmultiples_index_smul (m torsionPoint3) N hOrderImage hN (C0.map m) hle
    rwa [AddSubgroup.card_map_of_injective hm] at this
  have hMapCZeroAux := hVAux10 L Target9 φ lL m hms C0
  have hCZeroCoeff : ∀ i, (subgroupXProduct lL C0).coeff i ∈ K0 := by
    intro i
    apply hDescend2
    obtain ⟨c, hc⟩ := hCoeffs3 α hAlphaN i
    refine ⟨c, ?_⟩
    rw [hc, ← hMapCZero, hMapCZeroAux.2.2.1, Polynomial.coeff_map]
  obtain ⟨γ, hγ⟩ := hCAux10 L lL hlLNeZero hlLNeOne C0 he0 K0 ⟨lam3, hAlgMap4⟩ hCZeroCoeff
  have hCZeroOrderBound := hCOrder L (additiveValuation w) lL hlLNeZero hlLNeOne C0 (by
    intro T hT
    rcases ((hCSub T).mp hT.1).2 with h | h
    · exact absurd h hT.2
    · exact h)
  rw [hwl] at hCZeroOrderBound
  have hGammaNe10 : γ ≠ 0 := by
    intro h
    rw [← hγ, h, map_zero, AddValuation.map_zero] at hCZeroOrderBound
    exact WithTop.top_ne_coe (by rw [hCZeroOrderBound]; rfl)
  rw [← hγ, additive_valuation_algebraMap v w hGammaNe10] at hCZeroOrderBound
  have hOrderAlpha : legendreSubgroupCard lL C0 = α := rfl
  rw [hOrderAlpha, ← WithTop.coe_nsmul, WithTop.coe_inj] at hCZeroOrderBound
  have hNegLogGamma : -(WithZero.log (v.valuation F γ)) = (α * o : ℕ) := by
    have h3 : (e : ℤ) * (-(WithZero.log (v.valuation F γ))) = (e : ℤ) * ((α * o : ℕ) : ℤ) := by
      rw [hCZeroOrderBound]; push_cast; ring
    exact mul_left_cancel₀ (by exact_mod_cast hePos.ne') h3
  refine ⟨α, hAlphaN, γ, hGammaNe10, ?_, ?_, ?_⟩
  · rw [← hψ, hγ, ← hMapCZeroAux.2.2.2, hMapCZero]
  · rw [adic_abs_eq_norm_pow_log v hGammaNe10]
    have hOneLeAbsNorm : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    apply Real.rpow_le_rpow_of_exponent_le hOneLeAbsNorm
    have hLogGammaReal : ((WithZero.log (v.valuation F γ) : ℤ) : ℝ) = -((α * o : ℕ) : ℝ) := by
      have : WithZero.log (v.valuation F γ) = -((α * o : ℕ) : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [hLogGammaReal, neg_le_neg_iff]
    have hsq : Real.sqrt N ≤ 2 * ((α * o : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (N : ℝ) ≤ 4 * o * α ^ 2 := by exact_mod_cast hNUpper
      have hOneLeOrder : (1 : ℝ) ≤ o := by exact_mod_cast hoPos
      push_cast
      nlinarith
    linarith
  · have hh := hValuation3 L lL hlLNeZero hlLNeOne C0 he0
    have hlh : affineHeight2 lL = affineHeight2 lam3 := by rw [← hAlgMap4]; exact CyclicIsogenyBounds.G.affine_height_map F L _ lam3
    rw [← hγ, CyclicIsogenyBounds.G.affine_height_map F L (algebraMap F L), hlh] at hh
    refine le_trans hh ?_
    have hα1 : (1 : ℝ) ≤ α := by exact_mod_cast hAlphaPos
    have hAlphaLeN : (α : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN hAlphaN
    have : Real.log (2 * (legendreSubgroupCard lL C0 : ℝ)) ≤ Real.log (2 * N) := by
      rw [hOrderAlpha]; exact Real.log_le_log (by positivity) (by linarith)
    linarith

end

end CyclicIsogenyBounds.F.LocalRadicalEstimates

namespace CyclicIsogenyBounds.F.LocalRadicalEstimates

open CyclicIsogenyBounds CyclicIsogenyBounds.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem frame_lambda_ne_zero {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 0 := by
  have hFrameDiffNeZero : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  exact div_ne_zero hFrameDiffNeZero (root_one_sub_zero_ne_zero fr)

theorem frame_lambda_ne_one {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 1 := by
  intro h
  have h1 := root_one_sub_zero_ne_zero fr
  have h2 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem valuation_eq_one_of_adic_abs {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.adicAbs2 v x = 1) : v.valuation F x = 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  apply hs.injective
  rw [map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x = 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem valuation_lt_one_of_adic_abs {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.adicAbs2 v x < 1) : v.valuation F x < 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [← hs.lt_iff_lt, map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x < 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem exists_small_value_for_frame (localInput7 : CyclicIsogenyBounds.F.AuxiliaryGaloisFieldProperties) (hCOne : CyclicIsogenyBounds.C.PointMapInjective) (hCCompat : CyclicIsogenyBounds.C.frameModelAdditiveBijection) (hReduction18 : SubgroupPolynomialDescent)
    (hCore13 : CyclicIsogenyBounds.C.ValuativeCertificate) (hCAux10 : CyclicIsogenyBounds.C.subgroupProductInSubfield) (hCOrder : CyclicIsogenyBounds.C.subgroupProductValuation) (hValuation3 : V.SubgroupProductHeightBound) (hVAux10 : CyclicIsogenyBounds.F.SubgroupDataMapCompatibility)
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : CoordinateFamily W) (hS : AdmissibleSetup W N T) (fr : Frame W) (fr' : Frame W)
    (hFrameMem3 : fr' ∈ ({fr, fr.swapFirstTwo, fr.swapLastTwo} : Set (Frame W)))
    (v : HeightOneSpectrum (𝓞 (PrimeFieldClosure2 W))) (hAbsTwoN : Core.adicAbs2 v (2 * (N : PrimeFieldClosure2 W)) = 1)
    (hAbsLt : Core.adicAbs2 v fr'.lambdaInSplittingField < 1) :
    ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α) ∈ PrimeFieldClosure2 W,
      V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α) ≠ 0 ∧
      Core.adicAbs2 v (⟨V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α), hγ⟩ : PrimeFieldClosure2 W) ≤
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
        affineHeight2 (V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α)) ≤ 2 * affineHeight2 fr'.lam + 20 * Real.log (2 * N) := by
  obtain ⟨hNF, _, hsub, hfr⟩ := localInput7 K W N T hS fr
  obtain ⟨hl, torsionPoint3, hPointOrder, hx, hy⟩ := hfr fr' hFrameMem3
  let _ : NumberField (HasCompatibleGaloisLift fr T) := hNF
  let ι : PrimeFieldClosure2 W →+* HasCompatibleGaloisLift fr T :=
    (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)).codRestrict (HasCompatibleGaloisLift fr T) (fun x => hsub x x.2)
  let _ : Algebra (PrimeFieldClosure2 W) (HasCompatibleGaloisLift fr T) := ι.toAlgebra
  let φ : HasCompatibleGaloisLift fr T →+* AlgebraicClosure K := algebraMap (HasCompatibleGaloisLift fr T) (AlgebraicClosure K)
  let ψ : PrimeFieldClosure2 W →+* AlgebraicClosure K := algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)
  have hψ : ∀ x, φ (algebraMap (PrimeFieldClosure2 W) (HasCompatibleGaloisLift fr T) x) = ψ x := fun x => by
    rw [RingHom.algebraMap_toAlgebra]; exact IntermediateField.algebraMap_apply (HasCompatibleGaloisLift fr T) (ι x)
  have hN : 0 < N := hS.1
  have hPointMapAdd : ∀ P Q : CoordinateFamily W, fr'.point2 (P + Q) = fr'.point2 P + fr'.point2 Q := (hCCompat K W fr').2.1
  let pointHom : CoordinateFamily W →+ (legendreCurveAt fr'.lam).toAffine.Point := AddMonoidHom.mk' fr'.point2 hPointMapAdd
  have hPointMapInj : Function.Injective fr'.point2 := (hCCompat K W fr').2.2.1
  have hOrderEq9 : addOrderOf (fr'.point2 T) = N := by
    have := addOrderOf_injective pointHom hPointMapInj T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := hCOne (HasCompatibleGaloisLift fr T) (AlgebraicClosure K) φ ⟨fr'.lam, hl⟩
  have hImageEqModelPoint : m torsionPoint3 = fr'.point2 T := by
    have hOrderImage : addOrderOf (m torsionPoint3) = N := by rw [addOrderOf_injective m hm torsionPoint3, hPointOrder]
    revert hx hy hOrderImage
    rcases torsionPoint3 with _ | ⟨x, y, hxy⟩
    · intro _ _ hOrderImage
      change addOrderOf (m 0) = N at hOrderImage
      change m 0 = fr'.point2 T
      rw [map_zero] at hOrderImage ⊢
      have hN1 : N = 1 := by rw [← hOrderImage, addOrderOf_zero]
      rw [hN1] at hOrderEq9
      exact (AddMonoid.addOrderOf_eq_one_iff.mp hOrderEq9).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy hOrderEq9
      rcases fr'.point2 T with _ | ⟨x', y', hxy'⟩
      · intro hOrderEq9 _ _
        exfalso
        change addOrderOf (0 : (legendreCurveAt fr'.lam).toAffine.Point) = N at hOrderEq9
        rw [addOrderOf_zero] at hOrderEq9
        rw [← hOrderEq9] at hPointOrder
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp hPointOrder)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  have hSubgroupEqMultiples : ∀ n, fr'.natSmulCancels N T n = AddSubgroup.zmultiples ((N / n) • m torsionPoint3) := by
    intro n
    rw [hImageEqModelPoint]
    show AddSubgroup.zmultiples (fr'.point2 ((N / n) • T)) = _
    rw [show fr'.point2 ((N / n) • T) = pointHom ((N / n) • T) from rfl, map_nsmul]
    rfl
  have hCoeffs3 : ∀ n, n ∣ N → ∀ i, ∃ c : PrimeFieldClosure2 W, ψ c =
      (subgroupXProduct (φ ⟨fr'.lam, hl⟩) (AddSubgroup.zmultiples ((N / n) • m torsionPoint3))).coeff i := by
    intro n hn i
    have := hReduction18 K W N T hS fr' n hn i
    rw [hSubgroupEqMultiples n] at this
    exact ⟨⟨_, this⟩, rfl⟩
  have hAlgMap4 : algebraMap (PrimeFieldClosure2 W) (HasCompatibleGaloisLift fr T) fr'.lambdaInSplittingField = ⟨fr'.lam, hl⟩ := Subtype.ext rfl
  have h0 : fr'.lambdaInSplittingField ≠ 0 := fun h => frame_lambda_ne_zero fr' (congrArg Subtype.val h)
  have h1 : fr'.lambdaInSplittingField ≠ 1 := fun h => frame_lambda_ne_one fr' (congrArg Subtype.val h)
  obtain ⟨α, hAlphaN, γ, hGammaNe10, hGammaSpec6, habs, hh⟩ := exists_small_subgroup_value hCore13 hCAux10 hCOrder hValuation3 hVAux10 φ ψ hψ
    fr'.lambdaInSplittingField h0 h1 ⟨fr'.lam, hl⟩ hAlgMap4 N hN torsionPoint3 hPointOrder m hm hms hCoeffs3 v
    (valuation_eq_one_of_adic_abs v hAbsTwoN) (valuation_lt_one_of_adic_abs v hAbsLt)
  have hValueEqPsiGamma : V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α) = ψ γ := by rw [hSubgroupEqMultiples α, hGammaSpec6]; rfl
  have hmem : V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α) ∈ PrimeFieldClosure2 W := by rw [hValueEqPsiGamma]; exact γ.2
  refine ⟨α, hAlphaN, hmem, ?_, ?_, ?_⟩
  · rw [hValueEqPsiGamma]; exact (_root_.map_ne_zero ψ).mpr hGammaNe10
  · have : (⟨V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α), hmem⟩ : PrimeFieldClosure2 W) = γ := Subtype.ext hValueEqPsiGamma
    rw [this]; exact habs
  · rw [hValueEqPsiGamma, CyclicIsogenyBounds.G.affine_height_map (PrimeFieldClosure2 W) (AlgebraicClosure K) ψ, ← affine_height_splitting_lambda]
    exact hh

end

end CyclicIsogenyBounds.F.LocalRadicalEstimates

namespace CyclicIsogenyBounds.F

open CyclicIsogenyBounds NumberField IsDedekindDomain

theorem local_small_value_of_galois_and_map (localInput7 : AuxiliaryGaloisFieldProperties) (hVAux10 : SubgroupDataMapCompatibility) : LocalSmallSubgroupValue := by
  intro K _ _ W _ N T hS fr fr' hFrameMem3 v h2 hl
  obtain ⟨α, hAlphaN, hγ, hGammaNe10, habs, hh⟩ := LocalRadicalEstimates.exists_small_value_for_frame localInput7 CyclicIsogenyBounds.C.exists_injective_legendre_point_map CyclicIsogenyBounds.C.frame_model_additive_bijection
    CyclicIsogenyBounds.F.subgroup_polynomial_descent CyclicIsogenyBounds.C.valuative_certificate2 CyclicIsogenyBounds.C.subgroup_product_mem_subfield CyclicIsogenyBounds.C.subgroup_product_val_of_unit_x CyclicIsogenyBounds.V.subgroup_product_height_bound_proof hVAux10
    K W N T hS fr fr' hFrameMem3 v h2 hl
  exact ⟨α, hAlphaN, hGammaNe10, hγ, habs, hh⟩

theorem radical_bound_of_local_estimates : RadicalBoundFromLocalEstimates := by
  intro hAlphaExists _ _ _ _ _ _ _
  refine LocalRadicalEstimates.lambda_radical_of_local_sum_bound (LocalRadicalEstimates.local_sum_bound_of_divisor_witness ?_)
  intro K _ _ W _ N T hS fr v h2 hl
  obtain ⟨α, hAlphaN, hGammaNe10, hγ, habs, hh⟩ := hAlphaExists K W N T hS fr fr (Set.mem_insert _ _) v h2 hl
  exact ⟨α, hAlphaN, hγ, hGammaNe10, habs, hh⟩

theorem radical_bound_of_galois_and_map (localInput7 : AuxiliaryGaloisFieldProperties) (hVAux10 : SubgroupDataMapCompatibility) : LambdaRadicalBound :=
  LocalRadicalEstimates.lambda_radical_of_local_sum_bound (LocalRadicalEstimates.local_sum_bound_of_divisor_witness (fun K _ _ W _ N T hS fr v h2 hl =>
    LocalRadicalEstimates.exists_small_value_for_frame localInput7 CyclicIsogenyBounds.C.exists_injective_legendre_point_map CyclicIsogenyBounds.C.frame_model_additive_bijection CyclicIsogenyBounds.F.subgroup_polynomial_descent
      CyclicIsogenyBounds.C.valuative_certificate2 CyclicIsogenyBounds.C.subgroup_product_mem_subfield CyclicIsogenyBounds.C.subgroup_product_val_of_unit_x CyclicIsogenyBounds.V.subgroup_product_height_bound_proof hVAux10
      K W N T hS fr fr (Set.mem_insert _ _) v h2 hl))

end CyclicIsogenyBounds.F
