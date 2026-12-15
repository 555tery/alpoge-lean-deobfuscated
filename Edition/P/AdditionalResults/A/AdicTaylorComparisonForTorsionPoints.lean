/- Reading edition
Combines localized torsion coordinates and derivations with a filtration of valuation
ideals to establish the stated adic comparison for nearby torsion points.
-/

import Mathlib
import P.AdditionalResults.L.LocalLegendreTorsionDefinitions
import P.AdditionalResults.S.ShiftedXTranslationSumFormulas
import P.AdditionalResults.T.TaylorHomomorphismsFromDerivations
import P.AdditionalResults.U.UniqueExtensionOfDerivations
import P.AdditionalResults.L.LocalTorsionResultsFromUnitBounds
import P.AdditionalResults.T.TaylorExpansionOfIsogenyParameters

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.AdicTaylorComparison

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem finsum_nonzero_zmultiples_eq_sum {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain] {M : Type} [AddCommMonoid M]
    (l : SampleDomain) (T : (legendreCurveAt l).toAffine.Point) (N : ℕ) (hN : addOrderOf T = N) (hN1 : 0 < N)
    (G : (legendreCurveAt l).toAffine.Point → M) :
    ∑ᶠ S ∈ nonzeroSubgroupPoints l (AddSubgroup.zmultiples T), G S = ∑ i ∈ Finset.Ioo 0 N, G (i • T) := by
  have hT : IsOfFinAddOrder T := by rw [← addOrderOf_pos_iff]; omega
  rw [← finsum_mem_coe_finset]
  symm
  apply finsum_mem_eq_of_bijOn (fun i : ℕ => i • T)
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi
      refine ⟨AddSubgroup.nsmul_mem_zmultiples T i, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro h0
      have := addOrderOf_le_of_nsmul_eq_zero hi.1 h0
      omega
    · intro i hi j hj hij
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
      exact nsmul_injOn_Iio_addOrderOf (by simp only [Set.mem_Iio]; omega)
        (by simp only [Set.mem_Iio]; omega) hij
    · rintro S ⟨hS, hS0⟩
      rw [SetLike.mem_coe, hT.mem_zmultiples_iff_mem_range_addOrderOf] at hS
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      simp only [Finset.mem_range] at hi
      refine ⟨Nat.pos_of_ne_zero fun h0 => hS0 ?_, by omega⟩
      simp [h0]
  · intro i _; rfl

theorem map_ringInverse_of_isUnit {A E : Type} [CommRing A] [Field E] (α : A →+* E) {u : A} (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  obtain ⟨U, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, U.inv_mul, map_one])

theorem legendreCubic_derivative_eval {R : Type} [CommRing R] (l u : R) :
    (derivative (cubicFactor l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [cubicFactor, derivative_mul, derivative_X, derivative_sub, derivative_C, derivative_one,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero]
  ring

theorem legendreCubic_eval {R : Type} [CommRing R] (l u : R) : (cubicFactor l).eval u = u * (u - 1) * (u - l) := by
  simp [cubicFactor]

section EllipticTorsion

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 theta_mem_projective_cone : L} {hx : x1 ∈ O} {hy : theta_mem_projective_cone ∈ O}

theorem map_localParameters_of_pointX {E : Type} [Field E] [CharZero E] [DecidableEq E]
    (α : LevelVector O x1 theta_mem_projective_cone hx hy →+* E) (N : ℕ) (hN1 : 0 < N)
    (hu2 : IsUnit (2 : LevelVector O x1 theta_mem_projective_cone hx hy)) (hu3 : IsUnit (3 : LevelVector O x1 theta_mem_projective_cone hx hy))
    (hNUnit3 : IsUnit (N : LevelVector O x1 theta_mem_projective_cone hx hy))
    (hul : IsUnit (lA2 O x1 theta_mem_projective_cone hx hy)) (hUnitLaSubOne : IsUnit (lA2 O x1 theta_mem_projective_cone hx hy - 1))
    (x y : E) (h : (legendreCurveAt (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular x y)
    (hOrderEq10 : addOrderOf (Point.some x y h) = N)
    (hX : ∀ i, 0 < i → i < N → pointX2 (i • Point.some x y h) = α (multipleCoords O x1 theta_mem_projective_cone hx hy i).1)
    (i : Fin 5) :
    α (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) =
      legendreFiveTuple (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) i := by
  have hCardEq20 : legendreSubgroupCard (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = N := by rw [legendreSubgroupCard, Nat.card_zmultiples, hOrderEq10]
  have hsx : subgroupXSum (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, α (multipleCoords O x1 theta_mem_projective_cone hx hy j).1 := by
    rw [subgroupXSum, finsum_nonzero_zmultiples_eq_sum _ _ N hOrderEq10 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2]
  have hFirstSum : subgroupDerivativeSum (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (3 * α (multipleCoords O x1 theta_mem_projective_cone hx hy j).1 ^ 2 -
      2 * (1 + α (lA2 O x1 theta_mem_projective_cone hx hy)) * α (multipleCoords O x1 theta_mem_projective_cone hx hy j).1 + α (lA2 O x1 theta_mem_projective_cone hx hy)) := by
    rw [subgroupDerivativeSum, finsum_nonzero_zmultiples_eq_sum _ _ N hOrderEq10 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2, CyclicIsogenyBounds.V.ShiftedXTranslationSums.eval_derivative_legendre]
  have hSecondSum : subgroupCubicMoment (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (2 * (α (multipleCoords O x1 theta_mem_projective_cone hx hy j).1 *
      (α (multipleCoords O x1 theta_mem_projective_cone hx hy j).1 - 1) * (α (multipleCoords O x1 theta_mem_projective_cone hx hy j).1 - α (lA2 O x1 theta_mem_projective_cone hx hy))) +
      α (multipleCoords O x1 theta_mem_projective_cone hx hy j).1 * (3 * α (multipleCoords O x1 theta_mem_projective_cone hx hy j).1 ^ 2 -
      2 * (1 + α (lA2 O x1 theta_mem_projective_cone hx hy)) * α (multipleCoords O x1 theta_mem_projective_cone hx hy j).1 + α (lA2 O x1 theta_mem_projective_cone hx hy))) := by
    rw [subgroupCubicMoment, finsum_nonzero_zmultiples_eq_sum _ _ N hOrderEq10 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj
      rw [hX j hj.1 hj.2, CyclicIsogenyBounds.V.ShiftedXTranslationSums.eval_derivative_legendre, CyclicIsogenyBounds.V.ShiftedXTranslationSums.eval_legendre]
  have hTwentySevenUnit : IsUnit (27 : LevelVector O x1 theta_mem_projective_cone hx hy) := by
    have := hu3.pow 3; norm_num at this; exact this
  have hNineNSqUnit : IsUnit (9 * (N : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 2) := by
    have := (hu3.pow 2).mul (hNUnit3.pow 2)
    rwa [show (3 : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 2 = 9 by norm_num] at this
  have e2 : α 2 = 2 := map_ofNat α 2
  have hAlphaThree : α 3 = 3 := map_ofNat α 3
  have hAlphaFour : α 4 = 4 := map_ofNat α 4
  have hAlphaFive : α 5 = 5 := map_ofNat α 5
  have hAlphaSeven : α 7 = 7 := map_ofNat α 7
  have hAlphaNine : α 9 = 9 := map_ofNat α 9
  have hAlphaTwentySeven : α 27 = 27 := map_ofNat α 27
  have h2n : IsUnit (2 * (N : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 3) := hu2.mul (hNUnit3.pow 3)
  have hll : IsUnit (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1)) := (hu2.mul hul).mul hUnitLaSubOne
  fin_cases i <;>
    simp [localIsogenyParameters, legendreFiveTuple, P, p, Q, R, a, legendreA2Coeff, hsx, hFirstSum, hSecondSum, hCardEq20, legendreDerivativeAt, legendreCubic_derivative_eval, legendreCubic_eval,
      map_ringInverse_of_isUnit α hu3, map_ringInverse_of_isUnit α hNUnit3, map_ringInverse_of_isUnit α hTwentySevenUnit, map_ringInverse_of_isUnit α hNineNSqUnit, map_ringInverse_of_isUnit α h2n,
      map_ringInverse_of_isUnit α hll, div_eq_mul_inv, e2, hAlphaThree, hAlphaFour, hAlphaFive, hAlphaSeven, hAlphaNine, hAlphaTwentySeven]

end EllipticTorsion


section Val

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

abbrev Seed : ValuationSubring F := (w.valuation F).valuationSubring

theorem adicAbs_eq_one_iff_valuation (x : F) : Core.adicAbs2 w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.adicAbs2, NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w))

theorem adicAbs_lt_one_iff_valuation (x : F) : Core.adicAbs2 w x < 1 ↔ w.valuation F x < 1 := by
  rw [Core.adicAbs2, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_lt_coe]
  exact WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem adicAbs_le_one_iff (x : F) : Core.adicAbs2 w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.adicAbs2, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem subring_valuation_one_iff_adicAbs (x : F) : (Seed w).valuation x = 1 ↔ Core.adicAbs2 w x = 1 := by
  rw [adicAbs_eq_one_iff_valuation, ((w.valuation F).isEquiv_valuation_valuationSubring).eq_one_iff_eq_one]

theorem isUnit_of_adicAbs_eq_one (u : Seed w) (h : Core.adicAbs2 w (u : F) = 1) : IsUnit u :=
  (ValuationSubring.valuation_eq_one_iff _ u).2 ((subring_valuation_one_iff_adicAbs w _).2 h)

theorem adicAbs_left_eq_one_of_mul {a b : F} (h : Core.adicAbs2 w (a * b) = 1) (ha : Core.adicAbs2 w a ≤ 1)
    (hb : Core.adicAbs2 w b ≤ 1) : Core.adicAbs2 w a = 1 := by
  simp only [Core.adicAbs2, map_mul] at h ha hb ⊢
  have h0 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg a
  have h1 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg b
  nlinarith

def valuationIdeal (i : ℕ) : Ideal (Seed w) where
  carrier := {a | w.valuation F (a : F) ≤ WithZero.exp (-(i : ℤ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact le_trans (Valuation.map_add _ _ _) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [show ((c * a : Seed w) : F) = (c : F) * a from rfl, map_mul]
    exact le_trans (mul_le_of_le_one_left' c.2) ha

theorem mem_valuationIdeal_one_of_maximal {a : Seed w} (ha : a ∈ IsLocalRing.maximalIdeal (Seed w)) : a ∈ valuationIdeal w 1 := by
  have h := (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 ha
  show w.valuation F (a : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ))
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, Nat.cast_one, neg_add_cancel, WithZero.exp_zero]

theorem mul_mem_valuationIdeal_succ {i : ℕ} (hi : 1 ≤ i) {a b : Seed w} (ha : a ∈ valuationIdeal w i) (hb : b ∈ valuationIdeal w i) :
    a * b ∈ valuationIdeal w (i + 1) := by
  show w.valuation F ((a * b : Seed w) : F) ≤ _
  rw [show ((a * b : Seed w) : F) = (a : F) * b from rfl, map_mul]
  refine le_trans (mul_le_mul' ha hb) ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  push_cast; omega

theorem exists_valuationIdeal_le_span_pow (t : Seed w) (ht : (t : F) ≠ 0) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a ∈ valuationIdeal w n, a ∈ Ideal.span {t ^ k} := by
  have hWitness : w.valuation F (t : F) ≠ 0 := by simpa using ht
  refine ⟨(-((k : ℤ) * WithZero.log (w.valuation F (t : F)))).toNat + 1, by omega, fun a ha => ?_⟩
  have ha' : w.valuation F (a : F) ≤ w.valuation F ((t : F) ^ k) := by
    refine le_trans ha ?_
    rw [map_pow, ← WithZero.exp_log hWitness, ← WithZero.exp_nsmul, WithZero.exp_log hWitness,
      WithZero.exp_le_exp, nsmul_eq_mul]
    have := Int.self_le_toNat (-((k : ℤ) * WithZero.log (w.valuation F (t : F))))
    omega
  have htPowNe : ((t : F) ^ k) ≠ 0 := pow_ne_zero _ ht
  have hmem : (a : F) / (t : F) ^ k ∈ Seed w := by
    show w.valuation F _ ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 (by simpa using htPowNe))).2 ha'
  refine (Ideal.mem_span_singleton').2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  show (a : F) / (t : F) ^ k * ((t ^ k : Seed w) : F) = a
  rw [show ((t ^ k : Seed w) : F) = (t : F) ^ k from rfl]
  field_simp

end Val

section Ring

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 theta_mem_projective_cone : L} {hx : x1 ∈ O} {hy : theta_mem_projective_cone ∈ O}

theorem localEval_algebraMap (p : MvPolynomial (Fin 2) O) :
    ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (algebraMap _ _ p) = evalPoint3 O x1 theta_mem_projective_cone hx hy p :=
  IsLocalization.lift_eq _ _

theorem algebraMap_eq_map_C (c : O) : algebraMap O (LevelVector O x1 theta_mem_projective_cone hx hy) c =
    algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) (MvPolynomial.C c) := rfl

theorem localEval_base (c : O) : ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (algebraMap O _ c) = c := by
  rw [algebraMap_eq_map_C, localEval_algebraMap]; simp [evalPoint3]

theorem isUnit_of_localEval_isUnit (b : LevelVector O x1 theta_mem_projective_cone hx hy) (hb : IsUnit (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy b)) : IsUnit b := by
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl b
  have hs : IsUnit (algebraMap _ (LevelVector O x1 theta_mem_projective_cone hx hy) (s : MvPolynomial (Fin 2) O)) :=
    IsLocalization.map_units _ s
  have hp : p ∈ (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl := by
    intro hmem
    have hu : IsUnit (evalPoint3 O x1 theta_mem_projective_cone hx hy p) := by
      rw [← localEval_algebraMap, ← hps, map_mul]; exact hb.mul (hs.map _)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (RingHom.mem_ker.1 hmem)
  have hpu := IsLocalization.map_units (LevelVector O x1 theta_mem_projective_cone hx hy) (⟨p, hp⟩ : (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl)
  exact isUnit_of_mul_isUnit_left (show IsUnit (b * _) by rw [hps]; exact hpu)

theorem localization_induction (Q : LevelVector O x1 theta_mem_projective_cone hx hy → Prop) (hC : ∀ c : O, Q (algebraMap O _ c))
    (hX : Q (xA2 O x1 theta_mem_projective_cone hx hy)) (hY : Q (localY O x1 theta_mem_projective_cone hx hy))
    (logHeight_add_le_add : ∀ a b, Q a → Q b → Q (a + b)) (hmul : ∀ a b, Q a → Q b → Q (a * b))
    (hUnitCancel : ∀ a s, IsUnit s → Q s → Q (a * s) → Q a) (b : LevelVector O x1 theta_mem_projective_cone hx hy) : Q b := by
  have hp : ∀ p : MvPolynomial (Fin 2) O, Q (algebraMap _ (LevelVector O x1 theta_mem_projective_cone hx hy) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [← algebraMap_eq_map_C]; exact hC c
    | add p q hp hq => rw [map_add]; exact logHeight_add_le_add _ _ hp hq
    | mul_X p n hp =>
      rw [map_mul]; refine hmul _ _ hp ?_
      fin_cases n
      · exact hX
      · exact hY
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl b
  exact hUnitCancel b _ (IsLocalization.map_units _ s) (hp _) (by rw [hps]; exact hp p)

theorem deriv_ringInverse_eq_zero {A : Type} [CommRing A] (d : Derivation ℤ A A) {u : A} (hu : IsUnit u)
    (hd : d u = 0) : d (Ring.inverse u) = 0 := by
  have h1 : d (u * Ring.inverse u) = 0 := by
    rw [Ring.mul_inverse_cancel u hu, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at h1
  exact hu.mul_right_eq_zero.1 h1

theorem exists_power_series_correction {S : Type} [CommRing S] (gammaMatrix embed12 : LevelVector O x1 theta_mem_projective_cone hx hy →+* S) (J J' : Ideal S)
    (hMulMem18 : ∀ a b, a ∈ J → b ∈ J → a * b ∈ J') (hδ : ∀ b, gammaMatrix b - embed12 b ∈ J)
    (hO : ∀ c : O, gammaMatrix (algebraMap O _ c) = embed12 (algebraMap O _ c))
    (d1 d2 : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy))
    (hOneLeBound : KillsBaseRing (O := O) d1) (hD2Kills : KillsBaseRing (O := O) d2)
    (h1x : d1 (xA2 O x1 theta_mem_projective_cone hx hy) = 2 * localY O x1 theta_mem_projective_cone hx hy)
    (hD1Y : d1 (localY O x1 theta_mem_projective_cone hx hy) = legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy))
    (hD2X : d2 (xA2 O x1 theta_mem_projective_cone hx hy) = 0) (hTwoYUnit : d2 (localY O x1 theta_mem_projective_cone hx hy) = 1)
    (hy2 : IsUnit (2 * localY O x1 theta_mem_projective_cone hx hy)) (l hh : LevelVector O x1 theta_mem_projective_cone hx hy) (hl : gammaMatrix l = embed12 l)
    (h1l : d1 l = 0) (hUnit16 : IsUnit (d2 l)) (hGammaEq10 : gammaMatrix hh = embed12 hh) (hD1Bound : IsUnit (d1 hh)) :
    ∀ b, gammaMatrix b - embed12 b ∈ J' := by
  obtain ⟨u, hu⟩ : ∃ u, u = embed12 (Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy)) *
      (gammaMatrix (xA2 O x1 theta_mem_projective_cone hx hy) - embed12 (xA2 O x1 theta_mem_projective_cone hx hy)) := ⟨_, rfl⟩
  obtain ⟨v, hWitness⟩ : ∃ v, v = (gammaMatrix (localY O x1 theta_mem_projective_cone hx hy) - embed12 (localY O x1 theta_mem_projective_cone hx hy)) -
      embed12 (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy)) * u := ⟨_, rfl⟩
  have hE : ∀ b, gammaMatrix b - embed12 b - embed12 (d1 b) * u - embed12 (d2 b) * v ∈ J' := by
    refine localization_induction _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; rw [hO c, hOneLeBound c, hD2Kills c]; simp
    · have h2 : embed12 (2 * localY O x1 theta_mem_projective_cone hx hy) * embed12 (Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hy2, map_one]
      have e : gammaMatrix (xA2 O x1 theta_mem_projective_cone hx hy) - embed12 (xA2 O x1 theta_mem_projective_cone hx hy) - embed12 (d1 (xA2 O x1 theta_mem_projective_cone hx hy)) * u -
          embed12 (d2 (xA2 O x1 theta_mem_projective_cone hx hy)) * v = 0 := by
        rw [h1x, hD2X, map_zero, hu]
        linear_combination (-(gammaMatrix (xA2 O x1 theta_mem_projective_cone hx hy) - embed12 (xA2 O x1 theta_mem_projective_cone hx hy))) * h2
      rw [e]; exact J'.zero_mem
    · have e : gammaMatrix (localY O x1 theta_mem_projective_cone hx hy) - embed12 (localY O x1 theta_mem_projective_cone hx hy) - embed12 (d1 (localY O x1 theta_mem_projective_cone hx hy)) * u -
          embed12 (d2 (localY O x1 theta_mem_projective_cone hx hy)) * v = 0 := by
        rw [hD1Y, hTwoYUnit, map_one, hWitness]; ring
      rw [e]; exact J'.zero_mem
    · intro a b ha hb
      have e : gammaMatrix (a + b) - embed12 (a + b) - embed12 (d1 (a + b)) * u - embed12 (d2 (a + b)) * v =
          (gammaMatrix a - embed12 a - embed12 (d1 a) * u - embed12 (d2 a) * v) +
            (gammaMatrix b - embed12 b - embed12 (d1 b) * u - embed12 (d2 b) * v) := by
        simp only [map_add]; ring
      rw [e]; exact J'.add_mem ha hb
    · intro a b ha hb
      have e : gammaMatrix (a * b) - embed12 (a * b) - embed12 (d1 (a * b)) * u - embed12 (d2 (a * b)) * v =
          embed12 a * (gammaMatrix b - embed12 b - embed12 (d1 b) * u - embed12 (d2 b) * v) +
            embed12 b * (gammaMatrix a - embed12 a - embed12 (d1 a) * u - embed12 (d2 a) * v) +
            (gammaMatrix a - embed12 a) * (gammaMatrix b - embed12 b) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [e]
      exact J'.add_mem (J'.add_mem (J'.mul_mem_left _ hb) (J'.mul_mem_left _ ha))
        (hMulMem18 _ _ (hδ a) (hδ b))
    · intro a s hs hsProp hSubMem5
      have e : embed12 s * (gammaMatrix a - embed12 a - embed12 (d1 a) * u - embed12 (d2 a) * v) =
          (gammaMatrix (a * s) - embed12 (a * s) - embed12 (d1 (a * s)) * u - embed12 (d2 (a * s)) * v) -
            embed12 a * (gammaMatrix s - embed12 s - embed12 (d1 s) * u - embed12 (d2 s) * v) -
            (gammaMatrix a - embed12 a) * (gammaMatrix s - embed12 s) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [← Ideal.unit_mul_mem_iff_mem _ (hs.map embed12), e]
      exact J'.sub_mem (J'.sub_mem hSubMem5 (J'.mul_mem_left _ hsProp)) (hMulMem18 _ _ (hδ a) (hδ s))
  have hvMem : v ∈ J' := by
    have h := hE l
    rw [hl, h1l, map_zero, sub_self, zero_mul, sub_zero, zero_sub, neg_mem_iff] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (hUnit16.map embed12)).1 h
  have huMem : u ∈ J' := by
    have h := hE hh
    rw [hGammaEq10, sub_self, zero_sub] at h
    have e : embed12 (d1 hh) * u = -(-(embed12 (d1 hh) * u) - embed12 (d2 hh) * v) - embed12 (d2 hh) * v := by ring
    refine (Ideal.unit_mul_mem_iff_mem _ (hD1Bound.map embed12)).1 ?_
    rw [e]; exact J'.sub_mem (J'.neg_mem h) (J'.mul_mem_left _ hvMem)
  intro b
  have e : gammaMatrix b - embed12 b = (gammaMatrix b - embed12 b - embed12 (d1 b) * u - embed12 (d2 b) * v) + embed12 (d1 b) * u +
      embed12 (d2 b) * v := by ring
  rw [e]; exact J'.add_mem (J'.add_mem (hE b) (J'.mul_mem_left _ huMem)) (J'.mul_mem_left _ hvMem)

end Ring

section Sums

theorem taylor_sum_of_deriv_zero {A O : Type} [CommRing A] [CommRing O] (derivA2 : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : derivA2 b = 0) :
    ∑ j ∈ Finset.range (k + 1), α ((⇑derivA2)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) = α b := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, hb, CyclicIsogenyBounds.G.Iterate3.iterate_zero3, map_zero, zero_mul, zero_mul]]
  simp

theorem taylor_sum_of_deriv_one {A O : Type} [CommRing A] [CommRing O] (derivA2 : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : derivA2 b = 1) :
    ∑ j ∈ Finset.range (k + 2), α ((⇑derivA2)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) =
      α b + t := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hb,
      Derivation.map_one_eq_zero, CyclicIsogenyBounds.G.Iterate3.iterate_zero3, map_zero, zero_mul, zero_mul]]
  simp [hb]
  ring

theorem point_congr {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {x y x' y' : E}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (ex : x = x') (hY8 : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst ex; subst hY8; rfl

end Sums

section CongruentMod

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem adic_taylor_comparison {x1 theta_mem_projective_cone : F} {hx : x1 ∈ Seed w} {hy : theta_mem_projective_cone ∈ Seed w} (N k : ℕ) (hkBound5 : 1 ≤ k)
    (β : LevelVector (Seed w) x1 theta_mem_projective_cone hx hy →+* Seed w)
    (derivA2 d1 redMap : Derivation ℤ (LevelVector (Seed w) x1 theta_mem_projective_cone hx hy) (LevelVector (Seed w) x1 theta_mem_projective_cone hx hy))
    (tVal2 : Seed w) (hPos12 : (tVal2 : F) ≠ 0) (htm : tVal2 ∈ IsLocalRing.maximalIdeal (Seed w))
    (hTDef4 : tVal2 = β (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) - ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy (lA2 (Seed w) x1 theta_mem_projective_cone hx hy))
    (ψ : LevelVector (Seed w) x1 theta_mem_projective_cone hx hy →+* Seed w ⧸ Ideal.span {tVal2 ^ k})
    (hψ : ∀ b, ψ b = Ideal.Quotient.mk _ (∑ j ∈ Finset.range k,
      ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy ((⇑derivA2)^[j] b) * tVal2 ^ j * Ring.inverse (j.factorial : Seed w)))
    (hBetaResidue : ∀ b, β b - ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy b ∈ IsLocalRing.maximalIdeal (Seed w))
    (hBetaAlgebraMap : ∀ c : Seed w, β (algebraMap (Seed w) _ c) = c) (hBetaTorsion : β (hhMem (Seed w) x1 theta_mem_projective_cone hx hy N) = 0)
    (hWeightKills : KillsBaseRing (O := Seed w) derivA2) (hWeightOne3 : derivA2 (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) = 1)
    (hErrorBound11 : derivA2 (hhMem (Seed w) x1 theta_mem_projective_cone hx hy N) = 0)
    (hAckZero : ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy (hhMem (Seed w) x1 theta_mem_projective_cone hx hy N) = 0)
    (hOneLeBound : KillsBaseRing (O := Seed w) d1) (h1x : d1 (xA2 (Seed w) x1 theta_mem_projective_cone hx hy) = 2 * localY (Seed w) x1 theta_mem_projective_cone hx hy)
    (hD1Y : d1 (localY (Seed w) x1 theta_mem_projective_cone hx hy) = legendreDerivativeAt (Seed w) x1 theta_mem_projective_cone hx hy (xA2 (Seed w) x1 theta_mem_projective_cone hx hy))
    (h1l : d1 (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) = 0) (hD1Bound : IsUnit (d1 (hhMem (Seed w) x1 theta_mem_projective_cone hx hy N)))
    (hYConst2 : KillsBaseRing (O := Seed w) redMap) (hYAtX : redMap (xA2 (Seed w) x1 theta_mem_projective_cone hx hy) = 0)
    (hYAtY : redMap (localY (Seed w) x1 theta_mem_projective_cone hx hy) = 1) (hUnit16 : IsUnit (redMap (lA2 (Seed w) x1 theta_mem_projective_cone hx hy)))
    (hy2 : IsUnit (2 * localY (Seed w) x1 theta_mem_projective_cone hx hy)) (b : LevelVector (Seed w) x1 theta_mem_projective_cone hx hy) :
    β b - ∑ j ∈ Finset.range k, ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy ((⇑derivA2)^[j] b) * tVal2 ^ j *
      Ring.inverse (j.factorial : Seed w) ∈ Ideal.span {tVal2 ^ k} := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbase : ∀ b, (Ideal.Quotient.mk (Ideal.span {tVal2 ^ (k' + 1)})).comp β b - ψ b ∈ (valuationIdeal w 1).map (Ideal.Quotient.mk (Ideal.span {tVal2 ^ (k' + 1)})) := by
    intro b
    rw [RingHom.comp_apply, hψ, ← map_sub]
    apply Ideal.mem_map_of_mem
    apply mem_valuationIdeal_one_of_maximal
    rw [Finset.sum_range_succ']
    have hs : ∑ j ∈ Finset.range k', ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy ((⇑derivA2)^[j + 1] b) * tVal2 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : Seed w) ∈ IsLocalRing.maximalIdeal (Seed w) :=
      Ideal.sum_mem _ fun j _ => by
        rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ htm))
    have e : β b - (∑ j ∈ Finset.range k', ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy ((⇑derivA2)^[j + 1] b) * tVal2 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : Seed w) + ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy ((⇑derivA2)^[0] b) * tVal2 ^ 0 *
        Ring.inverse ((0 : ℕ).factorial : Seed w)) = (β b - ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy b) -
        ∑ j ∈ Finset.range k', ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy ((⇑derivA2)^[j + 1] b) * tVal2 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : Seed w) := by
      simp; ring
    rw [e]; exact Ideal.sub_mem _ (hBetaResidue b) hs
  have hApprox : ∀ i, 1 ≤ i → ∀ b, (Ideal.Quotient.mk (Ideal.span {tVal2 ^ (k' + 1)})).comp β b - ψ b ∈
      (valuationIdeal w i).map (Ideal.Quotient.mk (Ideal.span {tVal2 ^ (k' + 1)})) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hbase
    | succ i hi ih =>
      refine exists_power_series_correction ((Ideal.Quotient.mk (Ideal.span {tVal2 ^ (k' + 1)})).comp β) ψ _ _ ?_ ih ?_ d1 redMap hOneLeBound hYConst2 h1x hD1Y hYAtX hYAtY
        hy2 (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) (hhMem (Seed w) x1 theta_mem_projective_cone hx hy N) ?_ h1l hUnit16 ?_ hD1Bound
      · intro a c ha hc
        obtain ⟨a', ha', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
        obtain ⟨c', hc', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc
        rw [← map_mul]; exact Ideal.mem_map_of_mem _ (mul_mem_valuationIdeal_succ w hi ha' hc')
      · intro c
        rw [RingHom.comp_apply, hBetaAlgebraMap, hψ, taylor_sum_of_deriv_zero _ _ _ _ _ (hWeightKills c), localEval_base]
      · rw [RingHom.comp_apply, hψ]
        refine Ideal.Quotient.eq.2 ?_
        rcases k' with _ | k''
        · simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, pow_zero,
            Nat.factorial_zero, Nat.cast_one, Ring.inverse_one, mul_one, ← hTDef4]
          exact Ideal.subset_span (by simp)
        · rw [taylor_sum_of_deriv_one _ _ _ _ _ hWeightOne3, show β (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) - (ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) + tVal2) = 0 by rw [hTDef4]; ring]
          exact Ideal.zero_mem _
      · rw [RingHom.comp_apply, hψ, hBetaTorsion, taylor_sum_of_deriv_zero _ _ _ _ _ hErrorBound11, hAckZero]
  obtain ⟨n, hn1, hn⟩ := exists_valuationIdeal_le_span_pow w tVal2 hPos12 (k' + 1)
  obtain ⟨a, ha, hae⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hApprox n hn1 b)
  have h0 : (Ideal.Quotient.mk (Ideal.span {tVal2 ^ (k' + 1)})) (β b) - ψ b = 0 := by
    rw [← RingHom.comp_apply (Ideal.Quotient.mk (Ideal.span {tVal2 ^ (k' + 1)})) β, ← hae]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hn a ha)
  rw [hψ, ← map_sub] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end CongruentMod

end

end CyclicIsogenyBounds.L.AdicTaylorComparison

namespace CyclicIsogenyBounds.L

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.L.AdicTaylorComparison NumberField IsDedekindDomain

theorem adic_comparison_of_local_results (hStmtA : LocalTorsionCoordinates) (hStmtB : TorsionRelationDerivation) (hGramAux : TorsionParameterTaylorExpansion) : GramDeterminantBounds := by
  intro F _ _ _ w N k relativeMass x1 theta_mem_projective_cone l' xImg yImg h h' hPowerBound hOrderEq10 hCardEq20 hValZero hPowBound hwk hWlPos hNondeg13 hLEq
    hKey15 hdx hdy hNonzero
  have hle : ∀ n : ℕ, Core.adicAbs2 w (n : F) ≤ 1 := fun n =>
    NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n
  have hNormTwoLe : Core.adicAbs2 w 2 ≤ 1 := by
    have := hle 2; rwa [Nat.cast_ofNat] at this
  have h2 : Core.adicAbs2 w 2 = 1 := adicAbs_left_eq_one_of_mul w hValZero hNormTwoLe (hle N)
  have hN1 : Core.adicAbs2 w (N : F) = 1 := adicAbs_left_eq_one_of_mul w (by rwa [mul_comm] at hValZero) (hle N) hNormTwoLe
  have hCond : HasGoodValuation (Seed w) relativeMass N := ⟨(subring_valuation_one_iff_adicAbs w _).2 hValZero, (subring_valuation_one_iff_adicAbs w _).2 hPowBound,
    (subring_valuation_one_iff_adicAbs w _).2 hWlPos, (subring_valuation_one_iff_adicAbs w _).2 hNondeg13⟩
  obtain ⟨hx, hy, -, -, hy2, -, hxx, hyy, hmul⟩ := hStmtA F relativeMass x1 theta_mem_projective_cone h N (Seed w) hPowerBound hOrderEq10 hCond
  obtain ⟨d1, hOneLeBound, h1x, hD1Y, h1l, -, hAckZero, -, hD1Bound⟩ :=
    hStmtB F relativeMass x1 theta_mem_projective_cone h N (Seed w) hPowerBound hOrderEq10 hCond hx hy
  obtain ⟨⟨derivA2, hWeightKills, hWeightOne3, hErrorBound11⟩, hΦ⟩ := hGramAux F relativeMass x1 theta_mem_projective_cone h N (Seed w) hPowerBound hOrderEq10 hCond hx hy
  obtain ⟨-, -, -, -, -, hPhiLast⟩ := hΦ derivA2 hWeightKills hWeightOne3 hErrorBound11
  have hc : ∀ (i : Fin 5) (j : ℕ),
      ((ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy ((⇑derivA2)^[j] (localIsogenyParameters (Seed w) x1 theta_mem_projective_cone hx hy N i)) : Seed w) : F) =
        MvPolynomial.aeval (legendreFiveTuple relativeMass (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) := by
    intro i j
    have e := congrArg (PowerSeries.coeff j) (hPhiLast i)
    simp only [CyclicIsogenyBounds.G.derivationTaylorSeries, PowerSeries.coeff_mk, RingHom.comp_apply] at e
    exact smul_right_injective F (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))) e
  have hDxMem : xImg - x1 ∈ Seed w := le_of_lt ((adicAbs_lt_one_iff_valuation w _).1 hdx)
  have hDyMem : yImg - theta_mem_projective_cone ∈ Seed w := le_of_lt ((adicAbs_lt_one_iff_valuation w _).1 hdy)
  have hx' : xImg ∈ Seed w := by simpa using (Seed w).add_mem _ _ hx hDxMem
  have hy' : yImg ∈ Seed w := by simpa using (Seed w).add_mem _ _ hy hDyMem
  have hDxMaxIdeal : (⟨xImg, hx'⟩ : Seed w) - ⟨x1, hx⟩ ∈ IsLocalRing.maximalIdeal (Seed w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((adicAbs_lt_one_iff_valuation w _).1 hdx)
  have hDyMaxIdeal : (⟨yImg, hy'⟩ : Seed w) - ⟨theta_mem_projective_cone, hy⟩ ∈ IsLocalRing.maximalIdeal (Seed w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((adicAbs_lt_one_iff_valuation w _).1 hdy)
  have hres : (IsLocalRing.residue (Seed w)).comp (evalPoint3 (Seed w) xImg yImg hx' hy') =
      (IsLocalRing.residue (Seed w)).comp (evalPoint3 (Seed w) x1 theta_mem_projective_cone hx hy) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [evalPoint3]) (fun i => ?_)
    fin_cases i
    · simp only [RingHom.comp_apply, evalPoint3, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 hDxMaxIdeal
    · simp only [RingHom.comp_apply, evalPoint3, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 hDyMaxIdeal
  obtain ⟨β, hβ⟩ : ∃ β : LevelVector (Seed w) x1 theta_mem_projective_cone hx hy →+* Seed w,
      ∀ p, β (algebraMap _ _ p) = evalPoint3 (Seed w) xImg yImg hx' hy' p :=
    ⟨IsLocalization.lift (M := (tensorCoordinate2 (Seed w) x1 theta_mem_projective_cone hx hy).primeCompl)
      (g := evalPoint3 (Seed w) xImg yImg hx' hy') fun u =>
        (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 (by
          exact (RingHom.congr_fun hres u).symm.trans h0)),
     fun p => IsLocalization.lift_eq _ _⟩
  have hBetaAlgebraMap : ∀ c : Seed w, β (algebraMap (Seed w) _ c) = c := fun c => by
    rw [algebraMap_eq_map_C, hβ]; simp [evalPoint3]
  have hBetaX : β (xA2 (Seed w) x1 theta_mem_projective_cone hx hy) = ⟨xImg, hx'⟩ := by rw [xA2, hβ]; simp [evalPoint3]
  have hBetaY : β (localY (Seed w) x1 theta_mem_projective_cone hx hy) = ⟨yImg, hy'⟩ := by rw [localY, hβ]; simp [evalPoint3]
  have hBetaResidue : ∀ b, β b - ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy b ∈ IsLocalRing.maximalIdeal (Seed w) := by
    have e : (IsLocalRing.residue (Seed w)).comp β =
        (IsLocalRing.residue (Seed w)).comp (ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy) := by
      refine IsLocalization.ringHom_ext (tensorCoordinate2 (Seed w) x1 theta_mem_projective_cone hx hy).primeCompl (RingHom.ext fun p => ?_)
      simp only [RingHom.comp_apply, hβ, localEval_algebraMap]
      exact RingHom.congr_fun hres p
    intro b; exact Ideal.Quotient.eq.1 (RingHom.congr_fun e b)
  obtain ⟨α, hα⟩ : ∃ α : LevelVector (Seed w) x1 theta_mem_projective_cone hx hy →+* F, α = (algebraMap (Seed w) F).comp β :=
    ⟨_, rfl⟩
  have hAlphaBeta : ∀ b, α b = (β b : F) := fun b => by rw [hα]; rfl
  have hαx : α (xA2 (Seed w) x1 theta_mem_projective_cone hx hy) = xImg := by rw [hAlphaBeta, hBetaX]
  have hAlphaY : α (localY (Seed w) x1 theta_mem_projective_cone hx hy) = yImg := by rw [hAlphaBeta, hBetaY]
  have hxx' : xImg * (xImg - 1) ≠ 0 := by
    have := (hxx.map α).ne_zero
    rwa [map_mul, map_sub, map_one, hαx] at this
  have hAlphaL : α (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) = l' := by
    have e : α (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) = xImg - yImg ^ 2 * (xImg * (xImg - 1))⁻¹ := by
      rw [lA2, map_sub, map_mul, map_pow, map_ringInverse_of_isUnit α hxx, map_mul, map_sub, map_one, hαx, hAlphaY]
    have heq := h'.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [legendreCurveAt, legendreA2Coeff] at heq
    have hCurveEq : yImg ^ 2 = xImg * (xImg - 1) * (xImg - l') := by linear_combination heq
    rw [e, hCurveEq, mul_comm (xImg * (xImg - 1)) (xImg - l'), mul_assoc, mul_inv_cancel₀ hxx', mul_one]
    ring
  subst hAlphaL
  have hMultNonsing : ∀ i, 0 < i → i < N → ∃ hi : (legendreCurveAt (α (lA2 (Seed w) x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular
      (α (multipleCoords (Seed w) x1 theta_mem_projective_cone hx hy i).1) (α (multipleCoords (Seed w) x1 theta_mem_projective_cone hx hy i).2),
      Point.some _ _ hi = i • Point.some xImg yImg h' := by
    intro i hiBound3 hiSecond
    obtain ⟨h1, hi, e⟩ := hmul F α i hiBound3 hiSecond
    exact ⟨hi, by rw [e, point_congr h1 h' hαx hAlphaY]⟩
  have hMultEq : ∀ i, 0 < i → i < N →
      pointX2 (i • Point.some xImg yImg h') = α (multipleCoords (Seed w) x1 theta_mem_projective_cone hx hy i).1 := by
    intro i hiBound3 hiSecond; obtain ⟨hi, e⟩ := hMultNonsing i hiBound3 hiSecond; rw [← e]; rfl
  have hUnitCrit : ∀ b : LevelVector (Seed w) x1 theta_mem_projective_cone hx hy,
      Core.adicAbs2 w (algebraMap (Seed w) F (ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy b)) = 1 → IsUnit b :=
    fun b hb => isUnit_of_localEval_isUnit b (isUnit_of_adicAbs_eq_one w _ hb)
  have hu2 : IsUnit (2 : LevelVector (Seed w) x1 theta_mem_projective_cone hx hy) :=
    hUnitCrit _ (by rw [map_ofNat, map_ofNat]; exact h2)
  have hu3 : IsUnit (3 : LevelVector (Seed w) x1 theta_mem_projective_cone hx hy) :=
    hUnitCrit _ (by rw [map_ofNat, map_ofNat]; exact hPowBound)
  have hNUnit3 : IsUnit (N : LevelVector (Seed w) x1 theta_mem_projective_cone hx hy) :=
    hUnitCrit _ (by rw [map_natCast, map_natCast]; exact hN1)
  have hul : IsUnit (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) :=
    hUnitCrit _ (by rw [ValuationSubring.algebraMap_apply, hyy]; exact hWlPos)
  have hUnitLaSubOne : IsUnit (lA2 (Seed w) x1 theta_mem_projective_cone hx hy - 1) := hUnitCrit _ (by
    rw [map_sub, map_one, map_sub, map_one, ValuationSubring.algebraMap_apply, hyy]
    have e := (NumberField.HeightOneSpectrum.adicAbv F w).map_sub (1 : F) relativeMass
    show NumberField.HeightOneSpectrum.adicAbv F w (relativeMass - 1) = 1
    rw [← e]; exact hNondeg13)
  have hReduced6 := map_localParameters_of_pointX α N (by omega) hu2 hu3 hNUnit3 hul hUnitLaSubOne xImg yImg h' hCardEq20 hMultEq
  have hAlphaNZero : α (hhMem (Seed w) x1 theta_mem_projective_cone hx hy N) = 0 := by
    obtain ⟨hi, e⟩ := hMultNonsing (N - 1) (by omega) (by omega)
    have hneg : (N - 1) • Point.some xImg yImg h' = -Point.some xImg yImg h' := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega), ← hCardEq20, addOrderOf_nsmul_eq_zero]
    rw [hneg, Point.neg_some] at e
    have ex := (Point.some.inj e).1
    rw [hhMem, map_sub, ex, hαx, sub_self]
  have hBetaTorsion : β (hhMem (Seed w) x1 theta_mem_projective_cone hx hy N) = 0 := Subtype.ext (by rw [← hAlphaBeta, hAlphaNZero]; rfl)
  obtain ⟨tVal2, hTDef4⟩ : ∃ tVal2 : Seed w, tVal2 = β (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) -
      ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) := ⟨_, rfl⟩
  have htF : (tVal2 : F) = α (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) - relativeMass := by rw [hTDef4, ← hyy, hAlphaBeta]; rfl
  have htm : tVal2 ∈ IsLocalRing.maximalIdeal (Seed w) := hTDef4 ▸ hBetaResidue _
  have hPos12 : (tVal2 : F) ≠ 0 := by rw [htF]; exact sub_ne_zero.2 hNonzero
  have hk : IsUnit (k.factorial : Seed w) := isUnit_of_adicAbs_eq_one w _ (by
    rw [show ((k.factorial : Seed w) : F) = (k.factorial : F) from
      map_natCast (algebraMap (Seed w) F) _]; exact hwk)
  obtain ⟨ψ, hψ⟩ := CyclicIsogenyBounds.G.exists_truncated_taylor_hom (LevelVector (Seed w) x1 theta_mem_projective_cone hx hy) (Seed w) derivA2 (ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy)
    tVal2 k hk
  obtain ⟨redMap, hdy, -⟩ := CyclicIsogenyBounds.G.unique_derivation_localization ℤ (MvPolynomial (Fin 2) (Seed w)) (LevelVector (Seed w) x1 theta_mem_projective_cone hx hy)
    (tensorCoordinate2 (Seed w) x1 theta_mem_projective_cone hx hy).primeCompl ((MvPolynomial.pderiv 1).restrictScalars ℤ)
  have hYAtX : redMap (xA2 (Seed w) x1 theta_mem_projective_cone hx hy) = 0 := by rw [xA2, hdy]; simp
  have hYAtY : redMap (localY (Seed w) x1 theta_mem_projective_cone hx hy) = 1 := by rw [localY, hdy]; simp
  have hYConst2 : KillsBaseRing (O := Seed w) redMap := fun c => by rw [algebraMap_eq_map_C, hdy]; simp
  have hUnit16 : IsUnit (redMap (lA2 (Seed w) x1 theta_mem_projective_cone hx hy)) := by
    have hinv : redMap (Ring.inverse (xA2 (Seed w) x1 theta_mem_projective_cone hx hy * (xA2 (Seed w) x1 theta_mem_projective_cone hx hy - 1))) = 0 :=
      deriv_ringInverse_eq_zero redMap hxx (by
        rw [Derivation.leibniz, map_sub, hYAtX, Derivation.map_one_eq_zero]; simp)
    have e : redMap (lA2 (Seed w) x1 theta_mem_projective_cone hx hy) = -(2 * localY (Seed w) x1 theta_mem_projective_cone hx hy *
        Ring.inverse (xA2 (Seed w) x1 theta_mem_projective_cone hx hy * (xA2 (Seed w) x1 theta_mem_projective_cone hx hy - 1))) := by
      rw [lA2, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hinv, hYAtX, hYAtY]; simp; ring
    rw [e]; exact (hy2.mul (isUnit_ringInverse.2 hxx)).neg
  have hcong : ∀ b, β b - ∑ j ∈ Finset.range k, ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy ((⇑derivA2)^[j] b) * tVal2 ^ j *
      Ring.inverse (j.factorial : Seed w) ∈ Ideal.span {tVal2 ^ k} := by
    rcases Nat.eq_zero_or_pos k with hkZero | hkBound5
    · subst hkZero; intro b; simp
    exact adic_taylor_comparison w N k hkBound5 β derivA2 d1 redMap tVal2 hPos12 htm hTDef4 ψ hψ hBetaResidue hBetaAlgebraMap hBetaTorsion hWeightKills hWeightOne3 hErrorBound11 hAckZero
      hOneLeBound h1x hD1Y h1l (isUnit_of_localEval_isUnit _ hD1Bound) hYConst2 hYAtX hYAtY hUnit16 hy2
  have hVecSource : ∀ i, legendreFiveTuple relativeMass (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)) i =
      ((ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy (localIsogenyParameters (Seed w) x1 theta_mem_projective_cone hx hy N i) : Seed w) : F) := by
    intro i; have e := hc i 0
    simp only [Function.iterate_zero, id, MvPolynomial.aeval_X] at e; exact e.symm
  have hVecImage : ∀ i, legendreFiveTuple (α (lA2 (Seed w) x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some xImg yImg h')) i =
      ((β (localIsogenyParameters (Seed w) x1 theta_mem_projective_cone hx hy N i) : Seed w) : F) := fun i => by rw [← hReduced6, hAlphaBeta]
  have hDiff : legendreFiveTuple (α (lA2 (Seed w) x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some xImg yImg h')) 0 -
      legendreFiveTuple relativeMass (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)) 0 = (tVal2 : F) := by
    rw [htF]; simp [legendreFiveTuple]
  unfold Core.TaylorCongruence
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i _ => ?_⟩
  · rw [hVecSource]; exact (ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy _).2
  · rw [hVecImage]; exact (β _).2
  · rw [hDiff]
    exact (adicAbs_lt_one_iff_valuation w _).2 ((Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 htm)
  · rw [hDiff]
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (hcong (localIsogenyParameters (Seed w) x1 theta_mem_projective_cone hx hy N i))
    have hMapSum : algebraMap (Seed w) F (∑ j ∈ Finset.range k, ground_dominates_ack_iterates (Seed w) x1 theta_mem_projective_cone hx hy
        ((⇑derivA2)^[j] (localIsogenyParameters (Seed w) x1 theta_mem_projective_cone hx hy N i)) * tVal2 ^ j * Ring.inverse (j.factorial : Seed w)) =
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (legendreFiveTuple relativeMass (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (tVal2 : F) ^ j / (j.factorial : F) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_mul, map_pow,
        map_ringInverse_of_isUnit _ (CyclicIsogenyBounds.G.Iterate3.factorial_is_unit_of_le hk (by simp at hj; omega)), map_natCast,
        div_eq_mul_inv, ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, hc i j]
    have e : legendreFiveTuple (α (lA2 (Seed w) x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some xImg yImg h')) i -
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (legendreFiveTuple relativeMass (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (tVal2 : F) ^ j / (j.factorial : F) =
        (c : F) * (tVal2 : F) ^ k := by
      rw [hVecImage, ← hMapSum]
      have := congrArg (algebraMap (Seed w) F) hc'
      rw [map_mul, map_pow, map_sub] at this
      simp only [ValuationSubring.algebraMap_apply] at this ⊢
      rw [← this]
    rw [e]
    simp only [Core.adicAbs2, map_mul, map_pow]
    have hkBound5 : NumberField.HeightOneSpectrum.adicAbv F w (k.factorial : F) = 1 := hwk
    have hc1 : NumberField.HeightOneSpectrum.adicAbv F w (c : F) ≤ 1 := (adicAbs_le_one_iff w _).2 c.2
    rw [hkBound5, one_mul]
    exact mul_le_of_le_one_left (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc1

theorem gram_bounds : CyclicIsogenyBounds.L.GramDeterminantBounds := adic_comparison_of_local_results local_torsion_coordinates torsion_relation_derivation torsion_parameter_taylor_expansion

end CyclicIsogenyBounds.L
