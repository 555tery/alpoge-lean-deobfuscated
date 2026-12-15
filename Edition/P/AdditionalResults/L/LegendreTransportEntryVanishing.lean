/- Reading edition
Converts multiplicative valuations to additive valuations and combines function field
arguments with the scaled derivation bound to prove that the upper right transport entry
vanishes.
-/

import Mathlib
import P.AdditionalResults.D.DerivationTransportMatrixDefinitions
import P.AdditionalResults.V.ValuationReductionOfLegendreTransport
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.D.DerivationBoundsAtDiscreteValuations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M.LegendreTransportValuations

open Polynomial IntermediateField

theorem transcendental_of_deriv_ne_zero {ackermannBound2 K : Type*} [Field ackermannBound2] [CharZero ackermannBound2] [Field K] [Algebra ackermannBound2 K]
    (hInvol : Derivation ackermannBound2 K K) {x : K} (hx : hInvol x ≠ 0) : Transcendental ackermannBound2 x := by
  intro halg
  have hint : IsIntegral ackermannBound2 x := halg.isIntegral
  have hsep : (minpoly ackermannBound2 x).Separable := (minpoly.irreducible hint).separable
  have h := hInvol.map_aeval (minpoly ackermannBound2 x) x
  rw [minpoly.aeval, map_zero] at h
  exact hx ((smul_eq_zero.1 h.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval ackermannBound2 x)))

theorem finite_dimensional_change_parameter {ackermannBound2 K : Type} [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K] {s x : K}
    (hs : Transcendental ackermannBound2 s) (hK : FiniteDimensional ackermannBound2⟮s⟯ K) (hx : Transcendental ackermannBound2 x) :
    FiniteDimensional ackermannBound2⟮x⟯ K := by
  have hbs : IsTranscendenceBasis ackermannBound2 (fun _ : Unit => s) := by
    rw [(algebraicIndependent_unique_type_iff.2 hs).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (R := Algebra.adjoin ackermannBound2 {s}) (S := ackermannBound2⟮s⟯) (A := K)
  have hbx : IsTranscendenceBasis ackermannBound2 (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← hbs.cardinalMk_eq_trdeg])
  have halg := hbx.isAlgebraic_field
  rw [Set.range_const] at halg
  have hSIntegral : IsIntegral ackermannBound2⟮x⟯ s := (halg.isAlgebraic s).isIntegral
  set E := IntermediateField.adjoin ackermannBound2⟮x⟯ {s}
  have h1 : FiniteDimensional ackermannBound2⟮x⟯ E := IntermediateField.adjoin.finiteDimensional hSIntegral
  have hle : ackermannBound2⟮s⟯ ≤ E.restrictScalars ackermannBound2 :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self _ s)
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ackermannBound2⟮s⟯ (E.restrictScalars ackermannBound2) K := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars ackermannBound2) K :=
    Module.Finite.of_restrictScalars_finite ackermannBound2⟮s⟯ _ K
  have h3 : FiniteDimensional E K := h2
  exact Module.Finite.trans E K

theorem eq_zero_of_pow_mul_aeval_eq_aeval_inv {ackermannBound2 K : Type*} [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K] {l : K}
    (hl : Transcendental ackermannBound2 l) (hNe19 : l ≠ 0) {n : ℕ} (hn : 0 < n) (p q : ackermannBound2[X])
    (h : l ^ n * aeval l p = aeval l⁻¹ q) : p = 0 := by
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero hNe19)
  set d := q.natDegree
  have hr := eval₂_reflect_mul_pow (algebraMap ackermannBound2 K) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have key : aeval l (X ^ (n + d) * p) = aeval l (q.reflect d) := by
    have hr' : eval₂ (algebraMap ackermannBound2 K) l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
      rw [aeval_def, ← hr, inv_pow]; field_simp
    rw [map_mul, map_pow, aeval_X, aeval_def (R := ackermannBound2) l (q.reflect d), hr', ← h]
    ring
  have hinj := (transcendental_iff_injective.1 hl) key
  by_contra hp
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul (n + d) hp] at h1
  have h2 : (q.reflect d).natDegree ≤ d := by
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

end CyclicIsogenyBounds.M.LegendreTransportValuations

namespace CyclicIsogenyBounds.M.LegendreTransportValuations

open Polynomial IntermediateField

section Conv

variable {K : Type*} [Field K]

noncomputable def negLogValue (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : WithTop ℤ :=
  if w z = 0 then ⊤ else ((-(WithZero.log (w z)) : ℤ) : WithTop ℤ)

theorem neg_log_value_antitone (w : Valuation K (WithZero (Multiplicative ℤ))) {a b : K} (h : w a ≤ w b) : negLogValue w b ≤ negLogValue w a := by
  unfold negLogValue
  by_cases ha : w a = 0
  · simp [ha]
  · have hb : w b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
    simp only [ha, hb, if_false, WithTop.coe_le_coe, neg_le_neg_iff]
    exact (WithZero.log_le_log ha hb).2 h

noncomputable def toAddValuation2 (w : Valuation K (WithZero (Multiplicative ℤ))) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (negLogValue w) (by simp [negLogValue]) (by simp [negLogValue])
    (fun x y => by
      rcases le_total (w x) (w y) with h | h
      · exact le_trans (min_le_right _ _)
          (neg_log_value_antitone w (le_trans (w.map_add x y) (max_le h le_rfl)))
      · exact le_trans (min_le_left _ _)
          (neg_log_value_antitone w (le_trans (w.map_add x y) (max_le le_rfl h))))
    (fun x y => by
      unfold negLogValue
      by_cases hx : w x = 0
      · simp [hx]
      by_cases hy : w y = 0
      · simp [hy]
      simp only [map_mul, mul_eq_zero, hx, hy, or_self, if_false]
      rw [WithZero.log_mul hx hy, neg_add, WithTop.coe_add])

theorem to_add_valuation_apply (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : toAddValuation2 w z = negLogValue w z := rfl

theorem to_add_valuation_nonneg_iff (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : 0 ≤ toAddValuation2 w z ↔ w z ≤ 1 := by
  rw [to_add_valuation_apply]; unfold negLogValue
  by_cases hz : w z = 0
  · simp [hz]
  · rw [if_neg hz, WithTop.coe_nonneg, ← WithZero.exp_zero, ← WithZero.log_le_iff_le_exp hz]
    omega

end Conv

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem algebraic_of_adapted_nonneg {ackermannBound2 K : Type} [Field ackermannBound2] [CharZero ackermannBound2] [Field K] [Algebra ackermannBound2 K] {s : K}
    (hK : FiniteDimensional ackermannBound2⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), CyclicIsogenyBounds.G.IsAdaptedValuation (κ := ackermannBound2) s v π →
      0 ≤ v y) :
    ∃ p : ackermannBound2[X], ((Algebra.norm ackermannBound2⟮s⟯ y : ackermannBound2⟮s⟯) : K) = aeval s p := by
  classical
  let A := Algebra.adjoin ackermannBound2 {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton ackermannBound2 s⟩ : A) : ackermannBound2[X] →ₐ[ackermannBound2] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin ackermannBound2 {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have hTrivial2 : True := by
    trivial
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ackermannBound2 K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A ackermannBound2⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension ackermannBound2⟮s⟯ K
  have hPrimeValuation : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← to_add_valuation_nonneg_iff]
    refine hy (toAddValuation2 (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := hPrimeValuation P (algebraMap ackermannBound2 A c)
      have h2 := hPrimeValuation P (algebraMap ackermannBound2 A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap ackermannBound2 K c) * P.valuation K (algebraMap ackermannBound2 K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap ackermannBound2 K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [to_add_valuation_apply, negLogValue, this]; simp
    · rw [to_add_valuation_nonneg_iff]
      exact hPrimeValuation P ⟨s, Algebra.self_mem_adjoin_singleton ackermannBound2 s⟩
    · rw [to_add_valuation_apply, negLogValue, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  have hint : IsIntegral A y := hr ▸ r.2
  have hn := Algebra.isIntegral_norm ackermannBound2⟮s⟯ hint
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
  have hAMemAdjoin : (a : K) ∈ Algebra.adjoin ackermannBound2 {s} := a.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hAMemAdjoin
  obtain ⟨p, hp⟩ := hAMemAdjoin
  exact ⟨p, by rw [← ha]; exact hp.symm⟩

end CyclicIsogenyBounds.M.LegendreTransportValuations

namespace CyclicIsogenyBounds.M.LegendreTransportValuations

open Polynomial IntermediateField

theorem nonneg_of_nonpos_of_mul_nonneg {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {a b : K}
    (ha : v a ≤ 0) (h : 0 ≤ v (a * b)) : 0 ≤ v b :=
  le_trans h (by rw [AddValuation.map_mul]; exact add_le_of_nonpos_left ha)

theorem gauge_first_valuation_nonpos {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (x : K) :
    v (indicatorWeight v x 0) ≤ 0 := by
  unfold indicatorWeight; split_ifs with h
  · exact h.le
  · simp

theorem entry_zero_of_scaled_derivation_bound (hG : CyclicIsogenyBounds.G.ScaledDerivationValuationBound) : CyclicIsogenyBounds.M.ConjugationEstimates := by
  intro ackermannBound2 K _ _ _ _ s hInvol l l' hFieldData hLCondition hLPrimeNeOne Ψ hΨ
  obtain ⟨hs, hfin, hdl, hNe19, hDerivLInvData⟩ := hFieldData
  have hFiniteOverS : FiniteDimensional ackermannBound2⟮s⟯ K := hfin
  have hLTranscendental : Transcendental ackermannBound2 l := transcendental_of_deriv_ne_zero hInvol hdl
  have hDerivInvLNeZero : hInvol l⁻¹ ≠ 0 := by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero hNe19))) hdl
  have hInvLTranscendental := transcendental_of_deriv_ne_zero hInvol hDerivInvLNeZero
  have hFiniteOverL : FiniteDimensional ackermannBound2⟮l⟯ K := finite_dimensional_change_parameter hs hFiniteOverS hLTranscendental
  have hFiniteDimInv : FiniteDimensional ackermannBound2⟮l⁻¹⟯ K := finite_dimensional_change_parameter hs hFiniteOverS hInvLTranscendental
  have loc : ∀ t : K, Transcendental ackermannBound2 t → FiniteDimensional ackermannBound2⟮t⟯ K →
      ∀ (v : AddValuation K (WithTop ℤ)) (π : K), CyclicIsogenyBounds.G.IsAdaptedValuation (κ := ackermannBound2) t v π →
        0 ≤ v (indicatorWeight v l' 0 * Ψ 0 2 * (indicatorWeight v l 2)⁻¹) := by
    intro t ht hFiniteOverT v π hWitness
    obtain ⟨h1, h2⟩ := hG ackermannBound2 K t ht hFiniteOverT v π hWitness (hInvol.restrictScalars ℤ)
      (fun c => by simp [Derivation.coe_restrictScalars])
      (fun h => hdl (by simpa [Derivation.coe_restrictScalars] using DFunLike.congr_fun h l))
    simp only [Derivation.coe_restrictScalars] at h1 h2
    refine gauged_transport_entry_integral ((π / hInvol π) • hInvol) (v := v) (π := π) ?_ hWitness.2.2 ?_ ?_ hNe19 hDerivLInvData hLCondition hLPrimeNeOne
      Ψ ?_
    · simpa using h1
    · intro g hg; simpa using h2 g hg
    · intro n hn
      have := hWitness.1 (n : ackermannBound2) (Nat.cast_ne_zero.2 hn)
      simpa using this
    · ext i j
      have := congrFun (congrFun hΨ i) j
      simp only [Matrix.map_apply, Derivation.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.smul_apply] at this ⊢
      rw [this]; ring
  have hA : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), CyclicIsogenyBounds.G.IsAdaptedValuation (κ := ackermannBound2) l v π →
      0 ≤ v (Ψ 0 2) := by
    intro v π hWitness
    have h := loc l hLTranscendental hFiniteOverL v π hWitness
    have hl : ¬ v l < 0 := not_lt.2 hWitness.2.1
    have e : indicatorWeight v l 2 = 1 := by simp [indicatorWeight, hl]
    rw [e, inv_one, mul_one] at h
    exact nonneg_of_nonpos_of_mul_nonneg (gauge_first_valuation_nonpos v l') h
  have hB : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), CyclicIsogenyBounds.G.IsAdaptedValuation (κ := ackermannBound2) l⁻¹ v π →
      0 ≤ v (l * Ψ 0 2) := by
    intro v π hWitness
    have h := loc l⁻¹ hInvLTranscendental hFiniteDimInv v π hWitness
    by_cases hl : v l < 0
    · have e : indicatorWeight v l 2 = l⁻¹ := by simp [indicatorWeight, hl]
      rw [e, inv_inv, show indicatorWeight v l' 0 * Ψ 0 2 * l = indicatorWeight v l' 0 * (l * Ψ 0 2) by ring] at h
      exact nonneg_of_nonpos_of_mul_nonneg (gauge_first_valuation_nonpos              v l') h
    · have e : indicatorWeight v l 2 = 1 := by simp [indicatorWeight, hl]
      rw [e, inv_one, mul_one] at h
      rw [AddValuation.map_mul]
      exact add_nonneg (not_lt.1 hl)    (nonneg_of_nonpos_of_mul_nonneg (gauge_first_valuation_nonpos v l') h)
  obtain ⟨p, hp⟩ := algebraic_of_adapted_nonneg hFiniteOverL hA
  obtain ⟨q, hq⟩ := algebraic_of_adapted_nonneg hFiniteDimInv hB
  have hAdjoinInvLEq : ackermannBound2⟮l⁻¹⟯ = ackermannBound2⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self ackermannBound2 l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self ackermannBound2 l⁻¹)))
  have hFieldCongr : ∀ (pairedRowProduct BinaryField : IntermediateField ackermannBound2 K), pairedRowProduct = BinaryField → ∀ z : K,
      ((Algebra.norm pairedRowProduct z : pairedRowProduct) : K) = ((Algebra.norm BinaryField z : BinaryField) : K) := by
    rintro pairedRowProduct BinaryField rfl z; rfl
  rw [hFieldCongr _ _ hAdjoinInvLEq] at hq
  have hmul : ((Algebra.norm ackermannBound2⟮l⟯ (l * Ψ 0 2) : ackermannBound2⟮l⟯) : K) =
      l ^ Module.finrank ackermannBound2⟮l⟯ K * aeval l p := by
    rw [show l * Ψ 0 2 = algebraMap ackermannBound2⟮l⟯ K (AdjoinSimple.gen ackermannBound2 l) * Ψ 0 2 from rfl, map_mul,
      Algebra.norm_algebraMap, IntermediateField.coe_mul, IntermediateField.coe_pow,
      AdjoinSimple.coe_gen, hp]
  rw [hmul] at hq
  have hp0 := eq_zero_of_pow_mul_aeval_eq_aeval_inv hLTranscendental hNe19 Module.finrank_pos p q hq
  rw [hp0, map_zero] at hp
  have hNormPsiZero : Algebra.norm ackermannBound2⟮l⟯ (Ψ 0 2) = 0 := by exact_mod_cast hp
  exact Algebra.norm_eq_zero_iff.1 hNormPsiZero

end CyclicIsogenyBounds.M.LegendreTransportValuations

namespace CyclicIsogenyBounds.M

theorem transport_upper_right_eq_zero : CyclicIsogenyBounds.M.ConjugationEstimates := LegendreTransportValuations.entry_zero_of_scaled_derivation_bound CyclicIsogenyBounds.G.scaled_derivation_valuation_bound

end CyclicIsogenyBounds.M
