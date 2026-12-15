/- Reading edition
Derives bounds for supported derivative ideal powers, proves product weight extrema, and
uses these extrema to obtain derivative bounds for irreducible factors.
-/

import P.Elimination.W.WittEliminationReductionFramework
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions
import P.CoordinateModels.W.WeightedWittEliminationIdeals
import P.CoordinateModels.W.WittTerminalCoordinateElimination

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem nat_cast_weight_eq_real_weight {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem weight_map_domain3 {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem weight_eq_pow_mul_index_weight {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : WittMultiIndex (constantDepth r (m + 1))) :
    ((weight (fun v : CoordIndex (constantDepth r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * indexWeight p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, multiIndexWeight_add, mul_add]
  | single v k =>
    have hWitness : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, PolynomialElimination.multiIndexWeight_single, coordWeight, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at hWitness ⊢
    rw [← Nat.add_sub_cancel' hWitness, pow_add]
    field_simp

theorem powerBoundForClosedSupport : SupportedPowerOfShear := by
  intro hExtraction hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ hUpper he hInf
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpPowPos : 0 < p ^ m := pow_pos hp0 m
  have hpCastPowPos : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hpPowPos
  set w : CoordIndex (constantDepth r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ CoordIndex (constantDepth r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (CoordPolynomial K (constantDepth r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : WittMultiIndex (constantDepth r (m + 1)) | indexWeight p 1 I ≤ c})
  have hUMemDerivativeIdeal : ∀ Q' ∈ U, Q' ∈ derivativeIdeal p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (derivativeIdeal p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact PolynomialElimination.D_mem_eliminationSpace hI Q) hQ'
  have hUMemLevel : ∀ Q' ∈ U, Q' ∈ weightAtMost p (constantDepth r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := weightAtMost p (constantDepth r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : indexWeight p 1 a ≤ γ - indexWeight p 1 I := deriv_mem_weightedDegLe I hQ ha
      show indexWeight p 1 a ≤ γ
      linarith [PolynomialElimination.unit_index_weight_nonneg (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : EliminationData w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((finite_index_weight_le (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_,
        fun v => ?_, ?_⟩
    · have h1 : indexWeight p 1 a ≤ γ := hUMemLevel Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [weight_eq_pow_mul_index_weight, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 hpCastPowPos.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) hpPowPos
    · have hWitness : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hWitness]
    · obtain ⟨R, hR, hSizePos2, hRS⟩ := hInf
      refine ⟨R, ?_, hSizePos2, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hUpper) hpPowPos
  have hLowWeightCoeffMem : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ derivativeIdeal p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine PolynomialElimination.eliminationSpace_mono ?_ Q (diff_mem_derivative_ideal (hUMemDerivativeIdeal Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (weight_map_domain3 w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, weight_eq_pow_mul_index_weight, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 hpCastPowPos]
  obtain ⟨R, hSizePos2, hRS, hR4, hRAux5⟩ :=
    hExtraction (CoordIndex (constantDepth r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m)
        (derivativeIdeal p (c + δ) Q) hfd hlt hLowWeightCoeffMem
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have hWrPos : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with hTDef
  have hT : 0 < T := by
    rw [hTDef]
    exact_mod_cast Nat.mul_pos hδ hpPowPos
  have hAWeightSet : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, hTDef, hwr, ← nat_cast_weight_eq_real_weight, Nat.cast_le]
  have hfin : A.Finite := hAWeightSet ▸ finite_weight_le_of_pos hWrPos T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A :=
      fun β hβ => hAWeightSet ▸ (le_of_lt hβ : weight wr β ≤ T)
  have hWeightCountBound := volume_le_ncard_weight_lt hWrPos hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => hWrPos v
  have hExWrProductEq : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have hScaledGammaLeET : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [hTDef]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at hWeightCountBound
    exact hWeightCountBound.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have hExProductLe : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hExWrProductEq]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) hScaledGammaLeET k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, hSizePos2, by rwa [hrange] at hRS,
      hR4, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast hRAux5 a ha
  rw [weight_eq_pow_mul_index_weight, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show indexWeight p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ hpCastPowPos
  calc (p : ℝ) ^ m * indexWeight p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) :=
        mul_le_mul_of_nonneg_left hExProductLe (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (CoordPolynomial K (constantDepth r n))}

private theorem derivatives_mem_ideal_add {θ : ℝ} {A B : CoordPolynomial K (constantDepth r n)} (hA : DerivativesInIdeal p q θ A)
    (hB : DerivativesInIdeal p q θ B) :
    DerivativesInIdeal p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem derivatives_mem_ideal_mul {s t : ℝ} {A B : CoordPolynomial K (constantDepth r n)} (hA : DerivativesInIdeal p q s A)
    (hB : DerivativesInIdeal p q t B) :
    DerivativesInIdeal p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [diff_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hIndexWeightEq : indexWeight p 1 x.1 + indexWeight p 1 x.2 = indexWeight p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, multiIndexWeight_add]
  by_cases h₁ : indexWeight p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem idealPowerDerivativeBound : IdealPowerDerivativeBound := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ derivativeIdeal p c Q, DerivativesInIdeal p q δ A := fun A hA I hI =>
    hq (PolynomialElimination.eliminationSpace_mono (by linarith) Q (PolynomialElimination.D_mem_of_mem_eliminationSpace hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : DerivativesInIdeal p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb =>
          derivatives_mem_ideal_mul (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => derivatives_mem_ideal_add hx hy
    convert h using 2
    push_cast
    ring

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

variable {σ A : Type} [CommRing A]

private theorem coeff_mul_eq_lowest_components (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n
        G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun exponentPair hxy => ?_
  have hsum : weight w exponentPair.1 + weight w exponentPair.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff exponentPair.1 = 0
  · simp [hx]
  by_cases hy : G.coeff exponentPair.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w exponentPair.1 = m by linarith, show weight w exponentPair.2 = n by linarith]

private theorem exists_mul_support_weight_le [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, hMinWeightF⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, hMinWeightG⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeff_mul_eq_lowest_components w F G _ _ hMinWeightF hMinWeightG c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (hMinWeightF a ha) (hMinWeightG b hb)

private theorem weight_neg_eq_neg (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]

theorem productWeightExtremes : ProductWeightExtrema := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨exists_mul_support_weight_le w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := exists_mul_support_weight_le (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [weight_neg_eq_neg] at hle
  linarith

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def wittAdditionModIdeal (q : Ideal (CoordPolynomial K (constantDepth r n))) :
    CoordPolynomial K (constantDepth r n) →+* MvPolynomial (CoordIndex (constantDepth r n)) (CoordPolynomial K (constantDepth r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (wittAdditionPullback p (constantDepth r n) K).toRingHom

private theorem mem_addition_support_iff_deriv_not_mem (q : Ideal (CoordPolynomial K (constantDepth r n))) (F : CoordPolynomial K (constantDepth r n))
    (I : WittMultiIndex (constantDepth r n)) :
    I ∈ (wittAdditionModIdeal p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def HasLowWeightDerivativeModIdeal (q : Ideal (CoordPolynomial K (constantDepth r n))) (F : CoordPolynomial K (constantDepth r n)) : Prop :=
  ∃ I ∈ (wittAdditionModIdeal p K q F).support, ∃ a ∈ F.support, indexWeight p 1 I ≤ indexWeight p 1 a / p

theorem extractIrreducibleFactor : FactorBoundOfProductExtrema := by
  intro ext p _ K _ r n q R θ hq hR hIndexWeightEq hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : CoordIndex (constantDepth r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * coordWeight p v
  have hw : ∀ a : WittMultiIndex (constantDepth r n), indexWeight p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : CoordPolynomial K (constantDepth r n), x ≠ 0 → x ∣ R → HasLowWeightDerivativeModIdeal p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have hCNotMem : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (mem_addition_support_iff_deriv_not_mem q _ 0).2 ?_, 0, ?_, by simp [indexWeight]⟩
      · have hcop : wittAdditionPullback p (constantDepth r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (wittAdditionPullback p (constantDepth r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih hFactor hProductDvd
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans hProductDvd)
      obtain ⟨a₁, ha₁, hleOne⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans hProductDvd)
      unfold DerivativesInIdeal at hleOne
      push Not at hleOne
      obtain ⟨I₁, hle₁, hI₁⟩ := hleOne
      rw [← mem_addition_support_iff_deriv_not_mem] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', hCommonBound⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : indexWeight p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 hIndexWeightEq) ha
  have hθ : indexWeight p 1 I ≤ θ := by
    calc indexWeight p 1 I ≤ indexWeight p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (mem_addition_support_iff_deriv_not_mem q R I).1 hI (hind I hθ)

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem exists_pth_root_of_dvd_exponents {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p]
    [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K,
        G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p))
      ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem nonzeroLevelZeroDerivative : IrreducibleBaseDerivativeNonzero := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : CoordIndex (constantDepth r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < constantDepth r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : CoordIndex (constantDepth r n)) 1) F = 0 := h _ rfl
    rw [← PolynomialElimination.D_zero_pow_prime_pow_eq_D_single l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    PolynomialElimination.dvd_exponent_of_pderiv_eq_zero (pderiv_eq_zero_of_slot_diff_eq_zero (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := exists_pth_root_of_dvd_exponents F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end ArithmeticCore.PolynomialElimination

end

end
