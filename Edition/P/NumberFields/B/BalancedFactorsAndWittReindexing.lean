/- Reading edition
Derives bounded factorizations of algebraic integers from balanced multiples and proves
compatibility of Witt weights, evaluations, relation spaces and Frobenius powers with
variable changes.
-/

import P.NumberFields.F.FactorExtensionDataAndTransferLaws

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory NumberField HeightElimination

namespace BoundedFactorization

variable {F : Type} [Field F] [NumberField F]

theorem two_le_balance_constant : 2 ≤ balanceConstant F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ logRootDiscriminant F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hr
  unfold balanceConstant
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem log_norm_nonneg (x : 𝓞 F) : 0 ≤ logNorm2 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem int_norm_ne_zero {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem integer_log_height_norm_eq_log_abs {x : 𝓞 F} (hx : x ≠ 0) :
    integerLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold integerLogHeight
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (int_norm_ne_zero hx)

theorem log_norm_mul_of_ne_zero {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logNorm2 (a * b) = logNorm2 a + logNorm2 b := by
  unfold logNorm2
  rw [integer_log_height_norm_eq_log_abs (mul_ne_zero ha hb), integer_log_height_norm_eq_log_abs ha, integer_log_height_norm_eq_log_abs hb, ← add_div, map_mul,
      Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast int_norm_ne_zero ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast int_norm_ne_zero hb)

theorem abs_int_norm_le_house_pow_finrank2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem log_norm_le_log_house (x : 𝓞 F) : logNorm2 x ≤ logHouse x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm2 integerLogHeight logHouse
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((abs_int_norm_le_house_pow_finrank2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem place_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem house_le_of_forall_place_le4 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_house_le_log_of_house_le {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : logHouse x ≤
    Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem log_mul_exp_eq_add {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end BoundedFactorization

open BoundedFactorization in
theorem bounded_factorization_of_balancing (h₁ : BalancedMultipleExistence) (h₂ : BalancedElementBounds) : BoundedFactorization2 := by
  intro F _ _ u hu
  obtain ⟨v, hV2, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v hV2
  have hμ : 2 ≤ balanceConstant F := two_le_balance_constant
  have hcu : 1 ≤ Real.exp (logNorm2 u) := Real.one_le_exp (log_norm_nonneg u)
  have hOneLeExpLogNorm : 1 ≤ Real.exp (logNorm2 v) := Real.one_le_exp (log_norm_nonneg v)
  obtain ⟨hUNondeg, hMuLeHi, hLogNormBound, hMuNotMem⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, hMuLeHiNext, -, hMuNotMemNext⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < balanceConstant F := by linarith
  have hLogNormVLe : logNorm2 v ≤ Real.log (3 * balanceConstant F) := by
    have := hMuNotMem
    rw [log_norm_mul_of_ne_zero hu hV2, log_mul_exp_eq_add (by positivity)] at this
    linarith
  have hExpLogNormVLe : Real.exp (logNorm2 v) ≤ 3 * balanceConstant F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * balanceConstant F)]
    exact Real.exp_le_exp.mpr hLogNormVLe
  have hScaledExpLe : 3 * balanceConstant F * Real.exp (logNorm2 v) ≤ 9 * balanceConstant F ^ 2 := by nlinarith
  have hLogThreeLeLogNine : Real.log (3 * balanceConstant F) ≤ Real.log (9 * balanceConstant F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero hV2 hV, hUNondeg, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [log_mul_exp_eq_add hμ0] at hLogNormBound
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ balanceConstant F)
    linarith
  ·
    have h := log_house_le_log_of_house_le (by nlinarith) hMuLeHi
    rw [log_mul_exp_eq_add (by positivity)] at h
    linarith [log_norm_le_log_house u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hPlaceVBound : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * balanceConstant F * m := by
      intro w
      have hUPlaceLower := (hU w).1
      have hMPlaceUpper := (hM w).2
      have hwu : w (u : F) ≤ m := (place_le_house w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at hUPlaceLower hMPlaceUpper
      rw [map_mul] at hUPlaceLower hMPlaceUpper
      have h1 : balanceConstant F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : balanceConstant F * w (V : F) ≤ balanceConstant F * (9 * balanceConstant F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := log_house_le_log_of_house_le (by nlinarith) (house_le_of_forall_place_le4 hPlaceVBound)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact log_house_le_log_of_house_le (by nlinarith) (hMuLeHiNext.trans hScaledExpLe)
  · exact hMuNotMemNext.trans (Real.log_le_log (by positivity) hScaledExpLe)

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private lemma index_weight_map_domain_eq_mul (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
    (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : CoordIndex (fun _ : ι => n) → CoordIndex (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p ω' (a.mapDomain e) = c * indexWeight p ω a := by
  unfold indexWeight
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [coordWeight, he, hω, nsmul_eq_mul]
  ring

private lemma exists_support_map_domain_of_mem_rename {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem reindex_weight_bounds : WeightReindexingBounds := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := exists_support_map_domain_of_mem_rename _ G hd
    have h : indexWeight p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (index_weight_map_domain_eq_mul p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := exists_support_map_domain_of_mem_rename _ G hd
    have h : γ ≤ indexWeight p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (index_weight_map_domain_eq_mul p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace FrobeniusLiftReindexing2

theorem reindex_witt_variable_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ)
    (f : ι → ι')
    (l : ι) :
    reindexWittCoordinates K n f ((wittVariables p (fun _ : ι => n) K l).coeff 0) =
        (wittVariables p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end FrobeniusLiftReindexing2

theorem reindex_frobenius_lift_X : FrobeniusLiftReindexing := by
  intro p _ K _ ι ι' n f l
  rw [wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow, FrobeniusLiftReindexing2.reindex_witt_variable_coeff_zero]

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace WittEvaluationReindexing

theorem map_ev_wittVariables (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    WittVector.map (reindexWittCoordinates K n f).toRingHom (wittVariables p (fun _ : ι => n) K l) =
        wittVariables p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · simp only [reindexWittCoordinates, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem witt_map_rename_map_const (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (reindexWittCoordinates K n f).toRingHom (WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => n) a) =
      WittVector.map (C : K →+* CoordPolynomial K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, reindexWittCoordinates]

end WittEvaluationReindexing

theorem eval_witt_variables_rename : WittEvaluationReindexing2 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, WittEvaluationReindexing.witt_map_rename_map_const]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, WittEvaluationReindexing.map_ev_wittVariables]

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace RelationSpaceReindexing

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem ev_map_eq {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (ψ : S →ₐ[K] S')
    (r : CoordinateFamily p κ S) (G : CoordPolynomial K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n)
        (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem reindex_ev_of_compatible_families (h₂ : WittCoordinateEvaluationReindexing) (f : ι → ι') (e : κ → κ') (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n))
    (r' : CoordinateFamily p κ' (CoordPolynomial K fun _ : ι' => n))
    (hr : ∀ i, r' (e i) = WittVector.map (reindexWittCoordinates K n f).toRingHom (r i))
    (G : CoordPolynomial K fun _ : κ => n) :
    reindexWittCoordinates K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (reindexWittCoordinates K n e G) := by
  rw [h₂ p K (CoordPolynomial K fun _ : ι' => n) κ κ' n e r' G, ev_map_eq]
  have hWittMapEq : (fun i => r' (e i)) = fun i => WittVector.map (reindexWittCoordinates K n f).toRingHom (r i) := funext hr
  rw [hWittMapEq]

end RelationSpaceReindexing

open RelationSpaceReindexing in
theorem reindex_relation_space_le (h₁ : WeightReindexingBounds) (h₂ : WittCoordinateEvaluationReindexing) : RelationSpaceReindexing := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨hGCondition, hGSpec⟩ := hG
  refine ⟨reindexWittCoordinates K n e G, ⟨?_, ?_⟩, (reindex_ev_of_compatible_families h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, hGCondition, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, hGSpec, rfl⟩
    rw [one_mul] at h
    have hmono : weightAtMost p (fun _ : κ' => n) K 1 (k : ℝ) ≤ weightAtMost p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold weightAtMost
      exact restrictSupport_mono K fun a (ha : indexWeight p 1 a ≤ (k : ℝ)) =>
          ha.trans (by exact_mod_cast hk)
    exact hmono h

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace FactorRelationPowerTransfer

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem index_weight_X_pow {v : CoordIndex dep} {k : ℕ} {a : WittMultiIndex dep} (ha : a ∈ ((X v ^ k : CoordPolynomial K dep)).support) :
    indexWeight p 1 a = k * coordWeight p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem mem_weight_at_most_of_le30 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K 1 γ) :
    Q ∈ weightAtMost p dep K 1 γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

def zeroCoordIndex9 {n : ℕ} (hn : 0 < n) (l : ι) : CoordIndex fun _ : ι => n := ⟨(l, 0), hn⟩

theorem prime_pow_mul_zeroth_weight {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * coordWeight p (zeroCoordIndex9 hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [coordWeight, zeroCoordIndex9, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem zeroth_coord_pow_index_weight {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : WittMultiIndex fun _ : ι => n}
    (ha : a ∈ ((X (zeroCoordIndex9 hn l) ^ (p ^ (n - 1) * t) : CoordPolynomial K fun _ : ι => n)).support) :
        indexWeight p 1 a = t := by
  rw [index_weight_X_pow ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, prime_pow_mul_zeroth_weight, mul_one]

theorem zeroth_coord_pow_mem_weight_one2 {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (zeroCoordIndex9 hn l) ^ p ^ (n - 1) : CoordPolynomial K fun _ : ι => n) ∈ weightAtMost p (fun _ : ι => n) K 1 1 := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [zeroth_coord_pow_index_weight hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem witt_eval_x_eq_zero_coord_pow (hn : 0 < n) (l : ν) :
    wittFrobeniusSubstitution p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) (X l) = X (zeroCoordIndex9 hn l) ^ p ^ (n - 1) := by
  simp [wittFrobeniusSubstitution, wittVariables, zeroCoordIndex9, hn]

theorem coeff_zero_eval_linear_sub_product (hn : 0 < n) (m : ResidueClosureWittVectors p) (a b c : ν) :
    (eval₂ (WittVector.map C) (wittVariables p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p))
        (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (zeroCoordIndex9 hn a) - X (zeroCoordIndex9 hn b) * X (zeroCoordIndex9 hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, wittVariables, zeroCoordIndex9, hn]

theorem nat_cast_mul_mem_weight_at_most {γ : ℝ} (N : ℕ) {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ν => n}
    (hQ : Q ∈ weightAtMost p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ) :
    (N : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ν => n) * Q ∈ weightAtMost p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem coeff_zero_frobenius_pow_mem_relation (hn : 0 < n) (r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ν => n)) (i : κ)
    {t k' : ℕ}
    (ht : 1 ≤ t) (htLe3 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ relationSpace p
        (PrimeCoordinates.PrimeFieldClosure p) n k' r := by
  rw [← pow_mul, relationSpace]
  refine ⟨X (zeroCoordIndex9 hn i) ^ (p ^ (n - 1) * t),
      ⟨mem_weightedDegGeOne.2 fun a ha => ?_, mem_weightAtMost_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [zeroth_coord_pow_index_weight hn i t ha]; exact_mod_cast ht
  · rw [zeroth_coord_pow_index_weight hn i t ha]; exact_mod_cast htLe3
  · change ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) r (X (zeroCoordIndex9 hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end FactorRelationPowerTransfer

open FactorRelationPowerTransfer in
theorem transfer_frobenius_power_mod_relation : FactorRelationPowerTransfer := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [witt_eval_x_eq_zero_coord_pow hn a, witt_eval_x_eq_zero_coord_pow hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (zeroCoordIndex9 hn a) - X (zeroCoordIndex9 hn b) * X
      (zeroCoordIndex9 hn c) := by
    rw [hr, coeff_zero_eval_linear_sub_product hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have hCoeffZero : (r i).coeff 0 ^ p ^ (n - 1) =
      C (m.coeff 0 ^ p ^ (n - 1)) * X (zeroCoordIndex9 hn a) ^ p ^ (n - 1) -
      X (zeroCoordIndex9 hn b) ^ p ^ (n - 1) * X (zeroCoordIndex9 hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (zeroCoordIndex9 hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (zeroCoordIndex9 hn b) ^ p ^ (n - 1) * X
          (zeroCoordIndex9 hn c) ^ p ^ (n - 1)) := by
    rw [hCoeffZero, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have htLeG : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := zeroth_coord_pow_mem_weight_one2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) hn b
  have hc := zeroth_coord_pow_mem_weight_one2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | hScalarCondition
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z :
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine mem_weight_at_most_of_le30 ?_ (mul_mem_weightAtMost (nat_cast_mul_mem_weight_at_most _ (pow_mem_weight_le hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right
        (coeff_zero_frobenius_pow_mem_relation hn r i hScalarCondition (k' := k') (by omega))) ?_
    refine mem_weight_at_most_of_le30 ?_ (mul_mem_weightAtMost (nat_cast_mul_mem_weight_at_most _ (pow_mem_weight_le (mul_mem_weightAtMost hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub htLeG] at this ⊢
    linarith
end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end
