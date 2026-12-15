/- Reading edition
Transfers polynomials, adjoin membership, transcendence bases and finite generation
between ℚ and the bottom intermediate field, proves integrality and valuation transfer
lemmas, then derives section spans from pole bounds.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace section_span_from_pole_bounds

variable {K : Type} [Field K] [CharZero K]

def ratEquivBot : ℚ ≃+* (⊥ : IntermediateField ℚ K) :=
  (IntermediateField.botEquiv ℚ K).symm.toRingEquiv

theorem aeval_map_bot_equiv {σ : Type} (T : σ → K) (c : MvPolynomial σ ℚ) :
    aeval T (MvPolynomial.mapEquiv σ (ratEquivBot (K := K)) c) = aeval T c := by
  rw [MvPolynomial.mapEquiv_apply]
  change eval₂ (algebraMap _ K) T (map _ c) = eval₂ (algebraMap ℚ K) T c
  rw [eval₂_map]
  congr 1

theorem exists_rat_poly_of_bot_poly {σ : Type} (c : MvPolynomial σ (⊥ : IntermediateField ℚ K)) :
    ∃ c' : MvPolynomial σ ℚ, MvPolynomial.mapEquiv σ (ratEquivBot (K := K)) c' = c :=
  ⟨_, RingEquiv.apply_symm_apply _ c⟩

theorem mem_adjoin_rat_of_mem_adjoin_bot {S : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S) : x ∈ Algebra.adjoin ℚ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 r.2
    have h : algebraMap (⊥ : IntermediateField ℚ K) K r = algebraMap ℚ K a := ha.symm
    rw [h]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem mem_adjoin_bot_of_mem_adjoin_rat {S : Set K} {x : K} (hx : x ∈ Algebra.adjoin ℚ S) :
    x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ (⊥ : IntermediateField ℚ K) K]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aeval_bot_mem_adjoin_range {n : ℕ} (T : Fin n → K)
    (c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K)) :
    aeval T c ∈ Algebra.adjoin ℚ (Set.range T) := by
  apply mem_adjoin_rat_of_mem_adjoin_bot
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem is_integral_of_mem_subalgebra8 {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) {x : K}
    (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

def subalgebraInclusion2 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) : A₁ →+* A₂ where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem is_integral_of_subalgebra_inclusion2 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsIntegral A₁ x) : IsIntegral A₂ x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (subalgebraInclusion2 A₁ A₂ h), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem is_algebraic_of_subalgebra_inclusion {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K]
    [Algebra R₂ K] (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsAlgebraic A₁ x) : IsAlgebraic A₂ x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hf : Function.Injective (subalgebraInclusion2 A₁ A₂ h) := fun a b hab => by
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  refine ⟨p.map (subalgebraInclusion2 A₁ A₂ h), (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  exact hpx

theorem is_transcendence_basis_over_bot3 {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T := by
  obtain ⟨hind, halg⟩ := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.1 hT
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨?_, ?_⟩
  · refine algebraicIndependent_iff.2 fun p hp => ?_
    obtain ⟨c, rfl⟩ := exists_rat_poly_of_bot_poly p
    rw [aeval_map_bot_equiv] at hp
    rw [algebraicIndependent_iff.1 hind c hp, map_zero]
  · exact ⟨fun x => is_algebraic_of_subalgebra_inclusion _ _ (fun y hy => mem_adjoin_bot_of_mem_adjoin_rat hy)
      (halg.isAlgebraic x)⟩

theorem fg_top_over_bot_of_adjoin_eq_top {ι : Type} [Fintype ι] (y : ι → K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  classical
  refine ⟨Finset.univ.image y, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hy]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem valuation_eq_one_of_le_one_of_inv_le_one2 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (h1 : v x ≤ 1) (h2 : v x⁻¹ ≤ 1) (hx : x ≠ 0) : v x = 1 := by
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h : v (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc v x * v x⁻¹ ≤ v x * 1 := mul_le_mul_right h2 _
      _ < 1 := by rwa [mul_one]
  rw [mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ h

theorem det_mem_valuation_subring6 {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem clear {n : ℕ} (T : Fin n → K) (q : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K))
    (hq : Prime q) (R : Subalgebra ℚ K)
    (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K),
      ¬ q ∣ b ∧ x * aeval T b = aeval T a)
    (x : K) (hx : IsIntegral R x) :
    ∃ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K), ¬ q ∣ c ∧
      IsIntegral (Algebra.adjoin ℚ (Set.range T)) (aeval T c * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  choose A Control hBAux hAB using fun k => (hR (p.coeff k : K)).1 (p.coeff k).2
  obtain ⟨N, hN⟩ : ∃ N, p.natDegree = N := ⟨_, rfl⟩
  refine ⟨∏ k ∈ Finset.range (N + 1), Control k, ?_, ?_⟩
  · rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact hBAux k hk
  set c := ∏ k ∈ Finset.range (N + 1), Control k with hcEq
  have hcR : aeval T c ∈ R := (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  set s : R := ⟨aeval T c, hcR⟩
  have hRoot5 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R K) (s := s) hpx
  have hMon : ((p.scaleRoots s).map (algebraMap R K)).Monic :=
    ((Polynomial.monic_scaleRoots_iff s).2 hp).map _
  have hlift : (p.scaleRoots s).map (algebraMap R K) ∈
      Polynomial.lifts (algebraMap (Algebra.adjoin ℚ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, map_mul, map_pow, hN]
    suffices h : (p.coeff k : K) * aeval T c ^ (N - k) ∈ Algebra.adjoin ℚ (Set.range T) from
      ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy k N with hk | hk | hk
    · have hsplit : (p.coeff k : K) * aeval T c =
          aeval T (A k * ∏ j ∈ (Finset.range (N + 1)).erase k, Control j) := by
        have hc : c = Control k * ∏ j ∈ (Finset.range (N + 1)).erase k, Control j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (by omega))).symm
        rw [hc, map_mul, ← mul_assoc, hAB k, map_mul]
      obtain ⟨e, he⟩ : ∃ e, N - k = e + 1 := ⟨N - k - 1, by omega⟩
      rw [he, pow_succ', ← mul_assoc, hsplit]
      exact mul_mem (aeval_bot_mem_adjoin_range T _) (pow_mem (aeval_bot_mem_adjoin_range T c) e)
    · rw [hk, Nat.sub_self, pow_zero, mul_one, ← hN, hp.coeff_natDegree]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨Q, hQ, -, hQ2⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hMon
  refine ⟨Q, hQ2, ?_⟩
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_map]
  exact hRoot5


theorem fg_top_over_bot_of_fg (h : (⊤ : IntermediateField ℚ K).FG) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hS]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem map_aeval_of_subsingleton_hom {L R σ : Type} [Field L] [CommRing R] [Algebra R K] [Algebra R L]
    [Subsingleton (R →+* L)] (ι : K →+* L) (τ : σ → K) (H : MvPolynomial σ R) :
    ι (aeval τ H) = aeval (ι ∘ τ) H := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl

theorem is_integral_of_map_integral {L : Type} [Field L] [CharZero L] {n : ℕ} (ι : K →+* L)
    (τ : Fin n → K) (x : K) (hx : IsIntegral (ring (ι ∘ τ)) (ι x)) :
    IsIntegral (ring τ) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : ring τ →+* L := ι.comp (algebraMap (ring τ) K)
  have hlift : p.map (algebraMap (ring (ι ∘ τ)) L) ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    have hc : ((p.coeff k : L)) ∈ (ring τ).map ι.toRatAlgHom := by
      have h1 : (p.coeff k : L) ∈ Algebra.adjoin ℚ (Set.range (ι ∘ τ)) := (p.coeff k).2
      have h2 : Set.range (ι ∘ τ) = ι.toRatAlgHom '' Set.range τ := by
        rw [Set.range_comp]; rfl
      rwa [h2, Algebra.adjoin_image] at h1
    obtain ⟨y, hy, hyx⟩ := hc
    exact ⟨⟨y, hy⟩, by simpa [f] using hyx⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hp.map _)
  refine ⟨q, hqm, ι.injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  change Polynomial.eval₂ f (ι x) q = 0
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact hpx

theorem aeval_mem_valuation_subring15 {σ : Type} (O : ValuationSubring K) (τ : σ → K) (hτ : ∀ i, τ i ∈ O)
    (H : MvPolynomial σ ℤ) : aeval τ H ∈ O := by
  rw [aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => by simpa using intCast_mem O (H.coeff i)) hτ

theorem valuation_eq_one_iff_ne_zero_mem_inv_mem2 (O : ValuationSubring K) (x : K) :
    O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨hx, (O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    exact valuation_eq_one_of_le_one_of_inv_le_one2 O.valuation ((O.valuation_le_one_iff _).2 h1) ((O.valuation_le_one_iff _).2 h2) hx

theorem transfer {L : Type} [Field L] [CharZero L] (ι : K →+* L) (O : ValuationSubring K)
    (O' : ValuationSubring L) (h : ∀ x, ι x ∈ O' ↔ x ∈ O) (x : K) :
    (O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1) ∧ (O'.valuation (ι x) = 1 ↔ O.valuation x = 1) ∧
    (O'.valuation (ι x) < 1 ↔ O.valuation x < 1) := by
  have h1 : O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1 := by
    rw [O'.valuation_le_one_iff, O.valuation_le_one_iff, h]
  have h2 : O'.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    rw [valuation_eq_one_iff_ne_zero_mem_inv_mem2, valuation_eq_one_iff_ne_zero_mem_inv_mem2, ← map_inv₀, h, h, map_ne_zero]
  refine ⟨h1, h2, ?_⟩
  simp only [lt_iff_le_and_ne, ne_eq, h1, h2]

theorem eq_one_of_mul_eq_one_of_le_one6 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

theorem alg_of_size_mono2 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (polynomial_bound_properties2 _ Empty g g' P P).1 h hb, h0⟩

theorem has_point_expansion_mono3 {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g') (hz : HasBoundedFieldGenerators g z) :
    HasBoundedFieldGenerators g' z := by
  obtain ⟨h1, h2, k, hk, w, hw, hg⟩ := hz
  exact ⟨h1, h2.trans h, k, hk.trans h, w, fun l => alg_of_size_mono2 h (hw l), hg⟩

theorem valuation_aeval_le_coord_pow_total_degree {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end section_span_from_pole_bounds

theorem section_span_from_pole_bounds : SectionSpanFromPoleBounds := by
  intro hDBound3 hML hDL G G' hLift2 hEstimates hB2 hKeyIneq s n P hP
  obtain ⟨hBs, point_count_hypotheses_is_formula, hms, hCs⟩ := hP
  have hG : Good G := hLift2.1
  obtain ⟨C0, hCNonneg⟩ := P.nonempty
  have hCLog : C0 ∈ P.log := P.sub hCNonneg
  obtain ⟨DynamicalCorrespondence, hHFZero, hHFBound, hHFSpec⟩ := (hB2 s n C0.Y (hCs C0 hCLog).1).1
  have hns : n ≤ G s := hBs.2.1.trans (hG.lowerTail s).le
  obtain ⟨Hc, hHeightNonneg16, hHcBound, -, hHcSpec⟩ := hKeyIneq (G s) n hns
  have hMAux8 : Size2.ArithmeticSizeBounds G := hEstimates.1
  have hPowAux4 : ∀ C ∈ P.log, (∀ i, AlgOfSize2 (G s) C.Y.τ (C.t i)) ∧
      AlgOfSize2 (G s) C.Y.τ (C.a)⁻¹ := by
    intro C hC
    obtain ⟨hYAux6, htF, haS⟩ := hCs C hC
    let E : IndependentParameterField := IndependentParameterField.mk (K := C.Y.K) (τ := Fin n) C.Y.τ hYAux6.1
    exact ⟨fun i => _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.alg_of_size_mono2
      (hG.lowerTail s).le (htF.2 i), (hMAux8 E s C.a C.a haS haS).2.2.2.1⟩
  have hInitial6 : ∀ C ∈ P.log, ∀ O : ValuationSubring C.Y.K, (∀ l, C.Y.τ l ∈ O) →
      ∀ x, AlgOfSize2 (G s) C.Y.τ x → O.valuation (aeval C.Y.τ Hc * x) ≤ 1 := by
    intro C _ O hO x hx
    have := hHcSpec C.Y O x hx 1 le_rfl (fun l => (O.valuation_le_one_iff _).2 (hO l))
    rwa [one_pow] at this
  have hCoeffZeroTest : C0.a ≠ 0 := P.ne C0 hCLog
  have hMapEq9 : ∀ C : Extension5 P.B, ∀ {R : Type} [CommRing R] [Algebra R P.B.K] [Algebra R C.Y.K]
      [Subsingleton (R →+* C.Y.K)] (c : MvPolynomial (Fin n) R),
      C.ι (aeval P.B.τ c) = aeval C.Y.τ c := by
    intro C R _ _ _ _ c
    rw [_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.map_aeval_of_subsingleton_hom, C.map]
  have hint : ∀ f, P.IsGlobalSection 1 f →
      IsIntegral (ring P.B.τ) (aeval P.B.τ (Hc * DynamicalCorrespondence) ^ (P.m + 1) * f) := by
    intro f hf
    simp only [SectionProblem.IsGlobalSection, mul_one, pow_one] at hf
    by_contra hρ
    have hRhoBound2 : ¬ IsIntegral (ring C0.Y.τ) (C0.ι (aeval P.B.τ (Hc * DynamicalCorrespondence) ^ (P.m + 1) * f)) := by
      intro h
      apply hρ
      refine _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.is_integral_of_map_integral C0.ι P.B.τ _ ?_
      rwa [C0.map]
    have hTB := _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.is_transcendence_basis_over_bot3
      C0.Y.basis
    obtain ⟨q, v, R, B, e, hq, hvRho, hvAux, hR, hB, -, hMatVec, hunit⟩ :=
      hDBound3 C0.Y.K ⊥ (_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.fg_top_over_bot_of_fg C0.Y.fg) n
        C0.Y.τ hTB _ (fun h => hRhoBound2 (_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.is_integral_of_subalgebra_inclusion2
          _ _ (fun x hx =>
            _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.mem_adjoin_rat_of_mem_adjoin_bot hx) h))
    obtain ⟨q', rfl⟩ := _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.exists_rat_poly_of_bot_poly q
    have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin n)
      (_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.ratEquivBot (K := C0.Y.K)))).1 hq
    set O := v.valuationSubring with hODef
    have hE := v.isEquiv_valuation_valuationSubring
    have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
    have hR2 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
      hMatVec x ((hB x).2 (_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.is_integral_of_mem_subalgebra8 R hx))
    have haAux11 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        aeval C0.Y.τ c ∈ R :=
      fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
    have hEvalValLeOne : ∀ c : MvPolynomial (Fin n) ℚ, v (aeval C0.Y.τ c) ≤ 1 := fun c => by
      rw [← _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.aeval_map_bot_equiv]
      exact hR2 _ (haAux11 _)
    have hBaseEvalVal : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        ¬ MvPolynomial.mapEquiv (Fin n)
          (_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.ratEquivBot (K := C0.Y.K)) q' ∣ c →
        v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      have hNonzero : aeval C0.Y.τ c ≠ 0 := by
        intro h0
        apply hc
        rw [algebraicIndependent_iff.1 hTB.1 c h0]
        exact dvd_zero _
      have hinv : (aeval C0.Y.τ c)⁻¹ ∈ R :=
        (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ hNonzero]⟩
      exact _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.valuation_eq_one_of_le_one_of_inv_le_one2 v
        (hR2 _ (haAux11 c)) (hR2 _ hinv) hNonzero
    have hEvalValEqOne : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      rw [← _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.aeval_map_bot_equiv]
      exact hBaseEvalVal _ (by rwa [map_dvd_iff])
    have hcont : ContainsRationalsAndCoordinates O C0.Y.τ := by
      refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
      · have h : (r : C0.Y.K) = aeval C0.Y.τ (MvPolynomial.C r) := by
          rw [aeval_C]
          exact (eq_ratCast (algebraMap ℚ C0.Y.K) r).symm
        rw [h]
        exact hEvalValLeOne _
      · have h : C0.Y.τ j = aeval C0.Y.τ (MvPolynomial.X j : MvPolynomial (Fin n) ℚ) :=
          (aeval_X _ _).symm
        rw [h]
        exact hEvalValLeOne _
    have hPrimeValLtOne : O.valuation (aeval C0.Y.τ q') < 1 := by
      rw [_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.aeval_map_bot_equiv] at hvAux
      exact hE.lt_one_iff_lt_one.1 hvAux
    have hUnitOfNotDvd : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → O.valuation (aeval C0.Y.τ c) = 1 :=
      fun c hc => hE.eq_one_iff_eq_one.1 (hEvalValEqOne c hc)
    have hRhoMembership : C0.ι (aeval P.B.τ (Hc * DynamicalCorrespondence) ^ (P.m + 1) * f) ∉ O := by
      rw [hmem]
      exact not_le.2 hvRho
    apply hRhoMembership
    have hFactorLower : ∀ Y : DifferentialField n, ∀ H : MvPolynomial (Fin n) ℤ,
        aeval Y.τ H = aeval Y.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
      fun Y H => (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
    have hLeOne2 : ∀ H : MvPolynomial (Fin n) ℤ, O.valuation (aeval C0.Y.τ H) ≤ 1 := fun H =>
      (O.valuation_le_one_iff _).2
        (_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.aeval_mem_valuation_subring15 O _ hcont.2 H)
    by_cases hCoeffAbs : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) (Hc * DynamicalCorrespondence)
    ·
      set Package := O.comap C0.ι with hProdNonneg2
      have hm0 : ∀ x, C0.ι x ∈ O ↔ x ∈ Package := fun x => ValuationSubring.mem_comap.symm
      have hQNonneg : ∀ r : ℚ, (r : P.B.K) ∈ Package := fun r => by
        rw [← hm0, map_ratCast]; exact hcont.1 r
      obtain ⟨C, hC, implication2, hCoverValuation, hcomap⟩ := P.cover Package hQNonneg
      have hHalfBound : ∀ x, C.ι x ∈ implication2 ↔ x ∈ Package := fun x => by
        rw [← hcomap, ValuationSubring.mem_comap]
      have translate_zero_self := _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.transfer C0.ι Package O hm0
      have sum_trace_mul_eq_trace_mul_map := _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.transfer
          C.ι Package implication2 hHalfBound
      have hvComp2 : ContainsRationalsAndCoordinates implication2 C.Y.τ := by
        refine ⟨hCoverValuation.1, fun j => ?_⟩
        rw [← congrFun C.map j, Function.comp_apply, hHalfBound, ← hm0]
        rw [← Function.comp_apply (f := C0.ι), C0.map]
        exact hcont.2 j
      have hValPrimeLt : implication2.valuation (aeval C.Y.τ q') < 1 := by
        rw [← hMapEq9 C q']
        refine (sum_trace_mul_eq_trace_mul_map _).2.2.2 ((translate_zero_self _).2.2.1 ?_)
        rw [hMapEq9 C0 q']
        exact hPrimeValLtOne
      have hCoprimeVal : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c →
          implication2.valuation (aeval C.Y.τ c) = 1 := by
        intro c hc
        rw [← hMapEq9 C c]
        refine (sum_trace_mul_eq_trace_mul_map _).2.1.2 ((translate_zero_self _).2.1.1 ?_)
        rw [hMapEq9 C0 c]
        exact hUnitOfNotDvd c hc
      obtain ⟨hDivEq7, hLogTwo⟩ := (hDL n C.Y implication2).1 q' hq' hvComp2 hValPrimeLt hCoprimeVal
      obtain ⟨u, hu⟩ := hf.1 C hC implication2 hDivEq7 hCoverValuation
      have hcBound3 := hInitial6 C hC implication2 hvComp2.2 _ (hPowAux4 C hC).2
      have hValProductLe : implication2.valuation (aeval C.Y.τ q') * implication2.valuation (placeVolumeSum C.Y.D u) ≤ 1 := by
        rw [← map_mul]; exact (implication2.valuation_le_one_iff _).2 (hLogTwo u)
      obtain ⟨r, hr⟩ := hCoeffAbs
      have hr1 : implication2.valuation (aeval C.Y.τ r) ≤ 1 := by
        rw [implication2.valuation_le_one_iff, aeval_def]
        exact MvPolynomial.eval₂_mem (fun i _ => by simpa using hvComp2.1 (r.coeff i)) hvComp2.2
      have hu2 : implication2.valuation (aeval C.Y.τ DynamicalCorrespondence) ≤ 1 := (implication2.valuation_le_one_iff _).2
        (_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.aeval_mem_valuation_subring15
            implication2 _ hvComp2.2 DynamicalCorrespondence)
      have hHAux3 : implication2.valuation (aeval C.Y.τ (Hc * DynamicalCorrespondence)) ≤ implication2.valuation (aeval C.Y.τ q') := by
        rw [hFactorLower C.Y, hr, map_mul, map_mul]
        exact mul_le_of_le_one_right' hr1
      have hCSpec : C.a ≠ 0 := P.ne C hC
      have hmid : implication2.valuation (aeval C.Y.τ (Hc * DynamicalCorrespondence)) * implication2.valuation (C.ι f) ≤
          implication2.valuation (aeval C.Y.τ Hc * (C.a)⁻¹) * implication2.valuation (C.a * C.ι f) := by
        rw [← map_mul, ← map_mul]
        have he : aeval C.Y.τ Hc * (C.a)⁻¹ * (C.a * C.ι f) = aeval C.Y.τ Hc * C.ι f := by
          field_simp
        rw [he, map_mul, map_mul, map_mul]
        exact mul_le_mul' (mul_le_of_le_one_right' hu2) le_rfl
      rw [hm0, ← hHalfBound, ← implication2.valuation_le_one_iff, map_mul C.ι, map_pow C.ι, hMapEq9 C (Hc * DynamicalCorrespondence),
        map_mul implication2.valuation, map_pow implication2.valuation]
      calc implication2.valuation (aeval C.Y.τ (Hc * DynamicalCorrespondence)) ^ (P.m + 1) * implication2.valuation (C.ι f)
          = implication2.valuation (aeval C.Y.τ (Hc * DynamicalCorrespondence)) ^ P.m *
            (implication2.valuation (aeval C.Y.τ (Hc * DynamicalCorrespondence)) * implication2.valuation (C.ι f)) := by
            rw [pow_succ, mul_assoc]
        _ ≤ implication2.valuation (aeval C.Y.τ q') ^ P.m *
            (1 * implication2.valuation (placeVolumeSum C.Y.D u) ^ P.m) :=
            mul_le_mul' (pow_le_pow_left' hHAux3 _) (hmid.trans (mul_le_mul' hcBound3 hu))
        _ = (implication2.valuation (aeval C.Y.τ q') * implication2.valuation (placeVolumeSum C.Y.D u)) ^ P.m := by
            rw [one_mul, mul_pow]
        _ ≤ 1 := pow_le_one' hValProductLe _
    ·
      have hOneLeH : O.valuation (aeval C0.Y.τ (Hc * DynamicalCorrespondence)) = 1 := by
        rw [hFactorLower]; exact hUnitOfNotDvd _ hCoeffAbs
      rw [map_mul, map_mul] at hOneLeH
      have hHcOne : O.valuation (aeval C0.Y.τ Hc) = 1 :=
        _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.eq_one_of_mul_eq_one_of_le_one6
            (hLeOne2 Hc) (hLeOne2 DynamicalCorrespondence) hOneLeH
      have hValHF : O.valuation (aeval C0.Y.τ DynamicalCorrespondence) = 1 :=
        _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.eq_one_of_mul_eq_one_of_le_one6
            (hLeOne2 DynamicalCorrespondence) (hLeOne2 Hc)
          (by rw [mul_comm]; exact hOneLeH)
      obtain ⟨hDivEq2, -⟩ := (hDL n C0.Y O).1 q' hq' hcont hPrimeValLtOne hUnitOfNotDvd
      have hPos12 : ∀ i, C0.t i ∈ O := by
        intro i
        have := hInitial6 C0 hCLog O hcont.2 _ ((hPowAux4 C0 hCLog).1 i)
        rwa [map_mul, hHcOne, one_mul, O.valuation_le_one_iff] at this
      have hInvAux5 : O.valuation (C0.a)⁻¹ ≤ 1 := by
        have := hInitial6 C0 hCLog O hcont.2 _ (hPowAux4 C0 hCLog).2
        rwa [map_mul, hHcOne, one_mul] at this
      obtain ⟨u, hu1, hMain3⟩ := hf.2 C0 hCNonneg O hDivEq2 ⟨hcont.1, hPos12⟩
      have hDerivative := hHFSpec O hcont hValHF
      have hDivMem : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
        rw [hmem, map_div₀, hy, div_one]
        exact (hmem _).1 hx
      have hAux : ∀ z ∈ B, v z = 1 → ∀ j, C0.Y.D j z / z ∈ O := by
        intro z hz hLt j
        obtain ⟨c, hc, hint⟩ := _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.clear C0.Y.τ _ hq
          R hR z ((hB z).1 hz)
        have hc1 := hBaseEvalVal c hc
        have hzBound7 : v (aeval C0.Y.τ c * z) = 1 := by rw [map_mul, hc1, hLt, one_mul]
        have h1 : C0.Y.D j (aeval C0.Y.τ c * z) ∈ O := hDerivative _ hint j
        have h2 : C0.Y.D j (aeval C0.Y.τ c) ∈ O :=
          hDerivative _ (_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.is_integral_of_mem_subalgebra8 _
            (_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.aeval_bot_mem_adjoin_range C0.Y.τ c)) j
        have hcNeZero : aeval C0.Y.τ c ≠ 0 := fun h => by simp [h] at hc1
        have hzAux12 : z ≠ 0 := fun h => by simp [h] at hLt
        have auxiliaryBlockCompatibility : C0.Y.D j z / z = C0.Y.D j (aeval C0.Y.τ c * z) / (aeval C0.Y.τ c * z) -
            C0.Y.D j (aeval C0.Y.τ c) / aeval C0.Y.τ c := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          field_simp
          ring
        rw [auxiliaryBlockCompatibility]
        exact sub_mem (hDivMem _ _ h1 hzBound7) (hDivMem _ _ h2 hc1)
      have hentry : ∀ j i, C0.Y.D j (u i) / u i ∈ O := by
        intro j i
        have huOne2 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu1 i)
        obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) huOne2
        have hbNeZero : b ≠ 0 := fun h => by simp [h] at hvb
        have hva : v a = 1 := by rw [← hab, map_mul, huOne2, hvb, one_mul]
        have hy : u i = a / b := (eq_div_iff hbNeZero).2 hab
        have auxiliaryBlockCompatibility : C0.Y.D j (u i) / u i = C0.Y.D j a / a - C0.Y.D j b / b := by
          have hane : a ≠ 0 := fun h => by simp [h] at hva
          rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          field_simp
        rw [auxiliaryBlockCompatibility]
        exact sub_mem (hAux a ha hva j) (hAux b hb hvb j)
      have hvProp : O.valuation (placeVolumeSum C0.Y.D u) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (_root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.det_mem_valuation_subring6 O _
          fun j i => hentry j i)
      rw [← O.valuation_le_one_iff, map_mul C0.ι, map_pow C0.ι, hMapEq9 C0 (Hc * DynamicalCorrespondence),
        map_mul O.valuation, map_pow O.valuation, map_mul (aeval C0.Y.τ), map_mul O.valuation,
        hHcOne, hValHF, one_mul, one_pow, one_mul]
      have he : C0.ι f = (C0.a)⁻¹ * (C0.a * C0.ι f) := by field_simp
      rw [he, map_mul]
      calc O.valuation (C0.a)⁻¹ * O.valuation (C0.a * C0.ι f)
          ≤ 1 * O.valuation (placeVolumeSum C0.Y.D u) ^ P.m := mul_le_mul' hInvAux5 hMain3
        _ ≤ 1 := by rw [one_mul]; exact pow_le_one' hvProp _
  have hkStep : ∀ C : Extension5 P.B, ∀ k, C.Y.τ k = C.ι (P.B.τ k) := fun C k => (congrFun C.map k).symm
  set E := P.m * (Hc * DynamicalCorrespondence).totalDegree + DynamicalCorrespondence.totalDegree + G (G s) with hEEq
  have hdc : Hc.totalDegree ≤ G^[2] s := hHcBound.1
  have hdu : DynamicalCorrespondence.totalDegree ≤ G^[1] s := hHFBound.1
  have hHLe : (Hc * DynamicalCorrespondence).totalDegree ≤ G^[3] s :=
    (totalDegree_mul _ _).trans (hG.val_add_le hdc (hG.up hdu (by norm_num)))
  have hCubeLe : P.m ≤ G^[3] s := hms.trans (hG.le_growth_iterate 3 s)
  have hEThree : E ≤ G^[6] s :=
    hG.val_add_le (hG.val_add_le (hG.val_prod_le_add hCubeLe hHLe) (hG.up hdu (by norm_num)))
      (hG.up (show G (G s) ≤ G^[2] s from le_rfl) (by norm_num))
  set s' := G^[6] s with hs'
  have hinf : ∀ f, P.IsGlobalSection 1 f → ∀ l O, IsCoordinatePole P.B.τ l O →
      aeval P.B.τ (Hc * DynamicalCorrespondence) ^ (P.m + 1) * f / P.B.τ l ^ s' ∈ O := by
    intro f hf l O hO
    simp only [SectionProblem.IsGlobalSection, mul_one, pow_one] at hf
    have hQ : ∀ r : ℚ, (r : P.B.K) ∈ O := (hO 0).1.1
    obtain ⟨C, hC, implication2, hCoverValuation, hcomap⟩ := P.cover O hQ
    have hHalfBound : ∀ x, C.ι x ∈ implication2 ↔ x ∈ O := fun x => by
      rw [← hcomap, ValuationSubring.mem_comap]
    have tr := _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.transfer C.ι O implication2 hHalfBound
    have hz2 : C.ι ∘ Function.update P.B.τ l (P.B.τ l)⁻¹ =
        Function.update C.Y.τ l (C.Y.τ l)⁻¹ := by
      funext k
      by_cases hk : k = l
      · subst hk; simp [hkStep C]
      · simp [Function.update_of_ne hk, hkStep C]
    have hAI : IsCoordinatePole C.Y.τ l implication2 := by
      show ∀ h, IsBoundedCoordinateValuation h implication2 (Function.update C.Y.τ l (C.Y.τ l)⁻¹) l
      rw [← hz2]
      intro h
      obtain ⟨⟨-, hcBound3⟩, hlt, huAux⟩ := hO h
      refine ⟨⟨hCoverValuation.1, fun j => (hHalfBound _).2 (hcBound3 j)⟩, (tr _).2.2.2 hlt, fun c hcb hcd => ?_⟩
      rw [← _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.map_aeval_of_subsingleton_hom]
      exact (tr _).2.1.2 (huAux c hcb hcd)
    obtain ⟨hDivEq7, hLogTwo⟩ := (hDL n C.Y implication2).2.1 l hAI
    obtain ⟨u, hu⟩ := hf.1 C hC implication2 hDivEq7 hCoverValuation
    have hLBound2 : implication2.valuation (placeVolumeSum C.Y.D u) ≤ 1 := (implication2.valuation_le_one_iff _).2 (hLogTwo u)
    obtain ⟨⟨-, hZero⟩, hAuxBound15, -⟩ := hAI 0
    have hTauAux15 : ∀ k, k ≠ l → C.Y.τ k ∈ implication2 := fun k hk => by
      simpa [Function.update_of_ne hk] using hZero k
    have hTauNonneg : C.Y.τ l ≠ 0 := C.Y.basis.1.ne_zero l
    have hlt' : implication2.valuation (C.Y.τ l)⁻¹ < 1 := by simpa using hAuxBound15
    set T := implication2.valuation (C.Y.τ l) with hT
    have hT1 : 1 ≤ T := le_of_lt ((Valuation.one_lt_val_iff _ hTauNonneg).2 hlt')
    have hBounded3 : ∀ k, implication2.valuation (C.Y.τ k) ≤ T := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      · exact ((implication2.valuation_le_one_iff _).2 (hTauAux15 k hk)).trans hT1
    have hcBound3 := hHcSpec C.Y implication2 _ (hPowAux4 C hC).2 T hT1 hBounded3
    have hH := _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.valuation_aeval_le_coord_pow_total_degree
        implication2 C.Y.τ l hTauAux15 hT1
      (Hc * DynamicalCorrespondence)
    have hValuationAux7 := _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.valuation_aeval_le_coord_pow_total_degree implication2 C.Y.τ l hTauAux15 hT1
      DynamicalCorrespondence
    have hCSpec : C.a ≠ 0 := P.ne C hC
    have auxiliaryBlockCompatibility : C.ι (aeval P.B.τ (Hc * DynamicalCorrespondence) ^ (P.m + 1) * f) =
        aeval C.Y.τ (Hc * DynamicalCorrespondence) ^ P.m * aeval C.Y.τ DynamicalCorrespondence * (aeval C.Y.τ Hc * (C.a)⁻¹) *
          (C.a * C.ι f) := by
      rw [map_mul C.ι, map_pow C.ι, hMapEq9 C (Hc * DynamicalCorrespondence), map_mul (aeval C.Y.τ)]
      field_simp
      ring
    have hVal2 : implication2.valuation (C.ι (aeval P.B.τ (Hc * DynamicalCorrespondence) ^ (P.m + 1) * f)) ≤ T ^ E := by
      rw [auxiliaryBlockCompatibility, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ (T ^ (Hc * DynamicalCorrespondence).totalDegree) ^ P.m * T ^ DynamicalCorrespondence.totalDegree * T ^ G (G s) * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hH _) hValuationAux7) hcBound3)
              (hu.trans (pow_le_one' hLBound2 _))
        _ = T ^ E := by
            rw [mul_one, ← pow_mul, ← pow_add, ← pow_add, hEEq, Nat.mul_comm P.m]
    rw [← hHalfBound, map_div₀, map_pow, ← hkStep C l, ← implication2.valuation_le_one_iff, map_div₀, map_pow]
    have hpos : 0 < T ^ s' := lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT1)
    exact (div_le_one₀ hpos).2 (hVal2.trans (pow_le_pow_right₀ hT1 hEThree))
  have hScaleBound18 : HasBoundedFieldGenerators s' P.B.τ :=
    _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.has_point_expansion_mono3 (hG.le_growth_iterate 6 s) hBs
  obtain ⟨N, e, he, hSpan⟩ := (hB2 s' n P.B hScaleBound18).2.1
  have hIterateG : G s' = G^[7] s := (Function.iterate_succ_apply' G 6 s).symm
  have hc0 : aeval P.B.τ (Hc * DynamicalCorrespondence) ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply mul_ne_zero hHeightNonneg16 hHFZero
    have := (injective_iff_map_eq_zero _).1 P.B.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have hErrorBound : Bounded2 (G (G s) + G s) (Hc * DynamicalCorrespondence) :=
    (polynomial_bound_properties2 (Fin n) Empty _ _ Hc DynamicalCorrespondence).2.2.2.2.2.2.1 hHcBound hHFBound
  have hHp := (polynomial_bound_properties2 (Fin n) Empty (G (G s) + G s) 0 (Hc * DynamicalCorrespondence)
      (Hc * DynamicalCorrespondence)).2.2.2.2.2.2.2.1
    hErrorBound (P.m + 1)
  have hAtomCount2 : (P.m + 1) * (G (G s) + G s) ≤ G s' := by
    rw [hIterateG]
    have h1 : P.m + 1 ≤ G^[1] s := by
      have := hG.lowerTail s; simp only [Function.iterate_one]; omega
    refine hG.up (i := 4) (hG.val_prod_le_add (hG.up (i := 1) h1 (by norm_num))
      (hG.val_add_le (show G (G s) ≤ G^[2] s from le_rfl)
        (hG.up (i := 1) (show G s ≤ G^[1] s from le_rfl) (by norm_num)))) (by norm_num)
  have hBLe : Bounded2 (G s') ((Hc * DynamicalCorrespondence) ^ (P.m + 1)) :=
    (polynomial_bound_properties2 (Fin n) Empty _ _ ((Hc * DynamicalCorrespondence) ^ (P.m + 1)) ((Hc *
        DynamicalCorrespondence) ^ (P.m + 1))).1 hAtomCount2 hHp
  obtain ⟨one_le_I_two, -⟩ := P.one
  let hCastNonneg2 : IndependentParameterField := IndependentParameterField.mk (K := P.B.K) (τ := Fin n) P.B.τ hBs.1
  have hTauLe5 : ∀ k, AlgOfSize2 (G s') P.B.τ (P.B.τ k) := fun k =>
    _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.alg_of_size_mono2
      (hG.1 (hG.le_growth_iterate 6 s))
      ((hMAux8 hCastNonneg2 s (P.y one_le_I_two) (P.y one_le_I_two) (point_count_hypotheses_is_formula.2 one_le_I_two)
          (point_count_hypotheses_is_formula.2 one_le_I_two)).2.2.2.2.1 k)
  have hResult2 : Size2.QuotientClosure G := hEstimates.2.1
  set c := aeval P.B.τ (Hc * DynamicalCorrespondence) ^ (P.m + 1) with hcEq
  have hc' : c ≠ 0 := pow_ne_zero _ hc0
  refine ⟨N, fun i => e i * c⁻¹, ⟨he.1.trans ?_, fun i => ?_⟩, ?_⟩
  · rw [hIterateG]; exact hLift2.le (i := 7) le_rfl (by norm_num)
  · let w : Option (Fin n) → P.B.K := fun o => o.elim (e i) P.B.τ
    have hw : ∀ o, AlgOfSize2 (G s') hCastNonneg2.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact hTauLe5 k
    have hq : QuotOfSize2 (G s') w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some ((Hc * DynamicalCorrespondence) ^ (P.m + 1)), ?_,
        (polynomial_bound_properties2 (Fin n) (Option (Fin n)) (G s') 0 ((Hc * DynamicalCorrespondence) ^ (P.m + 1))
          ((Hc * DynamicalCorrespondence) ^ (P.m + 1))).2.2.2.2.2.2.2.2.2.1 hBLe some, ?_, ?_⟩
      · have h1 := (polynomial_bound_properties2 (Option (Fin n)) Empty 0 0 0 0).2.2.1 none
        exact (polynomial_bound_properties2 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.lowerTail s'; omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, hcEq] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) ((Hc * DynamicalCorrespondence) ^ (P.m + 1)) = c := by
          simp [w, Function.comp_def, hcEq]
        rw [this]; simp [w]; field_simp
    have := (hResult2 hCastNonneg2 (G s') (Option (Fin n))).1 w (e i * c⁻¹) hw hq
    refine _root_.ArithmeticCore.MilnorWood2.Cone.section_span_from_pole_bounds.alg_of_size_mono2 ?_ this
    rw [hIterateG]
    exact hLift2.le (i := 8) (show G (G^[7] s) ≤ G^[8] s from
      (Function.iterate_succ_apply' G 7 s).symm.le) (by norm_num)
  · intro f hf
    have hx := hSpan (c * f) (hint f hf) (hinf f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end ArithmeticCore.MilnorWood2.Cone
