/- Reading edition
Proves the unit height step by combining monotonicity of algebraic size, point expansions
from geodesic profiles, and valuation estimates for derivation determinants of unit
families in valuation subrings.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace unit_height_step2

theorem alg_of_size_mono2 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (polynomial_bound_properties2 (Option τ) Empty g g' H 0).1 h hb, he⟩

theorem has_bounded_field_generators_mono {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : HasBoundedFieldGenerators g z) : HasBoundedFieldGenerators g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => alg_of_size_mono2 h (hw l), hgen⟩

theorem has_point_expansion_of_frame {d s : ℕ} (X : DifferentialFieldPresentation d) (hy : X.StructuralData s X.y) : HasBoundedFieldGenerators s X.τ := by
  have hinj : Function.Injective X.T := fun i j h =>
    X.basis.1.injective (show X.y (X.T i) = X.y (X.T j) by rw [h])
  have hT := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at hT
  exact ⟨X.basis.1, hT.trans hy.1, d + 2, hy.1, X.y, hy.2, X.top⟩

theorem log_jacobian_eq_jacobian_div_prod3 {K : Type} [Field K] [CharZero K] {n : ℕ} (D : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    placeVolumeSum D u = base_scale_input D u / ∏ i, u i := by
  unfold placeVolumeSum base_scale_input
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.of fun a i => (u i)⁻¹ * Matrix.transpose (Matrix.of fun i j => D j (u i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [h, Matrix.det_mul_row, Matrix.det_transpose, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_comm]

theorem valuation_log_jacobian_eq_of_units {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hu : ∀ i, O.valuation (u i) = 1) :
    O.valuation (placeVolumeSum D u) = O.valuation (base_scale_input D u) := by
  rw [log_jacobian_eq_jacobian_div_prod3, map_div₀, map_prod]
  simp [hu]

theorem jacobian_mem_of_derivation_stable {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O)
    (hu : ∀ l, u l ∈ O) : base_scale_input D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : base_scale_input D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem valuation_eq_one_of_mem_of_inv_mem6 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have ha := (O.valuation_le_one_iff x).2 h1
  have hb := (O.valuation_le_one_iff x⁻¹).2 h2
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have h : O.valuation x * O.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h' : O.valuation x * O.valuation x⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb) hlt
  rw [h] at h'
  exact lt_irrefl _ h'

theorem bounded_X_pow {σ : Type} (i : σ) {m g : ℕ} (h : m ≤ g) :
    Bounded2 g (MvPolynomial.X i ^ m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ Empty (m * 1) g (MvPolynomial.X i ^ m) 0).1 (by omega)
    ((polynomial_bound_properties2 σ Empty 1 1 (MvPolynomial.X i) 0).2.2.2.2.2.2.2.1
      ((polynomial_bound_properties2 σ Empty 1 1 0 0).2.2.1 i) m)

theorem bounded_c_one {σ : Type} (g : ℕ) : Bounded2 g (MvPolynomial.C 1 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ Empty g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

end unit_height_step2

open unit_height_step2 in
theorem unit_height_step2 : UnitHeightStep := by
  intro hRefinement hSC G G' hG hS hRb hSt s d m X b O u hy hm hb hO hu hunit hω
  have hGood := hG.1
  have hInd2 : ∀ k, s ≤ G^[k] s := fun k => hGood.le_growth_iterate k s
  have hn : X.n ≤ s := hu.1
  have hcard : ∀ k, Fintype.card (Fin X.n) ≤ G^[k] s := fun k => by
    rw [Fintype.card_fin]; exact hn.trans (hInd2 k)
  have hInputNeZero : base_scale_input (⇑X.D) u ≠ 0 := fun h => hω (by rw [log_jacobian_eq_jacobian_div_prod3, h, zero_div])
  obtain ⟨hind, D, hDStep, hchain⟩ := (hRefinement X.K X.n (⇑X.D) u).2 hInputNeZero
  have hUpdate := (hRefinement X.K X.n D u).1 hDStep
  obtain ⟨hStepBound15, hStepError⟩ := hRb s X.K X.n X.τ u (has_point_expansion_of_frame X hy) hind hu.2
  let E₀ : IndependentParameterField := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  have hMAux8 := hS.1
  have hBallMem := hS.2.1
  have hScoreEq := hS.2.2.2.2.2.2.2.1
  have hτ : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → AlgOfSize2 (G^[k] s) X.τ x →
      AlgOfSize2 (G^[k'] s) X.τ x :=
    fun hk hx => alg_of_size_mono2 (hGood.iterate_growth_le_tower hk le_rfl) hx
  have hU : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → AlgOfSize2 (G^[k] s) u x → AlgOfSize2 (G^[k'] s) u x :=
    fun hk hx => alg_of_size_mono2 (hGood.iterate_growth_le_tower hk le_rfl) hx
  have hHouseStep : ∀ {k : ℕ} {x : X.K}, AlgOfSize2 (G^[k] s) X.τ x → AlgOfSize2 (G^[k + 1] s) u x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (hStepError _ (hInd2 k) x).1 hx
  have toT : ∀ {k : ℕ} {x : X.K}, AlgOfSize2 (G^[k] s) u x → AlgOfSize2 (G^[k + 1] s) X.τ x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (hStepError _ (hInd2 k) x).2 hx
  have h0 : ∀ {x : X.K}, AlgOfSize2 s X.τ x → AlgOfSize2 (G^[0] s) X.τ x := fun hx => hx
  have hconst : ∀ k : ℤ, k.natAbs ≤ 2 ^ s → AlgOfSize2 (G^[1] s) X.τ (k : X.K) :=
    (hMAux8 E₀ s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
  have hBase4 : AlgOfSize2 (G^[1] s) X.τ (1 : X.K) := by
    simpa using hconst 1 (by simp [Nat.one_le_two_pow])
  have hEst : ∀ a i, AlgOfSize2 (G^[2] s) X.τ (X.D a (u i)) := by
    intro a i
    have hFrameCond : E₀.StructuralData (G^[1] s) fun l => X.D a (E₀.y l) := by
      refine ⟨hcard 1, hcard 1, fun l => ?_⟩
      change AlgOfSize2 (G^[1] s) X.τ (X.D a (X.τ l))
      rw [show X.D a (X.τ l) = _ from X.dual a l]
      split_ifs
      · exact hBase4
      · simpa using hconst 0 (by simp)
    rw [Function.iterate_succ_apply']
    exact hScoreEq E₀ (G^[1] s) (X.D a) (u i) hFrameCond (hτ (k := 0) (by norm_num) (hu.2 i))
  have hInvMem22 : ∀ i, AlgOfSize2 (G^[1] s) X.τ (u i)⁻¹ := fun i =>
    (hMAux8 E₀ s (u i) (u i) (hu.2 i) (hu.2 i)).2.2.2.1
  have hentry : ∀ a i, AlgOfSize2 (G^[3] s) X.τ (X.D a (u i) / u i) := by
    intro a i
    rw [div_eq_mul_inv, Function.iterate_succ_apply']
    exact (hMAux8 E₀ _ _ _ (hEst a i) (hτ (by norm_num) (hInvMem22 i))).2.1
  have hHouseDeriv : AlgOfSize2 (G^[4] s) X.τ (placeVolumeSum (⇑X.D) u) := by
    rw [Function.iterate_succ_apply']
    exact (hBallMem E₀ (G^[3] s) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i) (hcard 3)
      fun a i => hentry a i
  have hSubset27 : ∀ a c, AlgOfSize2 (G^[2] s) X.τ (X.y a - X.y c) := fun a c => by
    rw [sub_eq_add_neg, Function.iterate_succ_apply']
    exact (hMAux8 E₀ (G^[1] s) _ _ (hτ (k := 0) (k' := 1) (by norm_num) (hy.2 a))
      (show AlgOfSize2 (G^[1] s) X.τ (-X.y c) from
        (hMAux8 E₀ s (X.y c) (X.y c) (hy.2 c) (hy.2 c)).2.2.1)).1
  have hDiffInvAlg : ∀ a c, AlgOfSize2 (G^[3] s) X.τ (X.y a - X.y c)⁻¹ := fun a c => by
    rw [Function.iterate_succ_apply']
    exact (hMAux8 E₀ _ _ _ (hSubset27 a c) (hSubset27 a c)).2.2.2.1
  set ω := placeVolumeSum (⇑X.D) u with hOmega10
  have hGPrime : s ≤ G' s := hG.le (i := 0) le_rfl (by norm_num)
  by_cases hExists32 : ∃ x ∈ O, AlgOfSize2 (G (G^[7] s)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, hxMem21, hxs, j, hxj⟩ := hExists32
    right; left
    rw [← Function.iterate_succ_apply' G 7 s] at hxs
    have hxScale : AlgOfSize2 (G^[9] s) X.τ x := toT hxs
    obtain ⟨w, hw1, hwMem, hws⟩ : ∃ w, O.valuation w = 1 ∧ D j w = D j x ∧
        AlgOfSize2 (G^[10] s) X.τ w := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, hτ (by norm_num) hxScale⟩
      · have hValLtOne8 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 hxMem21) hx1
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ hValLtOne8, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (hMAux8 E₀ _ 1 x (hτ (k := 1) (by norm_num) hBase4) hxScale).1
    have hUnit3 : ∀ l, O.valuation (Function.update u j w l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hw1
      · simpa [hl] using hunit l
    have hUpdate6 : base_scale_input (⇑X.D) (Function.update u j w) = D j x * base_scale_input (⇑X.D) u := by
      rw [hchain (Function.update u j w), hUpdate j w, hwMem]
    have hCoeff2 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation ω < O.valuation (placeVolumeSum (⇑X.D) (Function.update u j w)) := by
      rw [hOmega10, valuation_log_jacobian_eq_of_units O _ hunit, valuation_log_jacobian_eq_of_units O _ hUnit3, hUpdate6, map_mul]
      have hpos : 0 < O.valuation (base_scale_input (⇑X.D) u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 hInputNeZero
      simpa using mul_lt_mul_of_pos_right hCoeff2 hpos
    refine ⟨Function.update u j w, ⟨hn.trans hGPrime, fun l => ?_⟩, hUnit3, hlt⟩
    rcases eq_or_ne l j with rfl | hl
    · simpa using alg_of_size_mono2 (hG.le le_rfl (by norm_num)) hws
    · simpa [hl] using alg_of_size_mono2 hGPrime (hu.2 l)
  ·
    push Not at hExists32
    by_cases hle : X.Le O m b u
    · exact Or.inl hle
    right; right
    have hlt : O.valuation ω ^ m < O.valuation b := not_le.1 (by simpa [DifferentialFieldPresentation.Le] using hle)
    have hBNeZero : b ≠ 0 := by
      rintro rfl
      simp at hlt
    have hBetaT2 : AlgOfSize2 (G^[4] s) X.τ b := hτ (k := 0) (by norm_num) hb
    have hIterPos : 1 ≤ G^[4] s := by have := hGood.add_le_iterate 4 s; omega
    have hc : AlgOfSize2 (G^[5] s) X.τ (ω ^ m * b⁻¹) := by
      rw [Function.iterate_succ_apply']
      refine (hBallMem E₀ (G^[4] s) (Fin 2)).1 ![ω, b] _ (fun l => by fin_cases l; exacts [hHouseDeriv, hBetaT2])
        ⟨MvPolynomial.X 0 ^ m, MvPolynomial.X 1 ^ 1, bounded_X_pow 0 (hm.trans (hInd2 4)),
          bounded_X_pow 1 hIterPos, by simpa using hBNeZero, ?_⟩
      simp
      field_simp
    have hl : AlgOfSize2 (G^[5] s) X.τ (ω ^ m)⁻¹ := by
      rw [Function.iterate_succ_apply']
      refine (hBallMem E₀ (G^[4] s) (Fin 1)).1 ![ω] _ (fun l => by fin_cases l; exact hHouseDeriv)
        ⟨MvPolynomial.C 1, MvPolynomial.X 0 ^ m, bounded_c_one _, bounded_X_pow 0 (hm.trans (hInd2 4)),
          by simpa using pow_ne_zero m hω, ?_⟩
      simp [hω]
    have hcU : AlgOfSize2 (G^[7] s) u (ω ^ m * b⁻¹) := hU (by norm_num) (hHouseStep hc)
    have hcb : ω ^ m * b⁻¹ * b = ω ^ m := inv_mul_cancel_right₀ hBNeZero _
    have hvc : O.valuation (ω ^ m * b⁻¹) < 1 := by
      by_contra hValLe26
      push Not at hValLe26
      have h' := mul_le_mul_left hValLe26 (O.valuation b)
      rw [one_mul, ← map_mul, hcb, map_pow] at h'
      exact absurd hlt (not_lt.2 h')
    have hc0 : ω ^ m * b⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hω) (inv_ne_zero hBNeZero)
    have hOu : ContainsRationalsAndCoordinates O u := ⟨hO.1.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', hDivEq2, hDifferentials, hdom⟩ := hSt (G^[7] s) X.K O X.n u D (ω ^ m * b⁻¹)
      (has_bounded_field_generators_mono (show G s ≤ G^[7] s from hGood.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) hStepBound15)
      hDStep hOu hc0 hcU hvc hExists32
    have hIntegralMem : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → AlgOfSize2 (G^[k] s) u x → x ∈ O → x ∈ O' :=
      fun hk hx hxMem21 => (hdom _ (hU hk hx)).1 hxMem21
    have hIntegralAux7 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → AlgOfSize2 (G^[k] s) u x →
        AlgOfSize2 (G^[k] s) u x⁻¹ → O.valuation x = 1 → O'.valuation x = 1 := by
      intro k x hk hx hxi h1
      have hx0 : x ≠ 0 := by rintro rfl; simp at h1
      refine valuation_eq_one_of_mem_of_inv_mem6 O' hx0 (hIntegralMem hk hx ((O.valuation_le_one_iff _).1 h1.le))
        (hIntegralMem hk hxi ((O.valuation_le_one_iff _).1 ?_))
      rw [map_inv₀, h1, inv_one]
    have hu' : ∀ i, O'.valuation (u i) = 1 := fun i =>
      hIntegralAux7 (k := 2) (by norm_num) (hU (by norm_num) (hHouseStep (h0 (hu.2 i)))) (hHouseStep (hInvMem22 i))
        (hunit i)
    have hIntegralO : X.Good O' := by
      refine ⟨⟨fun q => by simpa using hDivEq2.1 q, fun a => ?_⟩, fun a c hac => ?_⟩
      · exact hIntegralMem (k := 1) (by norm_num) (hHouseStep (h0 (hy.2 a))) (hO.1.2 a)
      · exact hIntegralAux7 (k := 4) (by norm_num) (hU (by norm_num) (hHouseStep (hSubset27 a c)))
          (hHouseStep (hDiffInvAlg a c)) (hO.2 a c hac)
    have hUIntegral : ContainsRationalsAndCoordinates O' u := ⟨hIntegralO.1.1, fun i => (O'.valuation_le_one_iff _).1 (hu' i).le⟩
    obtain ⟨I, hI⟩ := hSC X.K O' X.n u D hind hDStep hUIntegral hDifferentials
    refine ⟨O', (ω ^ m)⁻¹, ⟨u ∘ I, ⟨hUIntegral.1, fun i => hUIntegral.2 (I i)⟩,
      fun i => alg_of_size_mono2 hGPrime (hu.2 (I i)), hI⟩,
      alg_of_size_mono2 (hG.le le_rfl (by norm_num)) hl, ?_, ?_⟩
    · intro hbl
      have hc' := (hdom _ hcU).2 hvc
      have h1 : ω ^ m * b⁻¹ * (b * (ω ^ m)⁻¹) = 1 := by field_simp
      have h' := mul_le_of_le_one_right' (a := O'.valuation (ω ^ m * b⁻¹))
        ((O'.valuation_le_one_iff _).2 hbl)
      rw [← map_mul, h1, map_one] at h'
      exact lt_irrefl _ (lt_of_le_of_lt h' hc')
    · intro f hf
      obtain ⟨u'', hUImp, hLeAlpha⟩ := hf O' hDivEq2
      have hu'' := hUImp hIntegralO
      have hLow3 : O'.valuation (base_scale_input D u'') ≤ 1 := (O'.valuation_le_one_iff _).2
        (jacobian_mem_of_derivation_stable O' D hDifferentials fun l => (O'.valuation_le_one_iff _).1 (hu'' l).le)
      have hvol : O'.valuation (placeVolumeSum (⇑X.D) u'') ≤ O'.valuation ω := by
        rw [valuation_log_jacobian_eq_of_units O' _ hu'', hchain u'', map_mul, hOmega10, valuation_log_jacobian_eq_of_units O' _ hu']
        exact mul_le_of_le_one_left' hLow3
      have hf' : O'.valuation f ≤ O'.valuation ω ^ m :=
        le_trans (by simpa [DifferentialFieldPresentation.Le] using hLeAlpha) (pow_le_pow_left' hvol m)
      rw [← O'.valuation_le_one_iff]
      by_contra hgt
      push Not at hgt
      have hpos : 0 < O'.valuation (ω ^ m) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hω)
      have h' := mul_lt_mul_of_pos_right hgt hpos
      rw [one_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω), mul_one, map_pow] at h'
      exact absurd hf' (not_le.2 h')

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
