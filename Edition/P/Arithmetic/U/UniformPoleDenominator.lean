/- Reading edition
Constructs a common denominator built from dehomogenised forms so that multiplying any
section by its power yields pole-bounded integral functions, using valuation estimates on
determinants and derivatives.
-/

import P.Arithmetic.H.HeightReductionStatements

noncomputable section

namespace ArithmeticCore.Brody2

open MvPolynomial NumberField Module Height V V.Vojta HeightTransfer2 Hyperbolic2 MilnorWood2.Cone MilnorWood2.CombinedExplicitBoundsForm


namespace PoleDenominator

open Polynomial in
theorem isIntegral_mul_of_monic {K F : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    (R : Subalgebra ℚ K) (A : Subalgebra F K) (a σ : K) (p : R[X]) (hp : p.Monic)
    (ha : p.eval₂ (algebraMap R K) a = 0)
    (hσ : σ ∈ A) (hc : ∀ k, σ * (p.coeff k : K) ∈ A) : IsIntegral A (σ * a) := by
  have hdeg : (p.map (algebraMap R K)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) p
  have hlift : (p.map (algebraMap R K)).scaleRoots σ ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots, Polynomial.coeff_map, hdeg]
    rcases lt_or_ge k p.natDegree with hk | hk
    · obtain ⟨j, hj⟩ : ∃ j, p.natDegree - k = j + 1 := ⟨p.natDegree - k - 1, by omega⟩
      rw [hj, pow_succ]
      refine ⟨⟨_, A.mul_mem (hc k) (A.pow_mem hσ j)⟩, ?_⟩
      change σ * (p.coeff k : K) * σ ^ j = (p.coeff k : K) * (σ ^ j * σ)
      ring
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      rcases eq_or_lt_of_le hk with h | h
      · rw [← h]
        have h1 : p.coeff p.natDegree = 1 := hp
        rw [h1, map_one]
        exact ⟨1, map_one _⟩
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]
        exact ⟨0, map_zero _⟩
  have hMon : ((p.map (algebraMap R K)).scaleRoots σ).Monic :=
    (monic_scaleRoots_iff σ).mpr (hp.map _)
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift hMon
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq]
  have h2 := scaleRoots_eval₂_mul (p := p.map (algebraMap R K)) (RingHom.id K) a σ
  simp only [RingHom.id_apply] at h2
  rw [Polynomial.eval, h2, ← Polynomial.eval, Polynomial.eval_map, ha, mul_zero]

theorem isIntegral_ring_of_bot {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (y : K)
    (h : IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)) y) :
    IsIntegral (ring τ) y := by
  have hle : ∀ z ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ), z ∈ ring τ := by
    intro z hz
    have hz' : z ∈ (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)).restrictScalars ℚ :=
      hz
    rw [Algebra.Subalgebra.restrictScalars_adjoin] at hz'
    refine SetLike.le_def.mp (sup_le ?_ le_rfl) hz'
    rintro _ ⟨w, rfl⟩
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp w.2
    change (w : K) ∈ ring τ
    rw [← hr]
    exact Subalgebra.algebraMap_mem _ r
  let φ : Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ) →+* ring τ :=
    { toFun := fun z => ⟨z, hle z z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  simpa using IsIntegral.map_of_comp_eq φ (RingHom.id K) rfl h

theorem det_mem_of_entries_mem4 {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (h : ∀ a b, A a b ∈ O) : A.det ∈ O := by
  have hA : A = O.subtype.mapMatrix (Matrix.of fun a b => (⟨A a b, h a b⟩ : O)) := by
    ext a b; rfl
  rw [hA, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a b => (⟨A a b, h a b⟩ : O))).2

theorem valuation_aeval_le_pow_of_total_degree_le {K : Type} [Field K] {σ : Type} [Fintype σ] (O : ValuationSubring K)
    (y : σ → K) (P : MvPolynomial σ ℤ) (N : ℕ) (hP : P.totalDegree ≤ N) (B : O.ValueGroup)
    (hB : 1 ≤ B) (hy : ∀ i, O.valuation (y i) ≤ B) : O.valuation (aeval y P) ≤ B ^ N := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [O.valuation_le_one_iff]
    simp
  have h2 : O.valuation (∏ i, y i ^ d i) ≤ B ^ N := by
    rw [map_prod]
    calc ∏ i, O.valuation (y i ^ d i) ≤ ∏ i, B ^ d i :=
          Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hy i) _
      _ = B ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ B ^ N := by
          refine pow_le_pow_right' hB ?_
          have := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          omega
  calc _ ≤ 1 * B ^ N := mul_le_mul' h1 h2
    _ = B ^ N := one_mul _

theorem aeval_smul_homogeneous4 {K : Type} [Field K] {N e : ℕ} (P : MvPolynomial (Fin N) ℤ)
    (hP : P.IsHomogeneous e) (c : K) (y : Fin N → K) :
    aeval (fun i => c * y i) P = c ^ e * aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hd)
  have : ∑ i, d i = e := by
    rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [this]
  ring

theorem aeval_ne_zero_of_algebraic_independent3 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  rw [map_zero]
  exact hτ (h.trans (map_zero _).symm)

theorem aeval_mem_adjoin_range3 {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ} (y : Fin n → K)
    (p : MvPolynomial (Fin n) F) : aeval y p ∈ Algebra.adjoin F (Set.range y) := by
  rw [← MvPolynomial.aeval_range]
  exact ⟨p, rfl⟩

abbrev toCoordinateData {M : ℕ} (X : ImportedHeightTransferSite M) : DifferentialField X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := fun i j => X.dual i j
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem volume_eq_place_volume_sum {M : ℕ} (X : ImportedHeightTransferSite M) (u : Fin X.n → X.K) :
    X.determinantValue u = MilnorWood2.placeVolumeSum (⇑(toCoordinateData X).D) u := by
  unfold ImportedHeightTransferSite.determinantValue MilnorWood2.placeVolumeSum
  rw [← Matrix.det_transpose]
  rfl

theorem exists_nonzero_coord_div_mem {M : ℕ} (X : ImportedHeightTransferSite M) (O : ValuationSubring X.K) :
    ∃ b, X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O := by
  obtain ⟨b, hb⟩ := Finite.exists_max (fun k => O.valuation (X.x k))
  have hb1 : 1 ≤ O.valuation (X.x b) := by simpa [X.one] using hb 0
  have hNonneg6 : X.x b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb1
    exact absurd hb1 (not_le.mpr zero_lt_one)
  refine ⟨b, hNonneg6, fun i => (O.valuation_le_one_iff _).mp ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hb i) zero_le

theorem valuation_pow_mul_le {K : Type} [Field K] (O : ValuationSubring K) (c f stageCost V : K) (m i : ℕ)
    (hxb : stageCost ≠ 0) (hV : V ≠ 0) (hF : f / (stageCost ^ i * V ^ m) ∈ O) (W : O.ValueGroup)
    (h1 : O.valuation (c * stageCost) ≤ W) (h2 : O.valuation (c * V) ≤ W) :
    O.valuation (c ^ (m + i) * f) ≤ W ^ (m + i) := by
  have : c ^ (m + i) * f = f / (stageCost ^ i * V ^ m) * ((c * stageCost) ^ i * (c * V) ^ m) := by
    field_simp
    ring
  rw [this, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * (W ^ i * W ^ m) :=
        mul_le_mul' ((O.valuation_le_one_iff _).mpr hF)
          (mul_le_mul' (pow_le_pow_left' h1 i) (pow_le_pow_left' h2 m))
    _ = W ^ (m + i) := by rw [one_mul, ← pow_add, add_comm]

theorem bounded_mono181 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem alg_of_size_mono2 {K : Type} [CommRing K] {n : ℕ} {y : Fin n → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono181 hb hg, hz⟩

theorem growth_succ_mul_le_of_lift {G G' : ℕ → ℕ} (h : Lift G G') (g e : ℕ) (he : e ≤ g) :
    G (g + 1) * (e + 2) ≤ G' g := by
  obtain ⟨⟨hmono, hG⟩, CanMatch⟩ := h
  have hControl4 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG b)
  have hsq : ∀ b, b * b ≤ G b := fun b => by
    have := hG b
    calc b * b ≤ (b + 2) ^ 2 := by nlinarith
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := this
  have hSelfLeIterate : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans ((Nat.le_add_right _ 2).trans (hControl4 _))
  have hMon : ∀ k a b, a ≤ b → G^[k] a ≤ G^[k] b := fun k => (hmono.iterate k)
  set y := G (G g)
  have h1 : G (g + 1) ≤ y := hmono ((Nat.le_add_right _ 1).trans (by have := hControl4 g; omega))
  have h2 : e + 2 ≤ y := by
    have := hControl4 g
    have := hControl4 (G g)
    have := hmono (show g ≤ G g by omega)
    omega
  have h3 : y * y ≤ G^[3] g := by
    have := hsq y
    simpa [Function.iterate_succ_apply', y] using this
  have h4 : G^[3] g ≤ G^[99] g := by
    have := hSelfLeIterate 96 (G^[3] g)
    rwa [← Function.iterate_add_apply] at this
  calc G (g + 1) * (e + 2) ≤ y * y := Nat.mul_le_mul h1 h2
    _ ≤ G' g := h3.trans (h4.trans (CanMatch g))

section finite

variable {M : ℕ} (X : ImportedHeightTransferSite M) (q : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K))
  (v : Valuation X.K (WithZero (Multiplicative ℤ))) (R wittMat : Subalgebra ℚ X.K)
  (hq : Prime q) (hind : AlgebraicIndependent (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T))
  (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
    ¬ q ∣ b ∧ x * aeval (X.x ∘ X.T) b = aeval (X.x ∘ X.T) a)
  (hB : ∀ x, x ∈ wittMat ↔ IsIntegral R x) (hMatVec : ∀ b ∈ wittMat, v b ≤ 1)
include hq hind hR hB hMatVec

theorem aeval_mem_valuation (p : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) :
    aeval (X.x ∘ X.T) p ∈ v.valuationSubring ∧
      (¬ q ∣ p → (aeval (X.x ∘ X.T) p)⁻¹ ∈ v.valuationSubring) := by
  have hRRestrict : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    hMatVec x ((hB x).mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : R))))
  refine ⟨(v.mem_valuationSubring_iff _).mpr (hRRestrict _ ((hR _).mpr ⟨p, 1, hq.not_dvd_one, by simp⟩)),
    fun hp => (v.mem_valuationSubring_iff _).mpr (hRRestrict _ ((hR _).mpr ⟨1, p, hp, ?_⟩))⟩
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (dvd_zero q)
  have : aeval (X.x ∘ X.T) p ≠ 0 := fun h => hp0 (hind (h.trans (map_zero _).symm))
  simp [this]

theorem deriv_mem_valuation_subring_of_mem (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (a : X.K) (ha : a ∈ wittMat) : X.D j a ∈ v.valuationSubring := by
  classical
  obtain ⟨p, hpPow, hpa⟩ := (hB a).mp ha
  have hSelection : ∀ k, ∃ α β : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ q ∣ β ∧ (p.coeff k : X.K) * aeval (X.x ∘ X.T) β = aeval (X.x ∘ X.T) α :=
    fun k => (hR _).mp (p.coeff k).2
  choose α β hβ hαβ using hSelection
  set S := ∏ k ∈ Finset.range (p.natDegree + 1), β k with hS4
  have hS : ¬ q ∣ S := by
    rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact hβ k hk
  set A := Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range (X.x ∘ X.T))
  have hSigmaAux4 : aeval (X.x ∘ X.T) S ∈ A := aeval_mem_adjoin_range3 _ _
  have hc : ∀ k, aeval (X.x ∘ X.T) S * (p.coeff k : X.K) ∈ A := by
    intro k
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · have : aeval (X.x ∘ X.T) S * (p.coeff k : X.K) = aeval (X.x ∘ X.T) (α k) *
          aeval (X.x ∘ X.T) (∏ l ∈ (Finset.range (p.natDegree + 1)).erase k, β l) := by
        rw [← hαβ k, hS4, ← Finset.mul_prod_erase _ _ hk, map_mul]
        ring
      rw [this]
      exact A.mul_mem (aeval_mem_adjoin_range3 _ _)
        (aeval_mem_adjoin_range3 _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)]
      simp
  have hint : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S * a) :=
    isIntegral_ring_of_bot _ _ (isIntegral_mul_of_monic R A a _ p hpPow hpa hSigmaAux4 hc)
  have hEvalIntegral : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S) :=
    isIntegral_ring_of_bot _ _ (isIntegral_algebraMap (x := (⟨_, hSigmaAux4⟩ : A)))
  have h1 := hD _ hint
  have h2 := hD _ hEvalIntegral
  obtain ⟨-, hSigmaMem6⟩ := aeval_mem_valuation X q v R wittMat hq hind hR hB hMatVec S
  have hSigmaMem6 := hSigmaMem6 hS
  have haMemO : a ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr (hMatVec a ha)
  have hS0 : S ≠ 0 := by rintro h; exact hS (h ▸ dvd_zero q)
  have hSigma : aeval (X.x ∘ X.T) S ≠ 0 := fun h => hS0 (hind (h.trans (map_zero _).symm))
  have : X.D j a = (aeval (X.x ∘ X.T) S)⁻¹ * (X.D j (aeval (X.x ∘ X.T) S * a) -
      a * X.D j (aeval (X.x ∘ X.T) S)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem hSigmaMem6 (sub_mem h1 (mul_mem haMemO h2))

theorem deriv_unit_mem (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ wittMat, ∃ b ∈ wittMat, v b = 1 ∧ x * b = a)
    (w : X.K) (hw : v w = 1) : X.D j w ∈ v.valuationSubring := by
  obtain ⟨a, ha, b, hb, hvb, hwb⟩ := hunit w hw
  have hNonneg6 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvb
    exact zero_ne_one hvb
  have hInvBMem : b⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvb, inv_one]
  have hWMem3 : w ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr hw.le
  have h1 := deriv_mem_valuation_subring_of_mem X q v R wittMat hq hind hR hB hMatVec j hD a ha
  have h2 := deriv_mem_valuation_subring_of_mem X q v R wittMat hq hind hR hB hMatVec j hD b hb
  have : X.D j w = b⁻¹ * (X.D j a - w * X.D j b) := by
    rw [← hwb, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem hInvBMem (sub_mem h1 (mul_mem hWMem3 h2))

theorem volume_mem_of_units
    (hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ wittMat, ∃ b ∈ wittMat, v b = 1 ∧ x * b = a)
    (u : Fin X.n → X.K) (hu : ∀ l, v.valuationSubring.valuation (u l) = 1) :
    MilnorWood2.placeVolumeSum (⇑X.D) u ∈ v.valuationSubring := by
  apply det_mem_of_entries_mem4
  intro a l
  simp only [Matrix.of_apply]
  have hvu : v (u l) = 1 := by
    have := (v.isEquiv_valuation_valuationSubring.eq_iff (r := u l) (s := 1)).mpr
      (by rw [hu, map_one])
    rwa [map_one] at this
  rw [div_eq_mul_inv]
  refine mul_mem (deriv_unit_mem X q v R wittMat hq hind hR hB hMatVec a (hD a) hunit (u l) hvu) ?_
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvu, inv_one]

end finite

section core

variable {M r : ℕ} (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (hInvJNonneg : Fin r) (E : ℕ)
  (DynamicalCorrespondence Hc : MvPolynomial (Fin X.n) ℤ)

abbrev den : X.K :=
  aeval (X.x ∘ X.T) DynamicalCorrespondence * aeval (X.x ∘ X.T) Hc ^ (E + 1) * aeval X.x (B hInvJNonneg)

theorem aeval_dehomogenise (hE : (B hInvJNonneg).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    aeval X.x (B hInvJNonneg) = X.x b ^ E * aeval (fun i => X.x i / X.x b) (B hInvJNonneg) := by
  conv_lhs => rw [show X.x = fun i => X.x b * (X.x i / X.x b) from funext fun i => by field_simp]
  exact aeval_smul_homogeneous4 _ hE _ _

theorem valuation_den_pow_mul_section_le (hE : (B hInvJNonneg).IsHomogeneous E) (O : ValuationSubring X.K) (hDivEq2 : IsDivisorial2 X.n O)
    (W : O.ValueGroup) (hMatrixH : O.valuation (aeval (X.x ∘ X.T) DynamicalCorrespondence) ≤ W)
    (hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ W)
    (hcSpec : ∀ b u, X.x b ≠ 0 → (∀ k, X.x k / X.x b ∈ O) → X.determinantValue u ≠ 0 →
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) →
        ∀ l, O.valuation (u l) = 1) → O.valuation (den X B hInvJNonneg E DynamicalCorrespondence Hc * X.determinantValue u) ≤ W ^ (E + 2))
    (m i : ℕ) (f : X.K) (hf : X.CoordinateDomination B m i f) :
    O.valuation (den X B hInvJNonneg E DynamicalCorrespondence Hc ^ (m + i) * f) ≤ (W ^ (E + 2)) ^ (m + i) := by
  obtain ⟨b, hNonneg6, hbO⟩ := exists_nonzero_coord_div_mem X O
  obtain ⟨u, hu0, hF, hSection⟩ := hf O b hDivEq2 hNonneg6 hbO
  refine valuation_pow_mul_le O _ f (X.x b) (X.determinantValue u) m i hNonneg6 hu0 hF _ ?_ (hcSpec b u hNonneg6 hbO hu0 hSection)
  have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B hInvJNonneg)) ≤ 1 := by
    have := valuation_aeval_le_pow_of_total_degree_le O (fun i => X.x i / X.x b) (B hInvJNonneg) _ le_rfl 1 le_rfl
      (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    rwa [one_pow] at this
  have : den X B hInvJNonneg E DynamicalCorrespondence Hc * X.x b = aeval (X.x ∘ X.T) DynamicalCorrespondence *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ (E + 1) * aeval (fun i => X.x i / X.x b) (B hInvJNonneg) := by
    rw [den, aeval_dehomogenise X B hInvJNonneg E hE b hNonneg6]
    ring
  rw [this, map_mul, map_mul, map_pow]
  calc _ ≤ W * W ^ (E + 1) * 1 := mul_le_mul' (mul_le_mul' hMatrixH (pow_le_pow_left' (hAx b) _)) hβ
    _ = W ^ (E + 2) := by rw [mul_one, ← pow_succ']

theorem den_eq_dehomogenised (hE : (B hInvJNonneg).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    den X B hInvJNonneg E DynamicalCorrespondence Hc = aeval (X.x ∘ X.T) DynamicalCorrespondence * aeval (X.x ∘ X.T) Hc *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ E * aeval (fun i => X.x i / X.x b) (B hInvJNonneg) := by
  rw [den, aeval_dehomogenise X B hInvJNonneg E hE b hb]
  ring

end core

end PoleDenominator

theorem PoleDenominator : PoleBoundReduction := by
  intro pole divisor G G' hlift hLiftAux27 bound clear g M r B e X hData4 hX hB
  obtain ⟨hInvJNonneg, hj0⟩ := hB
  have hM : M ≤ g := by have := hData4.1; omega
  have hind : AlgebraicIndependent ℚ (X.x ∘ X.T) := X.basis.1
  have hn : X.n ≤ M + 1 := by
    have hT : Function.Injective X.T := Function.Injective.of_comp hind.injective
    simpa using Fintype.card_le_of_injective X.T hT
  have hPointExpansion : HasBoundedFieldGenerators (g + 1) (PoleDenominator.toCoordinateData X).τ :=
    ⟨hind, by omega, M + 1, by omega, X.x,
      fun l => PoleDenominator.alg_of_size_mono2 (hX l) (by omega), X.top⟩
  obtain ⟨DynamicalCorrespondence, hHFZero, hHFBound, hMatrixH⟩ := (bound (g + 1) X.n (PoleDenominator.toCoordinateData X) hPointExpansion).1
  obtain ⟨Hc, hHeightNonneg16, hHcBound, -, hHEstimate⟩ := clear (g + 1) X.n (by omega)
  have hNondegFamilyProp : B hInvJNonneg ≠ 0 := by
    rintro h
    rw [h, map_zero] at hj0
    exact hj0 rfl
  have hE := (hData4.2.1 hInvJNonneg).1
  have hTowerLe : e hInvJNonneg ≤ g := by
    rw [← hE.totalDegree hNondegFamilyProp]
    exact (hData4.2.1 hInvJNonneg).2.1
  set E := e hInvJNonneg with hEEq
  have hNonneg : aeval (X.x ∘ X.T) Hc ≠ 0 := PoleDenominator.aeval_ne_zero_of_algebraic_independent3 hind hHeightNonneg16
  refine ⟨PoleDenominator.den X B hInvJNonneg E DynamicalCorrespondence Hc, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (PoleDenominator.aeval_ne_zero_of_algebraic_independent3 hind hHFZero) (pow_ne_zero _ hNonneg)) hj0
  intro m i f hf
  refine ⟨?_, ?_⟩
  · by_contra hni
    have hBoundAux4 : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T) := by
      refine ⟨hind.extendScalars _, fun s hs hsub => X.basis.2 s ?_ hsub⟩
      exact hs.restrictScalars (algebraMap ℚ (⊥ : IntermediateField ℚ X.K)).injective
    have hfg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
      apply IntermediateField.FG.of_restrictScalars (K := ℚ)
      rw [IntermediateField.restrictScalars_top]
      exact (PoleDenominator.toCoordinateData X).fg
    obtain ⟨q, v, R, wittMat, -, hq, hvRho, hvAux, hR, hB1, -, hMatVec, hunit⟩ :=
      pole X.K ⊥ hfg X.n (X.x ∘ X.T) hBoundAux4 _ (fun h => hni (PoleDenominator.isIntegral_ring_of_bot _ _ h))
    have heq := v.isEquiv_valuation_valuationSubring
    set ι := algebraMap ℚ (⊥ : IntermediateField ℚ X.K) with iota3
    have hIotaSmul : Function.Surjective ι := fun w =>
      ⟨IntermediateField.botEquiv ℚ X.K w, by
        rw [iota3, ← IntermediateField.botEquiv_symm, AlgEquiv.symm_apply_apply]⟩
    have hψ : Function.Bijective (MvPolynomial.map (σ := Fin X.n) ι) :=
      ⟨MvPolynomial.map_injective _ ι.injective, MvPolynomial.map_surjective _ hIotaSmul⟩
    set hPsiSpec3 := RingEquiv.ofBijective _ hψ
    obtain ⟨q', rfl⟩ := hψ.2 q
    have hq' : Prime q' := (MulEquiv.prime_iff hPsiSpec3).mp hq
    have haevalEq : ∀ p : MvPolynomial (Fin X.n) ℚ,
        aeval (X.x ∘ X.T) (MvPolynomial.map ι p) = aeval (X.x ∘ X.T) p := fun p =>
      MvPolynomial.aeval_map_algebraMap _ _ _
    have hnd : ∀ c, ¬ q' ∣ c → ¬ MvPolynomial.map ι q' ∣ MvPolynomial.map ι c := by
      intro c hc h
      apply hc
      have := map_dvd hPsiSpec3.symm h
      rwa [show MvPolynomial.map ι q' = hPsiSpec3 q' from rfl, show MvPolynomial.map ι c = hPsiSpec3 c from rfl,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at this
    have hpPow := fun p => PoleDenominator.aeval_mem_valuation X _ v R wittMat hq hBoundAux4.1 hR hB1 hMatVec p
    set O := v.valuationSubring
    have hMemO13 : ∀ k, (X.x ∘ X.T) k ∈ O := fun k => by simpa using (hpPow (MvPolynomial.X k)).1
    have hcont : ContainsRationalsAndCoordinates O (X.x ∘ X.T) := ⟨fun r' => by
      simpa using (hpPow (MvPolynomial.C (ι r'))).1, hMemO13⟩
    have hUnitOfNotDvd : ∀ c, ¬ q' ∣ c → O.valuation (aeval (X.x ∘ X.T) c) = 1 := by
      intro c hc
      obtain ⟨h1, h2⟩ := hpPow (MvPolynomial.map ι c)
      have h2 := h2 (hnd c hc)
      rw [haevalEq] at h1 h2
      rw [← O.valuation_le_one_iff] at h1 h2
      rw [map_inv₀] at h2
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
      have hx0 : aeval (X.x ∘ X.T) c ≠ 0 := fun h => hc0 (hind (h.trans (map_zero _).symm))
      exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff _).mpr hx0)).mp h2)
    have hStrictBound7 : O.valuation (aeval (X.x ∘ X.T) q') < 1 := by
      rw [← haevalEq]
      have := (heq.lt_iff_lt (x := aeval (X.x ∘ X.T) (MvPolynomial.map ι q')) (y := 1)).mp
        (by rwa [map_one])
      rwa [map_one] at this
    obtain ⟨hDivAux3, hDivFinite⟩ := (divisor X.n (PoleDenominator.toCoordinateData X) O).1 q' hq' hcont hStrictBound7 hUnitOfNotDvd
    have hDivGeneral := (divisor X.n (PoleDenominator.toCoordinateData X) O).2.2
    have hLeOne2 : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ 1 := fun k =>
      (O.valuation_le_one_iff _).mpr (hMemO13 k)
    have hValHF : O.valuation (aeval (X.x ∘ X.T) DynamicalCorrespondence) ≤ 1 := by
      simpa using PoleDenominator.valuation_aeval_le_pow_of_total_degree_le O _ DynamicalCorrespondence _ le_rfl 1 le_rfl hLeOne2
    have hA1 : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ 1 := by
      simpa using PoleDenominator.valuation_aeval_le_pow_of_total_degree_le O _ Hc _ le_rfl 1 le_rfl hLeOne2
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ 1 := fun k => by
      simpa using hHEstimate (PoleDenominator.toCoordinateData X) O (X.x k)
        (PoleDenominator.alg_of_size_mono2 (hX k) (by omega)) 1 le_rfl hLeOne2
    have key := PoleDenominator.valuation_den_pow_mul_section_le X B hInvJNonneg E DynamicalCorrespondence Hc hE O hDivAux3 1 hValHF hAx ?_ m i f hf
    · rw [one_pow, one_pow, O.valuation_le_one_iff] at key
      exact absurd ((v.mem_valuationSubring_iff _).mp key) (not_le.mpr hvRho)
    intro b u hNonneg6 hbO hu0 hSection
    rw [one_pow, PoleDenominator.volume_eq_place_volume_sum]
    have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B hInvJNonneg)) ≤ 1 := by
      simpa using PoleDenominator.valuation_aeval_le_pow_of_total_degree_le O (fun i => X.x i / X.x b) (B hInvJNonneg) _ le_rfl 1 le_rfl
        (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    have hden := PoleDenominator.den_eq_dehomogenised X B hInvJNonneg E DynamicalCorrespondence Hc hE b hNonneg6
    rw [hden]
    set A := aeval (X.x ∘ X.T) Hc
    set β := aeval (fun i => X.x i / X.x b) (B hInvJNonneg)
    set V := MilnorWood2.placeVolumeSum (⇑(PoleDenominator.toCoordinateData X).D) u
    by_cases hdvd : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) DynamicalCorrespondence
    · obtain ⟨r', hr'⟩ := hdvd
      have hEvalFactor3 : aeval (X.x ∘ X.T) DynamicalCorrespondence = aeval (X.x ∘ X.T) q' * aeval (X.x ∘ X.T) r' := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ, hr', map_mul]
      have hValRLeOne : O.valuation (aeval (X.x ∘ X.T) r') ≤ 1 := by
        rw [O.valuation_le_one_iff, ← haevalEq]
        exact (hpPow _).1
      have hqv : O.valuation (aeval (X.x ∘ X.T) q' * V) ≤ 1 :=
        (O.valuation_le_one_iff _).mpr (hDivFinite u)
      have : aeval (X.x ∘ X.T) DynamicalCorrespondence * A * (A * X.x b) ^ E * β * V =
          aeval (X.x ∘ X.T) q' * V * aeval (X.x ∘ X.T) r' * A * (A * X.x b) ^ E * β := by
        rw [hEvalFactor3]
        ring
      rw [this, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ 1 * 1 * 1 * 1 ^ E * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hqv hValRLeOne) hA1)
              (pow_le_pow_left' (hAx b) _)) hβ
        _ = 1 := by simp
    · have hu1 : O.valuation (aeval (X.x ∘ X.T) DynamicalCorrespondence) = 1 := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ]
        exact hUnitOfNotDvd _ hdvd
      have hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ O := fun j y hy =>
        hMatrixH O hcont hu1 y hy j
      have hreg := PoleDenominator.volume_mem_of_units X _ v R wittMat hq hBoundAux4.1 hR hB1 hMatVec hD hunit
      by_cases hc : ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1
      · have hWitness : O.valuation V ≤ 1 := (O.valuation_le_one_iff _).mpr (hreg u (hSection hc))
        rw [map_mul, map_mul, map_mul, map_mul, map_pow]
        calc _ ≤ 1 * 1 * 1 ^ E * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hValHF hA1)
                (pow_le_pow_left' (hAx b) _)) hβ) hWitness
          _ = 1 := by simp
      · push Not at hc
        have hBetaLt : O.valuation β < 1 := lt_of_le_of_ne hβ (hc hInvJNonneg)
        have hPiNeZero : (A * X.x b) ^ E * β ≠ 0 := by
          have : (A * X.x b) ^ E * β = A ^ E * aeval X.x (B hInvJNonneg) := by
            rw [PoleDenominator.aeval_dehomogenise X B hInvJNonneg E hE b hNonneg6]
            ring
          rw [this]
          exact mul_ne_zero (pow_ne_zero _ hNonneg) hj0
        have hValLtOne11 : O.valuation ((A * X.x b) ^ E * β) < 1 := by
          rw [map_mul, map_pow]
          calc _ ≤ 1 ^ E * O.valuation β := mul_le_mul' (pow_le_pow_left' (hAx b) _) le_rfl
            _ < 1 := by rw [one_pow, one_mul]; exact hBetaLt
        obtain ⟨u₀, hAux4, hle⟩ := hDivGeneral _ hPiNeZero hDivAux3 hValLtOne11
        have h2 : O.valuation ((A * X.x b) ^ E * β * V) ≤ 1 := by
          refine (hle u).trans ?_
          rw [pow_one]
          exact (O.valuation_le_one_iff _).mpr (hreg u₀ hAux4)
        have : aeval (X.x ∘ X.T) DynamicalCorrespondence * A * (A * X.x b) ^ E * β * V =
            aeval (X.x ∘ X.T) DynamicalCorrespondence * A * ((A * X.x b) ^ E * β * V) := by ring
        rw [this, map_mul, map_mul]
        calc _ ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' hValHF hA1) h2
          _ = 1 := by simp
  · intro l O hO
    obtain ⟨⟨-, hz⟩, hz4, -⟩ := hO 0
    have hTauNonneg : (X.x ∘ X.T) l ≠ 0 := by
      intro h
      exact (hind.transcendental l).ne_zero h
    have hTauCoord : 1 < O.valuation ((X.x ∘ X.T) l) := by
      rw [Function.update_self, map_inv₀] at hz4
      exact (inv_lt_one₀ ((Valuation.pos_iff _).mpr hTauNonneg)).mp hz4
    have hkStep : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ O.valuation ((X.x ∘ X.T) l) := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      have := hz k
      rw [Function.update_of_ne hk] at this
      exact ((O.valuation_le_one_iff _).mpr this).trans hTauCoord.le
    obtain ⟨hDivAux3, hDivPole⟩ := (divisor X.n (PoleDenominator.toCoordinateData X) O).2.1 l hO
    set commonBound := O.valuation ((X.x ∘ X.T) l) with hCoordValDef
    set N := G (g + 1) with hNSpec
    have hOneLeCoordVal : 1 ≤ commonBound := hTauCoord.le
    have hValHFPow : O.valuation (aeval (X.x ∘ X.T) DynamicalCorrespondence) ≤ commonBound ^ N :=
      PoleDenominator.valuation_aeval_le_pow_of_total_degree_le O _ DynamicalCorrespondence N hHFBound.1 commonBound hOneLeCoordVal hkStep
    have hAB : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ commonBound ^ N :=
      PoleDenominator.valuation_aeval_le_pow_of_total_degree_le O _ Hc N hHcBound.1 commonBound hOneLeCoordVal hkStep
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ commonBound ^ N := fun k =>
      hHEstimate (PoleDenominator.toCoordinateData X) O (X.x k) (PoleDenominator.alg_of_size_mono2 (hX k) (by omega))
        commonBound hOneLeCoordVal hkStep
    have key := PoleDenominator.valuation_den_pow_mul_section_le X B hInvJNonneg E DynamicalCorrespondence Hc hE O hDivAux3 (commonBound ^ N) hValHFPow hAx ?_ m i f hf
    · rw [← O.valuation_le_one_iff, map_div₀, map_pow]
      refine div_le_one_of_le₀ (key.trans ?_) zero_le
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      refine pow_le_pow_right' hOneLeCoordVal ?_
      have := PoleDenominator.growth_succ_mul_le_of_lift hlift g E hTowerLe
      rw [← hNSpec] at this
      exact Nat.mul_le_mul_right _ this
    · intro b u hNonneg6 hbO hu0 _
      have hvol : O.valuation (X.determinantValue u) ≤ 1 := by
        rw [PoleDenominator.volume_eq_place_volume_sum, O.valuation_le_one_iff]
        exact hDivPole u
      have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B hInvJNonneg)) ≤ 1 := by
        have := PoleDenominator.valuation_aeval_le_pow_of_total_degree_le O (fun i => X.x i / X.x b) (B hInvJNonneg) _ le_rfl 1 le_rfl
          (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
        rwa [one_pow] at this
      rw [PoleDenominator.den_eq_dehomogenised X B hInvJNonneg E DynamicalCorrespondence Hc hE b hNonneg6, map_mul, map_mul, map_mul, map_mul,
        map_pow]
      calc _ ≤ commonBound ^ N * commonBound ^ N * (commonBound ^ N) ^ E * 1 * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hValHFPow hAB)
              (pow_le_pow_left' (hAx b) _)) hβ) hvol
        _ = (commonBound ^ N) ^ (E + 2) := by rw [mul_one, mul_one, pow_add, mul_comm, sq]

end ArithmeticCore.Brody2
