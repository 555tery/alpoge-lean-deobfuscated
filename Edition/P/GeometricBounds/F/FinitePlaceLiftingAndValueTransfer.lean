/- Reading edition
Lifts finite places outside a prescribed set through number field extensions and relates
their valuation rings and restriction powers to the simple root criterion.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField ArithmeticModel

section KernelLocalData
variable {E E₁ : Type} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra E E₁]

private theorem exists_finite_place_above (v : FinitePlace E) :
    ∃ v₁ : FinitePlace E₁, v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 E) (𝓞 E₁)) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨P, hP, hPEq2⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E₁)
    v.maximalIdeal.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hNonzero : P ≠ ⊥ := by
    rintro rfl
    apply v.maximalIdeal.ne_bot
    rw [← hPEq2]
    exact Ideal.comap_bot_of_injective _ hinj
  refine ⟨FinitePlace.mk ⟨P, hP, hNonzero⟩, ?_⟩
  rw [FinitePlace.maximalIdeal_mk]
  exact hPEq2

private theorem not_mem_places_above_of_restrict {F : Type} [Field F] [NumberField F] [Algebra F E] [Algebra F E₁]
    [IsScalarTower F E E₁] (S : Set (FinitePlace F)) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) (hWitness : v ∉ four_point_height_bound E S) :
    v₁ ∉ four_point_height_bound E₁ S := by
  rintro ⟨w, hw, hw'⟩
  exact hWitness ⟨w, hw, by rw [← h, Ideal.under_under]; exact hw'⟩

private theorem exists_pos_pow_of_place_above (hR : UniformizerAndRestrictionFacts) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) :
    ∃ k : ℕ, 0 < k ∧ ∀ y : E, v₁ (algebraMap E E₁ y) = v y ^ k := by
  obtain ⟨w, k, hk, ⟨w', hw', hw⟩, hPowBound8⟩ := (hR E₁ v₁).2 E
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  obtain rfl : w' = v :=
    (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hw.symm.trans h))
  exact ⟨k, hk, hPowBound8⟩
end KernelLocalData

section Integers
variable {L : Type} [Field L] [NumberField L]

private def finitePlaceValuationRing (v : FinitePlace L) : ValuationSubring L where
  carrier := {y | v y ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le v a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' y := by
    by_cases h : v y ≤ 1
    · exact Or.inl h
    · right
      show v y⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

private theorem mem_finite_place_valuation_ring (v : FinitePlace L) (y : L) : y ∈ finitePlaceValuationRing v ↔ v y ≤ 1 := Iff.rfl

private theorem valuation_eq_one_iff_place_eq_one (v : FinitePlace L) (y : L) :
    (finitePlaceValuationRing v).valuation y = 1 ↔ v y = 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hO : ∀ t, (finitePlaceValuationRing v).valuation t ≤ 1 ↔ v t ≤ 1 := fun t =>
    ((finitePlaceValuationRing v).valuation_le_one_iff t).trans (mem_finite_place_valuation_ring v t)
  constructor
  · intro h
    have h1 : v y ≤ 1 := (hO y).1 h.le
    have h2 : v y⁻¹ ≤ 1 := (hO y⁻¹).1 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    have hmul : v y * v y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]
    calc (1 : ℝ) = v y * v y⁻¹ := hmul.symm
      _ ≤ v y * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = v y := mul_one _
  · intro h
    have h1 := (hO y).2 h.le
    have h2 := (hO y⁻¹).2 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    calc (1 : _) = (finitePlaceValuationRing v).valuation y * (finitePlaceValuationRing v).valuation y⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      _ ≤ (finitePlaceValuationRing v).valuation y * 1 := by gcongr
      _ = _ := mul_one _
end Integers

theorem place_transfer_of_scaling_simple_root : GoodReductionFromPlaceFacts := by
  intro _ hScale2 hFirstStep hTransfer34 Q F E _ _ _ _ _ x x' S hL hM hG v hWitness hW
  obtain ⟨hPoint3, hExtensionSpec8, E₁, _, _, _, _, _, _, ν, hν, hx⟩ := hM
  obtain ⟨v₁, hv₁⟩ := exists_finite_place_above (E₁ := E₁) v
  obtain ⟨k, hk, hPowBound8⟩ := exists_pos_pow_of_place_above hFirstStep v v₁ hv₁
  have hPlaceExtension := not_mem_places_above_of_restrict S v v₁ hv₁ hWitness
  set ρ := algebraMap E E₁ with hρ
  have hValW : v₁ (Q.W : E₁) = 1 := by rw [← map_natCast ρ, hPowBound8, hW, one_pow]
  obtain ⟨-, -, hS⟩ := hScale2 Q E E₁ ρ x' ν hL hPoint3 hν
  obtain ⟨hsplit, -, -⟩ := hS hExtensionSpec8
  have hxRelation : algebraMap F E₁ ∘ x = Q.scale_transfer_props ν (ρ ∘ x') := hx
  rw [← hxRelation] at hsplit
  obtain ⟨μ, hμ, z₁, hz₁, hint, hδ, hAgreement⟩ := hG E₁ hsplit v₁ hPlaceExtension hValW
  set μ' := algebraMap F E₁ μ * ν with hScaleRewrite
  have hμ' : μ' ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hμ) hν
  have hScale9 : algebraMap F E₁ ∘ Q.scale_transfer_props μ x = Q.scale_transfer_props μ' (ρ ∘ x') := by
    funext q
    have hq := congrFun hxRelation q
    simp only [Function.comp_apply, System.scale_transfer_props] at hq ⊢
    rw [map_mul, map_zpow₀, hq, hScaleRewrite, mul_zpow, mul_assoc]
  rw [hScale9] at hz₁
  obtain ⟨hUnitHyp, -, hS₁⟩ := hScale2 Q E E₁ ρ x' μ' hL hPoint3 hμ'
  obtain ⟨-, hForms, -⟩ := hS₁ hExtensionSpec8
  rw [hForms] at hz₁
  obtain ⟨z, hz, rfl⟩ := hz₁
  set O := finitePlaceValuationRing v₁
  have hVal2 : ∀ y, O.valuation y = 1 ↔ v₁ y = 1 := valuation_eq_one_iff_place_eq_one v₁
  obtain ⟨⟨p, hpd, hp1⟩, hunit⟩ := hL.unit E₁ _ O hUnitHyp ((hVal2 _).2 hValW) _
    (by rw [hForms]; exact ⟨z, hz, rfl⟩)
    (fun q => (mem_finite_place_valuation_ring v₁ _).2 (hint q)) (by obtain ⟨l, hl⟩ := hδ; exact ⟨l, (hVal2 _).2 hl⟩)
  rw [hVal2] at hp1
  simp only at hp1 hint hAgreement hunit
  have hwp : 0 < Q.wt p := hL.weights.2.2 p hpd
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Q.wt p = n := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hwp.le).symm⟩
  have hnNonneg : n ≠ 0 := by rintro rfl; simp at hn; omega
  have hvSpec : v₁ (n : E₁) = 1 := by
    have hdvd : (n : ℤ) ∣ (Q.W : ℤ) := hn ▸ hL.weights.2.1 p hwp.ne'
    obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.1 hdvd
    have hna : IsNonarchimedean (v₁ : E₁ → ℝ) := FinitePlace.add_le v₁
    have h1 : v₁ (n : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    have h2 : v₁ (m : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    rw [hm, Nat.cast_mul, map_mul] at hValW
    refine le_antisymm h1 ?_
    by_contra hle
    have hlt := lt_of_not_ge hle
    have : v₁ (n : E₁) * v₁ (m : E₁) < 1 := by
      calc v₁ (n : E₁) * v₁ (m : E₁) ≤ v₁ (n : E₁) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ < 1 := by rw [mul_one]; exact hlt
    linarith
  refine ⟨z, hz, p, hpd, fun h0 => ?_, fun a ha => ?_⟩
  · rw [System.scale_transfer_props, Function.comp_apply, h0, map_zero, mul_zero, map_zero] at hp1
    exact zero_ne_one hp1
  set η := μ' * ρ a with hEtaDef
  have hEtaAux10 : η ^ n = Q.scale_transfer_props μ' (ρ ∘ z.2) p := by
    rw [System.scale_transfer_props, Function.comp_apply, ← ha, hn, zpow_natCast, zpow_natCast, hEtaDef, mul_pow, map_pow]
  have hEtaLe : v₁ η = 1 := by
    have h := hp1
    rw [← hEtaAux10, map_pow] at h
    exact (pow_eq_one_iff_of_nonneg (by positivity) hnNonneg).1 h
  have hEta : η ≠ 0 := fun h => by simp [h] at hEtaLe
  have hRho7 : ρ a ≠ 0 := by
    intro h; apply hEta; rw [hEtaDef, h, mul_zero]
  have hz' : ρ ∘ Q.scale_transfer_props a⁻¹ z.2 = Q.scale_transfer_props η⁻¹ (Q.scale_transfer_props μ' (ρ ∘ z.2)) := by
    funext q
    simp only [Function.comp_apply, System.scale_transfer_props, map_mul, map_zpow₀, map_inv₀]
    rw [hEtaDef, ← mul_assoc, ← mul_zpow]
    congr 2
    field_simp
  obtain ⟨l, hl⟩ := hunit η⁻¹ ((hVal2 _).2 (by rw [map_inv₀, hEtaLe, inv_one]))
  rw [hVal2] at hl
  have hScaleEq17 : ∀ q, v₁ (Q.scale_transfer_props η⁻¹ (Q.scale_transfer_props μ' (ρ ∘ z.2)) q) =
      v₁ (Q.scale_transfer_props μ' (ρ ∘ z.2) q) := by
    intro q
    show v₁ (η⁻¹ ^ Q.wt q * Q.scale_transfer_props μ' (ρ ∘ z.2) q) = _
    rw [map_mul, map_zpow₀, map_inv₀, hEtaLe, inv_one, one_zpow, one_mul]
  refine ⟨fun q => ?_, ⟨l, ?_⟩, ?_⟩
  · have h1 : v₁ (ρ (Q.scale_transfer_props a⁻¹ z.2 q)) ≤ 1 := by
      rw [show ρ (Q.scale_transfer_props a⁻¹ z.2 q) = (ρ ∘ Q.scale_transfer_props a⁻¹ z.2) q from rfl, hz', hScaleEq17]
      exact hint q
    rw [hPowBound8] at h1
    exact (pow_le_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  · have h1 : v₁ (ρ (aeval (Q.scale_transfer_props a⁻¹ z.2) (Q.δ z.1 l))) = 1 := by
      rw [hρ, ← MvPolynomial.aeval_algebraMap_apply, ← hρ, hz']
      exact hl
    rw [hPowBound8] at h1
    exact (pow_eq_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  have hc : Q.scale_transfer_props μ' (ρ ∘ z.2) p ∈ IntermediateField.adjoin F (Set.range (Q.scale_transfer_props μ' (ρ ∘ z.2))) :=
    IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  have hT : HasBaseFieldValues F v₁ (insert η (Set.range (Q.scale_transfer_props μ' (ρ ∘ z.2)))) := by
    refine hTransfer34 F E₁ v₁ _ η (Polynomial.X ^ n - Polynomial.C (Q.scale_transfer_props μ' (ρ ∘ z.2) p)) hAgreement
      (Polynomial.monic_X_pow_sub_C _ hnNonneg) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hnNonneg
      · rw [sub_zero]
        exact ⟨one_mem _, by rw [map_one]⟩
      · rw [zero_sub]
        exact ⟨neg_mem hc, by rw [map_neg_eq_map, hp1]⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, by rw [map_zero]; exact zero_le_one⟩
    · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hEtaAux10, sub_self]
    · rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, hEtaLe, one_pow,
        mul_one, hvSpec]
  intro b hb
  have hEtaAux11 : η ∈ IntermediateField.adjoin F (insert η (Set.range (Q.scale_transfer_props μ' (ρ ∘ z.2)))) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hμ0 : algebraMap F E₁ μ ≠ 0 := (map_ne_zero _).2 hμ
  have hMapEq12 : IsScalarTower.toAlgHom F E E₁ b ∈
      IntermediateField.adjoin F (insert η (Set.range (Q.scale_transfer_props μ' (ρ ∘ z.2)))) := by
    have hb' : IsScalarTower.toAlgHom F E E₁ b ∈ (IntermediateField.adjoin F
        (Set.range (Fin.append (Q.scale_transfer_props a⁻¹ x') (Q.scale_transfer_props a⁻¹ z.2)))).map (IsScalarTower.toAlgHom F E E₁) :=
      ⟨b, hb, rfl⟩
    rw [IntermediateField.adjoin_map] at hb'
    refine (IntermediateField.adjoin_le_iff.2 ?_) hb'
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · rw [Fin.append_left]
      have hq := congrFun hxRelation q
      simp only [Function.comp_apply, System.scale_transfer_props] at hq
      have hMapScale : IsScalarTower.toAlgHom F E E₁ (Q.scale_transfer_props a⁻¹ x' q) =
          η⁻¹ ^ Q.wt q * algebraMap F E₁ (μ ^ Q.wt q * x q) := by
        rw [IsScalarTower.toAlgHom_apply, System.scale_transfer_props, map_mul, map_mul, map_zpow₀, map_zpow₀, ← hρ, hq, map_inv₀,
          ← mul_assoc, ← mul_assoc, ← mul_zpow, ← mul_zpow]
        congr 2
        rw [hEtaDef, hScaleRewrite]
        field_simp
      rw [hMapScale]
      exact mul_mem (zpow_mem (inv_mem hEtaAux11) _) (IntermediateField.algebraMap_mem _ _)
    · rw [Fin.append_right]
      have hMapScaleZ : IsScalarTower.toAlgHom F E E₁ (Q.scale_transfer_props a⁻¹ z.2 q) =
          Q.scale_transfer_props η⁻¹ (Q.scale_transfer_props μ' (ρ ∘ z.2)) q := by
        rw [IsScalarTower.toAlgHom_apply, ← hρ]
        exact congrFun hz' q
      rw [hMapScaleZ]
      show η⁻¹ ^ Q.wt q * Q.scale_transfer_props μ' (ρ ∘ z.2) q ∈ _
      exact mul_mem (zpow_mem (inv_mem hEtaAux11) _)
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨q, rfl⟩))
  obtain ⟨c, hc⟩ := hT _ hMapEq12
  refine ⟨c, ?_⟩
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply F E E₁, ← hρ, hPowBound8, hPowBound8] at hc
  exact (pow_left_inj₀ (by positivity) (by positivity) hk.ne').1 hc

end ArithmeticCore.MilnorWood2.Cone
