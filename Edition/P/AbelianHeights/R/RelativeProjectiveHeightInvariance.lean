/- Reading edition
Counts extensions of complex embeddings to establish normalized height invariance and
deduces equality of relative logarithmic heights for projectively equivalent tuples over
number field extensions.
-/

module
public import P.AbelianHeights.C.ConeHeightAndThetaLiftingConditions

public section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module

section Extension

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K]

private lemma prod_infinite_places_eq_embeddings (F : Type) [Field F] [NumberField F]
    (f : InfinitePlace F → ℝ) :
    ∏ v : InfinitePlace F, f v ^ v.mult = ∏ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f v)
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  convert (InfinitePlace.card_filter_mk_eq v).symm

private lemma card_embedding_extensions_eq_finrank4 (ψ : L →+* ℂ) :
    Nat.card {φ : K →+* ℂ // φ.comp (algebraMap L K) = ψ} = finrank L K := by
  let := ψ.toAlgebra
  rw [← AlgHom.card L K ℂ, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun φ => AlgHom.mk φ.1 (fun r => by
        simpa [RingHom.algebraMap_toAlgebra] using RingHom.congr_fun φ.2 r)
      invFun := fun f => ⟨f.toRingHom, by
        ext r; simp [RingHom.algebraMap_toAlgebra]⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }

private lemma prod_comp_algebra_map_eq_prod_pow_finrank (g : (L →+* ℂ) → ℝ) :
    ∏ φ : K →+* ℂ, g (φ.comp (algebraMap L K)) = ∏ ψ : L →+* ℂ, g ψ ^ finrank L K := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : K →+* ℂ => φ.comp (algebraMap L K))
    (fun φ => g (φ.comp (algebraMap L K)))]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g ψ)
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  rw [← card_embedding_extensions_eq_finrank4 (K := K) ψ, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma prod_infinite_place_sup_algebra_map {ι : Type} (x : ι → L) :
    ∏ v : InfinitePlace K, (⨆ i, v (algebraMap L K (x i))) ^ v.mult =
      (∏ v : InfinitePlace L, (⨆ i, v (x i)) ^ v.mult) ^ finrank L K := by
  rw [prod_infinite_places_eq_embeddings K (fun v => ⨆ i, v (algebraMap L K (x i))),
    prod_infinite_places_eq_embeddings L (fun v => ⨆ i, v (x i)), ← Finset.prod_pow]
  simp only [InfinitePlace.apply]
  exact prod_comp_algebra_map_eq_prod_pow_finrank (K := K) (fun ψ => ⨆ i, ‖ψ (x i)‖)

end Extension

section Integral

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K]
  {ι : Type} [Finite ι]

omit [NumberField L] [NumberField K] in
private lemma coe_map_ringOfIntegers (a : 𝓞 L) :
    ((algebraMap (𝓞 L) (𝓞 K) a : 𝓞 K) : K) = algebraMap L K (a : L) := by
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

private lemma mul_height_algebra_map_of_integral (a : ι → 𝓞 L) (ha : a ≠ 0) :
    mulHeight (fun i => algebraMap L K (a i)) = mulHeight (fun i => (a i : L)) ^ finrank L K := by
  set b : ι → 𝓞 K := fun i => algebraMap (𝓞 L) (𝓞 K) (a i) with hbDef
  have hcoe : ∀ i, ((b i : 𝓞 K) : K) = algebraMap L K (a i) := fun i =>
    coe_map_ringOfIntegers (a i)
  have hb : b ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    refine Function.ne_iff.mpr ⟨i, fun h => hi ?_⟩
    have h' : ((b i : 𝓞 K) : K) = 0 := by simp [h]
    rw [hcoe] at h'
    exact_mod_cast (map_eq_zero _).mp h'
  have h1 := absNorm_mul_finprod_finitePlace_eq_one ha
  have h2 := absNorm_mul_finprod_finitePlace_eq_one hb
  have hSpan : Ideal.span (Set.range b) =
      (Ideal.span (Set.range a)).map (algebraMap (𝓞 L) (𝓞 K)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hSpan, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 K) K] at h2
  simp_rw [hcoe] at h2
  have hxL : (fun i => (a i : L)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hxK : (fun i => algebraMap L K (a i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    exact Function.ne_iff.mpr ⟨i, by rw [← hcoe]; simpa using hi⟩
  rw [NumberField.mulHeight_eq hxL, NumberField.mulHeight_eq hxK, mul_pow,
    prod_infinite_place_sup_algebra_map]
  congr 1
  set N : ℕ := (Ideal.span (Set.range a)).absNorm
  have hN : (N : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  refine mul_left_cancel₀ (pow_ne_zero (finrank L K) hN) ?_
  rw [← mul_pow, h1, one_pow]
  exact_mod_cast h2

end Integral

section ImportedGeneralCase

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K]
  {ι : Type} [Finite ι]

private lemma log_height_algebra_map (x : ι → L) :
    logHeight (fun i => algebraMap L K (x i)) = finrank L K * logHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨⟨c, hc⟩, hcx⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 L)) x
  have hScaledIntegral2 : ∀ i, ∃ r : 𝓞 L, algebraMap (𝓞 L) L r = c • x i := hcx
  choose a ha using hScaledIntegral2
  set c' : L := algebraMap (𝓞 L) L c with hcPrimeEq
  have hc' : c' ≠ 0 := by
    rw [hcPrimeEq, ← RingOfIntegers.coe_eq_algebraMap]
    exact_mod_cast nonZeroDivisors.ne_zero hc
  have hax : (fun i => (a i : L)) = c' • x := by
    funext i
    rw [RingOfIntegers.coe_eq_algebraMap, ha i, Algebra.smul_def]
    rfl
  have ha0 : a ≠ 0 := by
    intro h
    apply hx
    funext i
    have hi := congrFun hax i
    simp only [h, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
    simpa [hc'] using hi.symm
  have hK : (fun i => algebraMap L K (a i)) =
      algebraMap L K c' • fun i => algebraMap L K (x i) := by
    funext i
    have hi := congrFun hax i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, map_mul]
  have hKc : algebraMap L K c' ≠ 0 := (map_ne_zero _).mpr hc'
  rw [← logHeight_smul_eq_logHeight _ hKc, ← hK, ← logHeight_smul_eq_logHeight x hc', ← hax,
    logHeight_eq_log_mulHeight, mul_height_algebra_map_of_integral a ha0, Real.log_pow,
    logHeight_eq_log_mulHeight]

private lemma normalized_log_height_algebra_map (x : ι → L) :
    logHeight (fun i => algebraMap L K (x i)) / finrank ℚ K = logHeight x / finrank ℚ L := by
  rw [log_height_algebra_map, ← Module.finrank_mul_finrank ℚ L K]
  have h1 : (finrank L K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  push_cast
  field_simp

end ImportedGeneralCase

private lemma relativeLogHeight_eq_normalized_mul (L L' ι : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] [Finite ι] (w : ι → L') :
    relativeLogHeight3 L w = finrank ℚ L * (logHeight w / finrank ℚ L') := by
  unfold relativeLogHeight3
  rw [← Module.finrank_mul_finrank ℚ L L']
  have h1 : (finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  push_cast
  field_simp

theorem relative_log_height_projective : RelativeLogHeightProjectiveInvariance := by
  intro L L₁ L₂ ι ι' _ _ _ _ _ _ _ _ _ _ i₁ i₂ e w₁ w₂ κ _ hκ hw
  rw [relativeLogHeight_eq_normalized_mul, relativeLogHeight_eq_normalized_mul]
  congr 1
  let E₁ : IntermediateField ℚ ℂ := i₁.toRatAlgHom.fieldRange
  let E₂ : IntermediateField ℚ ℂ := i₂.toRatAlgHom.fieldRange
  let E : IntermediateField ℚ ℂ := E₁ ⊔ E₂
  have : FiniteDimensional ℚ E₁ :=
    (AlgEquiv.ofInjectiveField i₁.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ E₂ :=
    (AlgEquiv.ofInjectiveField i₂.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup E₁ E₂
  have : NumberField E := {}
  let f₁ : L₁ →+* E := i₁.codRestrict E fun x =>
    le_sup_left (a := E₁) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  let f₂ : L₂ →+* E := i₂.codRestrict E fun x =>
    le_sup_right (a := E₁) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  have h₁ : logHeight w₁ / finrank ℚ L₁ = logHeight (fun j => f₁ (w₁ j)) / finrank ℚ E := by
    let := f₁.toAlgebra
    exact (normalized_log_height_algebra_map w₁).symm
  have h₂ : logHeight w₂ / finrank ℚ L₂ = logHeight (fun j => f₂ (w₂ j)) / finrank ℚ E := by
    let := f₂.toAlgebra
    exact (normalized_log_height_algebra_map w₂).symm
  rw [h₁, h₂]
  congr 1
  have hf₁ : ∀ x, ((f₁ x : E) : ℂ) = i₁ x := fun _ => rfl
  have hf₂ : ∀ x, ((f₂ x : E) : ℂ) = i₂ x := fun _ => rfl
  rcases eq_or_ne w₂ 0 with rfl | hw₂
  · have hw₁ : w₁ = 0 := by
      funext j
      have := hw j
      simp only [Pi.zero_apply, map_zero, mul_zero] at this
      simpa using this
    subst hw₁
    simp
  obtain ⟨j', hj'⟩ := Function.ne_iff.mp hw₂
  set j := e.symm j'
  have hj : w₂ (e j) ≠ 0 := by simpa [j] using hj'
  have hi₂ : i₂ (w₂ (e j)) ≠ 0 := (map_ne_zero _).mpr hj
  set κ' : E := f₁ (w₁ j) / f₂ (w₂ (e j))
  have hκ' : (κ' : ℂ) = κ := by
    simp only [κ', IntermediateField.coe_div, hf₁, hf₂, hw j]
    field_simp
  have hKappaNe2 : κ' ≠ 0 := by
    intro h
    apply hκ
    rw [← hκ', h, IntermediateField.coe_zero]
  have heq : (fun j => f₁ (w₁ j)) = κ' • ((fun j' => f₂ (w₂ j')) ∘ e) := by
    funext k
    apply Subtype.val_injective
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [IntermediateField.coe_mul, hκ', hf₁, hf₂, hw k]
  rw [heq, logHeight_smul_eq_logHeight _ hKappaNe2, logHeight_comp_equiv]

end ArithmeticCore.AbelianHeights2
