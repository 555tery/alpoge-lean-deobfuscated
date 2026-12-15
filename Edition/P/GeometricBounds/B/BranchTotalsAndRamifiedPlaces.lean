/- Reading edition
Combines restriction properties of finite places, finiteness of ramification and a
logarithmic bound for primes dividing a positive integer to estimate branch totals.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open NumberField Module Real ArithmeticModel

section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private lemma unique_place_below {v : FinitePlace E} {w w' : FinitePlace F} (h : v ∈ four_point_height_bound E {w})
    (h' : v ∈ four_point_height_bound E {w'}) : w = w' := by
  obtain ⟨a, ha, hva⟩ := h
  obtain ⟨b, hb, hvb⟩ := h'
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hva.symm.trans hvb))

private lemma mem_places_above_iff_singleton {X : Set (FinitePlace F)} {v : FinitePlace E} :
    v ∈ four_point_height_bound E X ↔ ∃ w ∈ X, v ∈ four_point_height_bound E {w} := by
  simp [four_point_height_bound]

private lemma places_above_union (X Y : Set (FinitePlace F)) : four_point_height_bound E (X ∪ Y) =
    four_point_height_bound E X ∪ four_point_height_bound E Y := by
  ext v
  simp only [four_point_height_bound, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

private lemma abovePlaces_mono {X Y : Set (FinitePlace F)} (h : X ⊆ Y) : four_point_height_bound E X ⊆ four_point_height_bound E Y :=
  fun _ ⟨w, hw, e⟩ => ⟨w, h hw, e⟩

private lemma map_le_of_place_above (hR : UniformizerAndRestrictionFacts) {v : FinitePlace E} {w : FinitePlace F}
    (hWitness : v ∈ four_point_height_bound E {w}) {a b : F} (hab : w a ≤ w b) : v (algebraMap F E a) ≤ v (algebraMap F E b) := by
  obtain ⟨w', k, -, hv', hPowBound8⟩ := (hR E v).2 F
  obtain rfl := unique_place_below hv' hWitness
  rw [hPowBound8, hPowBound8]
  exact pow_le_pow_left₀ (apply_nonneg _ _) hab k

private lemma finite_ramified_places2 [IsGalois F E] :
    {w : FinitePlace F | ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal}.Finite := by
  obtain ⟨b, hImageMem20, hNonneg6⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 E))
  set t : 𝓞 F := RingOfIntegers.norm F b with htDef2
  have ht : t ≠ 0 := by
    intro h
    have h' : Algebra.norm F (b : E) = 0 := by
      rw [← RingOfIntegers.coe_norm, ← htDef2, h]
      rfl
    exact (Algebra.norm_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 hNonneg6)) h'
  refine (FinitePlace.hasFiniteMulSupport_int ht).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, Algebra.IsUnramifiedIn, not_forall] at hw
  obtain ⟨P, hP, hLiesOver6, hunr⟩ := hw
  have hdvd : P ∣ differentIdeal (𝓞 F) (𝓞 E) := dvd_differentIdeal_iff.2 hunr
  have hbData : b ∈ P := Ideal.le_of_dvd hdvd hImageMem20
  have htP : algebraMap (𝓞 F) (𝓞 E) t ∈ P := Ideal.mem_of_dvd P (RingOfIntegers.dvd_norm F b) hbData
  have hSlotAdd : t ∈ w.maximalIdeal.asIdeal := by
    rw [hLiesOver6.over]
    exact Ideal.mem_comap.2 htP
  rw [Function.mem_mulSupport, ← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact ((FinitePlace.norm_lt_one_iff_mem _ _ t).2 hSlotAdd).ne

private lemma finrank_mul_prime_sum_divisors_le (hA : Curves2.conductorSumLowerBound) {N : ℕ} (hN : 0 < N) :
    finrank F E * primeSum2 {w : FinitePlace F | w (N : F) ≠ 1} ≤ finrank ℚ E * log N := by
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hNoCurve : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
  have hle : ∀ {K : Type} [Field K] [NumberField K] (v : FinitePlace K), v (N : K) ≤ 1 := by
    intro K _ _ v
    rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 K) K) N]
    exact FinitePlace.norm_le_one K v.maximalIdeal (N : 𝓞 K)
  have hsum : ∑ᶠ v : FinitePlace E, -log (v (N : E)) = finrank ℚ E * log N := by
    rw [finsum_neg_distrib, ← Real.log_finprod (fun v => FinitePlace.pos_iff.2 hNoCurve),
      FinitePlace.prod_eq_inv_abs_norm hNoCurve, ← map_natCast (algebraMap ℚ E) N, Algebra.norm_algebraMap]
    simp [Real.log_inv, Real.log_pow]
  rw [← hsum]
  refine hA F E _ _ (FinitePlace.hasFiniteMulSupport hNF) ?_ ?_ ?_
  · intro v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (hle v))
  · refine (FinitePlace.hasFiniteMulSupport hNoCurve).subset fun v hWitness => ?_
    intro h1
    apply hWitness
    simp [h1]
  · intro w hw
    exact ⟨N, hNF, lt_of_le_of_ne (hle w) hw, fun v _ => by rw [map_natCast]⟩

end

theorem branch_totals_from_ramification : BranchTotalsFromRamification := by
  intro hP hSumHeight hA hR F E _ _ _ _ _ _ S N hS hN
  have hInd2 := (hP.2.2.1 F E).2.2
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ four_point_height_bound E {w} := by
    intro v
    have hWitness : v ∈ four_point_height_bound E (Set.univ : Set (FinitePlace F)) := (hP.2.2.1 F E).1 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := mem_places_above_iff_singleton.1 hWitness
    exact ⟨w, hw⟩
  choose below hbelow using hbelow
  choose exists_uniform_multiplier_of_lifts hValLeOne5 hValLtOne2 hPlaceAux4 hLift18 using fun w : FinitePlace F => (hR F w).1
  set HasBoundedEqualityExpansion : Set (FinitePlace F) := {w | w (N : F) ≠ 1} with hExceptionalDef
  set ten_pow_eight_le_T : Set (FinitePlace F) := S ∪ HasBoundedEqualityExpansion with hUnionDef2
  set IsRamanujanSystem : Set (FinitePlace F) :=
    {w | w ∉ ten_pow_eight_le_T ∧ ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal} with hRamifiedDef
  have hNBound : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hMulSupportFinite2 : HasBoundedEqualityExpansion.Finite := FinitePlace.hasFiniteMulSupport hNBound
  have hUnionFinite : ten_pow_eight_le_T.Finite := hS.union hMulSupportFinite2
  have hExceptionalFinite : IsRamanujanSystem.Finite := (finite_ramified_places2 (F := F) (E := E)).subset fun w hw => hw.2
  have hExceptionalDisjoint : Disjoint ten_pow_eight_le_T IsRamanujanSystem := Set.disjoint_left.2 fun w hw hw' => hw'.1 hw
  set ℓ : FinitePlace E → ℝ := fun v => IndexSet.logNorm2 (.inr v) with hEllDef
  have hℓ : ∀ v, 0 ≤ ℓ v := fun v => Real.log_natCast_nonneg _
  set A := four_point_height_bound E ten_pow_eight_le_T with hADef
  set B := four_point_height_bound E IsRamanujanSystem with hBDef
  have hSuppFinite : A.Finite := (hP.2.2.1 F E).2.1 ten_pow_eight_le_T hUnionFinite
  have hFinite6 : B.Finite := (hP.2.2.1 F E).2.1 IsRamanujanSystem hExceptionalFinite
  have hBelowExceptional : ∀ v ∈ B, below v ∈ IsRamanujanSystem := by
    intro v hWitness
    obtain ⟨w, hw, hvw⟩ := mem_places_above_iff_singleton.1 hWitness
    rwa [unique_place_below (hbelow v) hvw]
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.2 fun v hvAux7 hBMem => ?_
    obtain ⟨w, hw, hvw⟩ := mem_places_above_iff_singleton.1 hvAux7
    have := hBelowExceptional v hBMem
    rw [unique_place_below (hbelow v) hvw] at this
    exact this.1 hw
  have hK1 : ∀ (v : FinitePlace E) (a : F), v (algebraMap F E a) < 1 →
      v (algebraMap F E a) ≤ v (algebraMap F E (exists_uniform_multiplier_of_lifts (below v))) := by
    intro v a ha
    have h := hInd2 (below v) v (hbelow v) a
    have hwa : below v a < 1 :=
      lt_of_le_of_ne (h.1.1 ha.le) fun h1 => ha.ne (h.2.2 h1)
    exact map_le_of_place_above hR (hbelow v) (hLift18 _ a hwa)
  have hK2 : ∀ (v : FinitePlace E) (x : E), x ≠ 0 → v x < 1 → ℓ v + log (v x) ≤ 0 := by
    intro v x hx hvx
    obtain ⟨ϖ, -, -, hVarpiBound4, hVarpiSpec⟩ := (hR E v).1
    have hpos : 0 < v x := FinitePlace.pos_iff.2 hx
    have := Real.log_le_log hpos (hVarpiSpec x hvx)
    simp only [hEllDef]
    linarith
  have hMultiplierPos : ∀ v : FinitePlace E, 0 < v (algebraMap F E (exists_uniform_multiplier_of_lifts (below v))) :=
    fun v => FinitePlace.pos_iff.2 ((map_ne_zero _).2 (hValLeOne5 _))
  have hMultiplierLeOne : ∀ v : FinitePlace E, v (algebraMap F E (exists_uniform_multiplier_of_lifts (below v))) ≤ 1 :=
    fun v => (hInd2 (below v) v (hbelow v) _).1.2 (hValLtOne2 _).le
  set u : FinitePlace E → ℝ := B.indicator fun v => -log (v (algebraMap F E (exists_uniform_multiplier_of_lifts (below v)))) with huEq
  have hu0 : ∀ v, 0 ≤ u v := by
    intro v
    simp only [huEq]
    refine Set.indicator_nonneg (fun v _ => ?_) v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (hMultiplierLeOne v))
  have hSupportFinite6 : (Function.support u).Finite := hFinite6.subset (Set.support_indicator_subset)
  set c : FinitePlace E → ℝ := A.indicator ℓ + B.indicator ℓ - u with hcEq
  have hMemA : ∀ v ∈ A, c v = ℓ v := by
    intro v hWitness
    have hBMem : v ∉ B := Set.disjoint_left.1 hdisj hWitness
    simp [hcEq, huEq, hWitness, hBMem]
  have hB3 : ∀ v ∈ B, c v = ℓ v + log (v (algebraMap F E (exists_uniform_multiplier_of_lifts (below v)))) := by
    intro v hWitness
    have hvAux7 : v ∉ A := Set.disjoint_right.1 hdisj hWitness
    simp [hcEq, huEq, hWitness, hvAux7]
  have hCAux8 : ∀ v, v ∉ A → v ∉ B → c v = 0 := by
    intro v hvAux7 hBMem
    simp [hcEq, huEq, hvAux7, hBMem]
  refine ⟨c, ?_, fun v => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (hSuppFinite.union hFinite6).subset fun v hWitness => ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact hWitness (hCAux8 v h.1 h.2)
  · intro h
    refine hMemA v ?_
    rcases h with h | h
    · exact abovePlaces_mono Set.subset_union_left h
    · refine mem_places_above_iff_singleton.2 ⟨below v, Or.inr ?_, hbelow v⟩
      intro h1
      exact h (by simpa using (hInd2 (below v) v (hbelow v) (N : F)).2.2 h1)
  · intro hAgreement
    by_cases hvAux7 : v ∈ A
    · rw [hMemA v hvAux7]; exact hℓ v
    by_cases hBMem : v ∈ B
    · rw [hB3 v hBMem]
      obtain ⟨ϖ, hVarpiPos, hOneLeVarpi, hVarpiBound4, -⟩ := (hR E v).1
      obtain ⟨b, hb⟩ := hAgreement ϖ (IntermediateField.subset_adjoin F _ (Set.mem_univ ϖ))
      have hbu := hK1 v b (by rw [← hb]; exact hOneLeVarpi)
      have := Real.log_le_log (FinitePlace.pos_iff.2 hVarpiPos) (hb.le.trans hbu)
      simp only [hEllDef]
      linarith
    · rw [hCAux8 v hvAux7 hBMem]
  · rintro c' ⟨a, ha0, hva, hc'⟩
    have hValANonzero : 0 < v (algebraMap F E a) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 ha0)
    by_cases hvAux7 : v ∈ A
    · rw [hMemA v hvAux7]
      have := Real.log_nonpos hValANonzero.le hva.le
      simp only [hEllDef]
      linarith
    by_cases hBMem : v ∈ B
    · rw [hB3 v hBMem]
      have := Real.log_le_log hValANonzero (hK1 v a hva)
      simp only [hEllDef]
      linarith
    · rw [hCAux8 v hvAux7 hBMem]
      have := hK2 v _ ((map_ne_zero _).2 ha0) hva
      simp only [hEllDef] at this
      linarith
  · have hUnionHeight := hSumHeight F E (ten_pow_eight_le_T ∪ IsRamanujanSystem) (hUnionFinite.union hExceptionalFinite) (by
      intro w hw
      by_contra h
      exact hw (Or.inr ⟨fun h' => hw (Or.inl h'), h⟩))
    rw [places_above_union] at hUnionHeight
    have hPrime12 : primeSum2 (A ∪ B) = primeSum2 A + primeSum2 B := finsum_mem_union hdisj hSuppFinite hFinite6
    have hpT : primeSum2 (ten_pow_eight_le_T ∪ IsRamanujanSystem) = primeSum2 ten_pow_eight_le_T + primeSum2 IsRamanujanSystem :=
      finsum_mem_union hExceptionalDisjoint hUnionFinite hExceptionalFinite
    have hPrimeSumUnionLe : primeSum2 ten_pow_eight_le_T ≤ primeSum2 S + primeSum2 HasBoundedEqualityExpansion := by
      have h := finsum_mem_union_inter
        (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) hS hMulSupportFinite2
      have h0 := (hP.1 F (S ∩ HasBoundedEqualityExpansion) (S ∩ HasBoundedEqualityExpansion)).1
      simp only [primeSum2] at h0 ⊢
      linarith
    have hAStep := hA F E IsRamanujanSystem u hExceptionalFinite hu0 hSupportFinite6 fun w hw =>
        ⟨exists_uniform_multiplier_of_lifts w, hValLeOne5 w, hValLtOne2 w, fun v hWitness => by
      have hBMem : v ∈ B := mem_places_above_iff_singleton.2 ⟨w, hw, hWitness⟩
      rw [unique_place_below hWitness (hbelow v)]
      simp [huEq, hBMem]⟩
    have hN' := finrank_mul_prime_sum_divisors_le (F := F) (E := E) hA hN
    have hpAux2 : ∑ᶠ v, A.indicator ℓ v = primeSum2 A := (finsum_mem_def _ _).symm
    have hMonic : ∑ᶠ v, B.indicator ℓ v = primeSum2 B := (finsum_mem_def _ _).symm
    have hc : ∑ᶠ v, c v = primeSum2 A + primeSum2 B - ∑ᶠ v, u v := by
      simp only [hcEq, Pi.sub_apply, Pi.add_apply]
      rw [finsum_sub_distrib, finsum_add_distrib, hpAux2, hMonic]
      · exact hSuppFinite.subset (Set.support_indicator_subset)
      · exact hFinite6.subset (Set.support_indicator_subset)
      · exact (hSuppFinite.union hFinite6).subset fun v hWitness => by
          by_contra h
          simp only [Set.mem_union, not_or] at h
          simp [Set.indicator_of_notMem h.1, Set.indicator_of_notMem h.2] at hWitness
      · exact hSupportFinite6
    have hmul : (finrank F E : ℝ) * primeSum2 ten_pow_eight_le_T ≤ finrank F E * (primeSum2 S + primeSum2 HasBoundedEqualityExpansion) :=
      mul_le_mul_of_nonneg_left hPrimeSumUnionLe (Nat.cast_nonneg _)
    rw [hc]
    rw [hPrime12, hpT] at hUnionHeight
    nlinarith

end ArithmeticCore.MilnorWood2.Cone
