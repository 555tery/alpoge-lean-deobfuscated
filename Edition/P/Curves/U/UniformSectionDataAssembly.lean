/- Reading edition
Records monotonicity of admissible scales and gap sets, base point compatibility and
nonnegative coefficient heights, then combines many prior estimates to assemble uniform
section data.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



open CategoryTheory AlgebraicGeometry Module

theorem admissibleScale_mono {E L : Type} [Field E] [Field L] [Algebra E L] {b b' : Set L}
    {m : ℕ} {s : L} {z : L × L × E} (h : ScaledPowerBound b m s z) (hb : b ⊆ b') : ScaledPowerBound b' m s z :=
  ⟨hb h.1, hb h.2.1, hb h.2.2⟩

theorem isGapSet_mono {E L : Type} [Field E] [NumberField E] [Field L] [Algebra E L]
    {τ : L} {M M' : ℕ} {H H' : ℝ} {z : L × L × E} (h : IsGapSet τ M H z) (hM : M ≤ M')
    (hH : H ≤ H') : IsGapSet τ M' H' z :=
  ⟨h.1, h.2.1, h.2.2.1.trans hM, h.2.2.2.1, h.2.2.2.2.trans hH⟩

theorem proj_image_eq_base_point {Φ : NodalFamily2} {E : Type} [Field E] (φ : Φ.RelativeHeightBounds E)
    (w : φ.C.X) : Φ.π (φ.i w) = pointImage φ.t := by
  rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem coefficientHeightSum_nonneg {E : Type} [Field E] [NumberField E]
    (G : MvPolynomial (Fin 2) E) : 0 ≤ coefficientHeightSum3 G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem uniform_section_data_step : UniformSectionDataStep := by
  classical
  intro _ hU hV hTwoLe hR hMem2 hSL hA hFAux hRepr2 hTrans hIntegrable2 hPattern Φ ν ν' s r k n hgen hfm hpres
  have hCoeffSpec6 : HasLocallyUnitRatios Φ.c := fun y => (hSL Φ y).2.1
  have hpc : ∀ y : Φ.X, ∃ (O : Φ.X.Opens) (j : Fin ν'), y ∈ O ∧ r j ≠ 0 ∧
      ∀ z ∈ O, ∀ (m : ℕ) η i, IsUnitAt2 z (η / Φ.c z ^ m) →
        s i ^ m / (r j ^ m * η ^ k) ∈ localRing2 z :=
    hTrans Φ.X ν ν' Φ.c s r k hCoeffSpec6 hpres
  choose O j hY5 hrj hO using hpc
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace Φ.π
  obtain ⟨m, hm, ν₁, W, V, η, hWNeTop, hIndepW⟩ := hRepr2 Φ.X Φ.T Φ.π Φ.c O hCoeffSpec6 hgen hY5
  choose hWIntegral2 hWV hAffineOpen hIntegrandBound hRatioSpec using hIndepW
  choose y hy using hWIntegral2
  obtain ⟨goodPrimeCount, P, hNeTop6⟩ := hA Φ
  have hS' : ∀ (i : Fin ν₁) (l : Fin goodPrimeCount), IsAffineOpen (P l).U ∧
      (insert (η i / (P l).e ^ m) (P l).regularFunctionSpan).Finite ∧
      ∀ f ∈ insert (η i / (P l).e ^ m) (P l).regularFunctionSpan,
        IsRegularOn2 ((P l).U ⊓ Φ.π ⁻¹ᵁ V i) f := by
    intro i l
    refine ⟨(P l).affine, Set.Finite.insert _ ?_, ?_⟩
    · exact Set.Finite.image _ (((Set.finite_range _).union (Set.finite_range _)).union
        ((P l).finite.image2 _ Set.finite_univ))
    · rintro f hf w ⟨hUnitAt, hwV⟩
      rcases hf with rfl | ⟨a, -, rfl⟩
      · have h1 := hIntegrandBound i w hwV
        have hu := (P l).unit w hUnitAt
        have hc := (hSL Φ w).1
        have he : (P l).e ≠ 0 := fun h => hu.1 (by rw [h, zero_div])
        have : η i / (P l).e ^ m = η i / Φ.c w ^ m * ((P l).e / Φ.c w)⁻¹ ^ m := by
          rw [inv_div, div_pow, div_mul_div_comm, mul_comm (Φ.c w ^ m) ((P l).e ^ m),
            mul_div_mul_right _ _ (pow_ne_zero _ hc)]
        rw [this]
        exact Subring.mul_mem _ h1 (Subring.pow_mem _ hu.2.2 m)
      · exact ((hU Φ.X).2.2 (P l).U (P l).mem a w hUnitAt).1
  obtain ⟨N₀, hN₀⟩ := hTwoLe Φ (Fin ν₁) (Fin goodPrimeCount) W V (fun l => (P l).U)
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i l => insert (η i / (P l).e ^ m) (P l).regularFunctionSpan) hWNeTop hNeTop6
    (fun i => ⟨hWV i, hAffineOpen i, Set.finite_range _, by
      rintro f ⟨i', rfl⟩ w hw
      exact hO (y i) w (hy i hw) m (η i) i' (hRatioSpec i w hw)⟩) hS'
  have hpat := fun l => hPattern Φ (P l) n m N₀ hfm
  choose M' c' N' hpat using hpat
  refine ⟨m, hm, ∑ l, M' l, ∑ l, c' l, N₀ * ∏ l, N' l, ?_⟩
  intro E _ _ φ x z G a b hSizeBound29 ha hb
  obtain ⟨τ, κ, l₀, hτ, hl₀, hEvalEq6, hSection⟩ := hFAux Φ E φ x
  obtain ⟨l₁, hl₁, auxiliaryBlockCompatibility⟩ := hIntegrable2 Φ.X ν ν' Φ.c s r k hCoeffSpec6 hpres E (x.1 ≫ φ.i) a b m ha hb
  have hDataZ := fun l => hpat l E φ τ κ z G hEvalEq6 hSizeBound29
  choose lowPair hCardEq18 hLocalEstimate12 hExistsLift3 using hDataZ
  have hPoint4 : ∀ w : φ.C.X, Φ.π (φ.i w) = pointImage φ.t := proj_image_eq_base_point φ
  have hq : pointImage φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have hp : pointImage (x.1 ≫ φ.i) = φ.i (x.1 (IsLocalRing.closedPoint E)) := Scheme.Hom.comp_apply _ _ _
  have hIntegrand : ∀ i, pointImage (x.1 ≫ φ.i) ∈ W i → pointImage φ.t ∈ V i := by
    intro i hi
    have h1 : Φ.π (pointImage (x.1 ≫ φ.i)) ∈ V i := hWV i hi
    rwa [hp, hPoint4] at h1
  obtain ⟨⟨morphismData, hPsiEq7, hMorphismSpec⟩, -, -⟩ := hV Φ.X E (x.1 ≫ φ.i)
  obtain ⟨⟨algHomRestrict, hPsiLift2, -⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have hVal2 : ∀ i, pointImage (x.1 ≫ φ.i) ∈ W i → ∃ (η' : φ.C.field) (α : E),
      HasValueAt φ.q (η i / Φ.c (pointImage φ.q) ^ m) η' ∧
      HasValueAt (x.1 ≫ φ.i) (η i / Φ.c (pointImage (x.1 ≫ φ.i)) ^ m) α ∧ α ≠ 0 := by
    intro i hi
    have hu := hRatioSpec i _ hi
    have hreg : η i / Φ.c (pointImage φ.q) ^ m ∈ localRing2 (pointImage φ.q) := by
      rw [hq]
      exact hIntegrandBound i _ (by rw [hPoint4]; exact hIntegrand i hi)
    exact ⟨algHomRestrict ⟨_, hreg⟩, morphismData ⟨_, hu.2.1⟩, (hPsiLift2 _ _).2 ⟨hreg, rfl⟩, (hPsiEq7 _ _).2 ⟨hu.2.1, rfl⟩,
      (hMorphismSpec _).2 hu⟩
  choose η' α hHalf hα hα0 using hVal2
  refine ⟨τ, l₁ * l₀ ^ (m * k), Set.range fun i : {i // pointImage (x.1 ≫ φ.i) ∈ W i} =>
      (η' i.1 i.2 * κ ^ m, α i.1 i.2 * l₀ ^ m), Finset.univ.biUnion lowPair, hτ,
      mul_ne_zero hl₁ (pow_ne_zero _ hl₀), Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact hSection ∅ m (η i) (η' i hi) (α i hi)
      (fun w _ => hIntegrandBound i _ (by rw [hPoint4]; exact hIntegrand i hi)) (hHalf i hi) (hα i hi) (hα0 i hi)
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => hCardEq18 l)
  · intro w hw
    obtain ⟨l, -, hwl⟩ := Finset.mem_biUnion.1 hw
    have h0 : 0 ≤ coefficientHeightSum3 G + (finrank ℚ E : ℝ) := by
      have := coefficientHeightSum_nonneg G
      positivity
    refine isGapSet_mono (hLocalEstimate12 l w hwl)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      (mul_le_mul_of_nonneg_right ?_ h0)
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  · intro β hβ
    obtain ⟨i, ⟨hi, hSAux2⟩, h2⟩ := hN₀ E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' hmaps => ?_⟩
    · obtain ⟨G', hGPrime4, hGPrime6⟩ := hSAux2 _ ⟨i', rfl⟩
      refine ⟨G', hβ.mono N₀ _ hGPrime4, ?_⟩
      have hEta : η i ≠ 0 := fun h => (hRatioSpec i _ hi).1 (by rw [h, zero_div])
      have hr0 := hrj (y i)
      have key := auxiliaryBlockCompatibility (η i) (s i' ^ m / (r (j (y i)) ^ m * η i ^ k)) (α i hi) G' i' (j (y i))
        (by field_simp) hGPrime6 (hα i hi)
      rw [mul_pow, ← pow_mul]
      linear_combination l₀ ^ (m * k) * key
    · have hcomm : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
        simp only [Category.assoc, φ.isPullback.w]
        rw [← Category.assoc (genericFieldPoint _), (hMem2 E φ.C).1, ← Category.assoc x.1, x.2,
          Category.id_comp]
      obtain ⟨l, hBounded3⟩ := h2 φ.C.field (algebraMap E φ.C.field) φ.q β' hβ' hmaps hcomm
      obtain ⟨w, hEvalW2, hMemAll⟩ := hExistsLift3 l β' (η i) (η' i hi) hβ' hBounded3 (hHalf i hi)
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem N' (Finset.mem_univ l)
      refine ⟨w, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hEvalW2⟩,
        admissibleScale_mono hMemAll ?_⟩
      rw [hd, ← mul_assoc]
      exact hβ'.mono _ _

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
