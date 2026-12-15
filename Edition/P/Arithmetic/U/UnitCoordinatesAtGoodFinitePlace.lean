/- Reading edition
Shows that at a finite place where small integers are units and the degeneracy condition
fails, some index choice gives a nonzero log Jacobian whose specialized coordinates all
have absolute value one.
-/

module
public import P.Arithmetic.V.ValuationRingIntegralityOfForms
public import P.Arithmetic.S.SpecializationPlaceEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.AbcCriteria
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem val_zero8 {K F' : Type} [Field K] [Field F'] (z : RationalPoint2 K F') :
    z.val 0 = 0 := by
  simp only [RationalPoint2.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem exists_jacobian_unit_coords (hG : Good G) (hWeightEq3 : HeightTransfer2.ValuationToAbsoluteValueTransfer G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : IsGaussianWitness P m k u f) (hSystem10 : Sized2 P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : RationalPoint2 P.K F) (hz : ContainsAlgebraicElementsOfSize (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ importedCharts.IsBadFinitePlace P (fun b => z.val (P.x b)) w) :
    ∃ I : Fin P.n → Fin t, P.logJacobian2 (u ∘ I) ≠ 0 ∧ ∀ l, w (z.val (u (I l))) = 1 := by
  classical
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => w (z.val (P.x b))
  obtain ⟨j, hj0, hj1⟩ := exists_good_equation_at_place hG hSystem10 z hz w hD b hb
  by_contra hcon
  set U : Set (Fin t) := {l | w (z.val (u l)) = 1} with hUDef2
  have hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.logJacobian2 (u ∘ I) = 0 := by
    intro I hI
    by_contra hIndexJ
    exact hcon ⟨I, hIndexJ, hI⟩
  have hUc : Fintype.card U ≤ t := by
    exact (Fintype.card_le_of_injective (Subtype.val : U → Fin t) Subtype.val_injective).trans
      (Fintype.card_fin t).le
  have hcard := hSystem10.card
  let a : Fin (P.M + 1) ⊕ Unit ⊕ U ⊕ U → P.K :=
    Sum.elim (fun i => P.x i / P.x b)
      (Sum.elim (fun _ => (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹)
        (Sum.elim (fun l => u l) fun l => (u l)⁻¹))
  let c : ↥Uᶜ → P.K := fun l => if w (z.val (u l)) < 1 then u l else (u l)⁻¹
  have hFa : (coordinateParameterField P T hind).StructuralData g₁ a := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    · rintro (i | _ | l | l)
      · exact hSystem10.ratio i b
      · exact (hSystem10.form j b).2
      · exact (hSystem10.unit l).1
      · exact (hSystem10.unit l).2
  have hFc : (coordinateParameterField P T hind).StructuralData g₁ c := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · have : Fintype.card ↥Uᶜ ≤ t := by
        exact (Fintype.card_le_of_injective (Subtype.val : ↥Uᶜ → Fin t) Subtype.val_injective).trans
          (Fintype.card_fin t).le
      omega
    · intro l
      change AlgOfSize2 g₁ (P.x ∘ T) (if w (z.val (u l)) < 1 then u l else (u l)⁻¹)
      split_ifs
      · exact (hSystem10.unit l).1
      · exact (hSystem10.unit l).2
  have hVal2 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ i, algebraMap P.K _ (a i) ∈ O) →
      ∃ k, 1 ≤ O.valuation (algebraMap P.K _ (c k)) := by
    intro O hQ ha
    let valSub : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hmem : ∀ d : P.K, d ∈ valSub ↔ algebraMap P.K _ d ∈ O := fun d => ValuationSubring.mem_comap
    have hQ3 : ∀ q : ℚ, (q : P.K) ∈ valSub := fun q => by
      rw [hmem, map_ratCast]
      exact hQ q
    have hb₀ : ∀ i, P.x i / P.x b ∈ valSub := fun i => (hmem _).2 (ha (Sum.inl i))
    have hjZero : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ valSub :=
      (hmem _).2 (ha (Sum.inr (Sum.inl ())))
    obtain ⟨l, hDimComparison, hLowerBound, hLamBound2, hLogTwo3⟩ := exists_unit_outside_of_vanishing hF valSub hQ3 b hb₀ j hj0 hjZero U hU
    have key : ∀ d : P.K, d ≠ 0 → d ∈ valSub → d⁻¹ ∈ valSub → 1 ≤ O.valuation (algebraMap P.K _ d) := by
      intro d hd h1 h2
      rw [valuation_eq_one_of_mem_of_inv_mem13 O ((map_ne_zero _).2 hd) ((hmem _).1 h1)
        (by rw [← map_inv₀ (algebraMap P.K _)]; exact (hmem _).1 h2)]
    refine ⟨⟨l, hDimComparison⟩, ?_⟩
    change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
    split_ifs
    · exact key _ hLowerBound hLamBound2 hLogTwo3
    · exact key _ (inv_ne_zero hLowerBound) hLogTwo3 (by rwa [inv_inv])
  have ha : ∀ i, w.1 (z.val (a i)) ≤ 1 := by
    rintro (i | _ | l | l)
    · change w (z.val (P.x i / P.x b)) ≤ 1
      by_cases hxb : P.x b = 0
      · simp [hxb, val_zero8]
      · obtain ⟨hinv, -⟩ := val_inv_of_bounded z hG hz (hSystem10.coord b).1 (hSystem10.coord b).2 hxb
        rw [div_eq_mul_inv, val_mul_of_bounded z hG hz (hSystem10.coord i).1 (hSystem10.coord b).2, hinv,
          map_mul, map_inv₀, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (hb i) (apply_nonneg w _)
    · exact hj1
    · exact (show w (z.val (u l)) = 1 from l.2).le
    · have hLowerBound : u l ≠ 0 := by
        intro h
        have h1 : w (z.val (u l)) = 1 := l.2
        rw [h, val_zero8, map_zero] at h1
        exact zero_ne_one h1
      change w (z.val (u l)⁻¹) ≤ 1
      rw [(val_inv_of_bounded z hG hz (hSystem10.unit l).1 (hSystem10.unit l).2 hLowerBound).1, map_inv₀,
        show w (z.val (u l)) = 1 from l.2, inv_one]
  obtain ⟨N₀, hN₀, hNZeroNe, k, hk⟩ := hWeightEq3 (coordinateParameterField P T hind) g₁ _ _ a c hFa hFc hVal2 F z w.1 hz ha
  rw [component_entropy_finite_place, one_mul] at hk
  have h1 : 1 ≤ w (z.val (if w (z.val (u k)) < 1 then u k else (u k)⁻¹)) := by
    have hN1 : w.1 (N₀ : F) = 1 := hN N₀ hNZeroNe hN₀
    rw [hN1] at hk
    exact hk
  have hkBound5 : w (z.val (u k)) ≠ 1 := k.2
  split_ifs at h1 with hlt
  · linarith
  · have hgt : 1 < w (z.val (u k)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hkBound5)
    have hkReal : u k ≠ 0 := by
      intro h
      rw [h, val_zero8, map_zero] at hgt
      linarith
    rw [(val_inv_of_bounded z hG hz (hSystem10.unit k).1 (hSystem10.unit k).2 hkReal).1, map_inv₀] at h1
    exact absurd h1 (not_le.2 (inv_lt_one_of_one_lt₀ hgt))

end ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
