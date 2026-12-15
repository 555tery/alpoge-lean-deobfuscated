/- Reading edition
Shows a scaled Laurent automorphism preserves order and multiplies leading coefficients by
the scalar raised to the order, then uses this in an assembly lemma.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace scaled_auto_assembly

theorem scaled_auto_order_and_leading_coeff {F : Type} [Field F] {μ : Fˣ} {Φ : LaurentSeries F ≃ₐ[F] LaurentSeries F}
    (hΦ : Genus2.IsLeadingScaledAuto μ Φ) (y : LaurentSeries F) :
    (Φ y).order = y.order ∧ (Φ y).leadingCoeff = (μ : F) ^ y.order * y.leadingCoeff := by
  by_cases hy : y = 0
  · subst hy
    simp
  have h := hΦ y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  have hc : y.coeff y.order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact fun h0 => hy (HahnSeries.leadingCoeff_eq_zero.1 h0)
  have hPhiCont : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    exact mul_ne_zero (Units.ne_zero _) hc
  have hNonzero : Φ y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hPhiCont
  have hValEq : (Φ y).order = y.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hPhiCont) ?_
    by_contra hlt
    have h0 := h.1 _ (not_le.1 hlt)
    rw [← HahnSeries.leadingCoeff_eq] at h0
    exact hNonzero (HahnSeries.leadingCoeff_eq_zero.1 h0)
  refine ⟨hValEq, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, hValEq, h.2, HahnSeries.leadingCoeff_eq, Units.val_zpow_eq_zpow_val]

end scaled_auto_assembly

theorem scaled_auto_assembly : LocalModelsOfIntegralCharts := by
  intro hB hA hK hF F K _ _ _ _ g w O j hO hG ht T I hI hW
  obtain ⟨V, φ, hfoc, J, hIndexJ, hfin, huAux⟩ := hW
  have hCancels : GoodReductionWitness g w.1 φ := hfoc.1
  obtain ⟨μ, Φ, hΦ, hPhiAux13, hex⟩ := hA F K g w O j hO hG ht V φ hCancels
  have hFocus := (hF F K g w O j hO hG ht V φ hfoc).1
  have hOff2 := (hK F K g w O j hO hG ht V φ hCancels φ.1 (by simp)).1
  have hPL := (hB.place_properties F K g j hG ht).1
  have hoff : ∀ f, ArithmeticCore.MilnorWood2.Field.IsRegularAwayFromCenter j f → j f ∈ regularOff2 j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  let e0 : integralClosureAdjoin O φ.1 →ₐ[O] regularOff2 j :=
    { toFun := fun c => ⟨j c.1, hoff _ ((hFocus c.1).1 c.2).1⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp
      commutes' := fun r => Subtype.ext (j.commutes (r : F)) }
  have he0 : ∀ c, ((e0 c : regularOff2 j) : LaurentSeries F) = j c.1 := fun c => rfl
  have hinj : Function.Injective e0 := fun a b h =>
    Subtype.ext ((j : K →+* LaurentSeries F).injective (show j a.1 = j b.1 by rw [← he0, ← he0, h]))
  let e := AlgEquiv.ofInjective e0 hinj
  have he : ∀ c, ((e c : regularOff2 j) : LaurentSeries F) = j c.1 := fun c => rfl
  let ι : regularOff2 j →ₐ[F] LaurentSeries F :=
    (Φ : LaurentSeries F →ₐ[F] LaurentSeries F).comp (regularOff2 j).val
  have hι : ∀ a, ι a = Φ a.1 := fun a => rfl
  have hMemCriterion2 : ∀ a : regularOff2 j, a ∈ e0.range ↔ ∀ m, w.1 ((ι a).coeff m) ≤ 1 := by
    intro a
    obtain ⟨f, hf, hfa2⟩ := (hPL a.1).1 a.2
    rw [AlgHom.mem_range, hι, ← hfa2]
    constructor
    · rintro ⟨c, hc⟩
      have hcf : c.1 = f :=
        (j : K →+* LaurentSeries F).injective (show j c.1 = j f by rw [← he0, hc, hfa2])
      exact (hPhiAux13 f hf).1 (hcf ▸ ((hFocus c.1).1 c.2).2)
    · intro hb
      exact ⟨⟨f, (hFocus f).2 ⟨hf, (hPhiAux13 f hf).2 hb⟩⟩, Subtype.ext hfa2⟩

  have hIJ : I.comap e0.range.val = J.map (e : integralClosureAdjoin O φ.1 →+* e0.range) := by
    have key : ∀ c, e c ∈ I.comap e0.range.val ↔ c ∈ J := fun c => by
      rw [Ideal.mem_comap, hIndexJ]
      exact hI c.1 _ (he c).symm
    refine le_antisymm (fun b hb => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => (key c).2 hc)
    have hb' : e (e.symm b) ∈ I.comap e0.range.val := by rwa [e.apply_symm_apply]
    have := Ideal.mem_map_of_mem (e : integralClosureAdjoin O φ.1 →+* e0.range) ((key _).1 hb')
    simpa using this
  let q := Ideal.quotientEquivAlg J (I.comap e0.range.val) e hIJ
  have hSpan : Submodule.span F (e0.range : Set (regularOff2 j)) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨f, hf, hfa2⟩ := (hPL a.1).1 a.2
    by_cases hfNeZero2 : f = 0
    · have : a = 0 := Subtype.ext (by rw [← hfa2, hfNeZero2, map_zero]; rfl)
      rw [this]
      exact Submodule.zero_mem _
    obtain ⟨κ, L, _, _, _, ρ, hV, hSmallDist, hcon, hgen, hnr, hfr⟩ := hCancels
    let D : ArithmeticCore.MilnorWood2.Field.FrobeniusPointReduction F K g :=
      { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ,
        mem := fun a => ⟨hO a, hV a⟩, surjective_to_field := hSmallDist, constants := hcon, genus2 := ⟨hG, hgen⟩,
        regular := ⟨hnr, hfr⟩ }
    obtain ⟨c, hc⟩ := (hB.regular F K g D).2.2.1 f
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hc
      exact hfNeZero2 hc
    have hf' : ArithmeticCore.MilnorWood2.Field.IsRegularAwayFromCenter j (algebraMap F K c⁻¹ * f) := fun P hP hy =>
      mul_mem (hP _) (hf P hP hy)
    have hV' : algebraMap F K c⁻¹ * f ∈ V := by
      rw [← ValuationSubring.valuation_le_one_iff, map_mul]
      rw [hc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
    have hx : e0 ⟨algebraMap F K c⁻¹ * f, (hFocus _).2 ⟨hf', hV'⟩⟩ ∈ e0.range := ⟨_, rfl⟩
    have hax : a = c • e0 ⟨algebraMap F K c⁻¹ * f, (hFocus _).2 ⟨hf', hV'⟩⟩ := by
      rw [Algebra.smul_def]
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, he0, map_mul, j.commutes, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul, hfa2]
    rw [hax]
    exact Submodule.smul_mem _ c (Submodule.subset_span hx)
  have := hOff2
  refine ⟨ι, μ, O.toSubring, e0.range, ⟨μ.ne_zero, fun f => ?_, fun k hk => ?_⟩, hO, hMemCriterion2, hSpan,
    Algebra.Smooth.of_equiv e, Module.Finite.equiv q.toLinearEquiv,
    Algebra.FormallyUnramified.of_equiv q⟩
  · rw [hι, (scaled_auto_assembly.scaled_auto_order_and_leading_coeff hΦ f.1).1, (scaled_auto_assembly.scaled_auto_order_and_leading_coeff hΦ f.1).2]
    simp
  · obtain ⟨f, hf, hValEq, hlc, -⟩ := hex k hk.1
    exact ⟨Φ (j f.1), Submodule.subset_span ⟨⟨j f.1, hoff _ hf⟩, rfl⟩, hValEq, hlc,
      (hPhiAux13 f.1 hf).1 f.2⟩

end ArithmeticCore.SmoothCurveData
