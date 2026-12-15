/- Reading edition
Constructs a genus-zero family marked at zero, one and infinity with an ample logarithmic
divisor and a presentation realizing every other field value.
-/

import P.Curves.C.CurveValuationCorrespondenceAndSeparation

noncomputable section
namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry Polynomial IntermediateField WeightedCopyFamily KaehlerDifferential
namespace EquivariantFiltrationPair

theorem isUnit_ratio (r : AffineFiberEvaluationProperties) (Φ : NodalFamily2) (E : Type) [Field E] [CharZero E] (φ : Φ.RelativeHeightBounds E) :
    adjoin E {z | ∃ f, HasValueAt φ.q f z} = ⊤ := by
  obtain ⟨χ, hχ⟩ := Φ.exists_chart_containing (pointImage φ.q)
  obtain ⟨t, ρ, h⟩ := (r Φ E φ χ.toAffineChartData).1 hχ
  rw [eq_top_iff, ← ((r Φ E φ χ.toAffineChartData).2 t ρ h).1.2]
  exact adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, h.2.2 a⟩)

variable {F K : Type} [Field F] [Field K] {C : SmoothCurveData F} {C' : SmoothCurveData K}
  {W : C.X → ValuationSubring C.field} {W' : C'.X → ValuationSubring C'.field} (w : Construction4 W) {u : C.field}
include w

theorem Construction4.exists_presentation {c : C.X → C.field} {η : C.field} (h0 : η ≠ 0)
    (hc : ∀ z, (W z).valuation (c z) = (W z).valuation η * max 1 ((W z).valuation u)) :
    IsPresentation2 c ![η * u, η] ![1] 1 := fun y => by
  have n : (W y).valuation η ≠ 0 := by simpa using h0
  have pos : 0 < max 1 ((W y).valuation u) := lt_max_of_lt_left one_pos
  have c0 : c y ≠ 0 := fun h => mul_ne_zero n pos.ne' (by rw [← hc, h, map_zero])
  have e : ∀ g, (W y).valuation ((c y)⁻¹ * (η * g)) = (W y).valuation g / max 1 ((W y).valuation u) := fun g => by
    rw [inv_mul_eq_div, map_div₀, map_mul, hc, mul_div_mul_left _ _ n]
  have e1 := e 1
  rw [mul_one, map_one] at e1
  have one : IsUnitAt2 y ((c y)⁻¹ * c y ^ 1 * 1) := by rw [w.scaleParameter]; simp [c0]
  refine ⟨(c y)⁻¹, ⟨fun i => ?_, ?_⟩, fun i => by fin_cases i; exact one.2.1, 0, one⟩
  · rw [w.mem, ← ValuationSubring.valuation_le_one_iff]
    fin_cases i
    exacts [(e u).trans_le (div_le_one_of_le₀ (le_max_right _ _) zero_le),
      e1.trans_le (div_le_one_of_le₀ (le_max_left _ _) zero_le)]
  · rcases le_total ((W y).valuation u) 1 with h | h
    · exact ⟨1, (w.scaleParameter _ _).2 (e1.trans (by rw [max_eq_left h, div_one]))⟩
    · exact ⟨0, (w.scaleParameter _ _).2 ((e u).trans (by rw [div_eq_one_iff_eq pos.ne', max_eq_right h]))⟩

open Classical in
theorem Construction4.equations (l : LocalRingProperties) (s : RegularFunctionsAndAffineCenters) (hu : F⟮u⟯ = ⊤) (h0 : u ≠ 0) (h1 : u - 1 ≠ 0) {Z : Scheme.{0}}
    [IsReduced Z] (z : Z ⟶ C.X) [IsClosedImmersion z]
    (hz : ∀ x, x ∈ Set.range z ↔ ∃ k, (W x).valuation (threeUnits u k) < 1) (y) :
    ∃ (U : C.X.affineOpens) (h : genericPoint C.X ∈ U.1) (a : Γ(C.X, U.1)), y ∈ U.1 ∧
      z.ker.ideal U = Ideal.span {a} ∧ ∀ x ∈ U.1, IsUnitAt2 x ((C.X.presheaf.germ U.1 _ h a : C.X.functionField) /
        if u ∈ W x then u * (u - 1) else u⁻¹) := by
  have k : ∀ f x, IsLocalTripleGenerator u f (W x) → f ∈ localRing2 x ∧ (x ∈ Set.range z → ¬ IsUnitAt2 x f) ∧
      ∀ b ∈ localRing2 x, (x ∈ Set.range z → ¬ IsUnitAt2 x b) → b / f ∈ localRing2 x := fun f x h =>
    ⟨(w.mem _ _).2 h.1, fun m => (w.valuation_lt_one_iff3 ((w.mem _ _).2 h.1)).1 (h.2.1 ((hz x).1 m)), fun b hb H =>
      (w.mem _ _).2 (h.2.2 b ((w.mem _ _).1 hb) fun m => (w.valuation_lt_one_iff3 hb).2 (H ((hz x).2 m)))⟩
  by_cases h : u ∈ W y
  · obtain ⟨U, g, a, m, le, e, ha⟩ := equation2 l s z _ (mul_ne_zero h0 h1) ⟨_, ((l C.X).1 u).1⟩ y ((w.mem _ _).2 h)
      fun x hx => k _ x (valuation_cut_mul_sub_one hu (w.base x) h0 ((w.mem _ _).1 hx))
    refine ⟨U, g, a, m, e, fun x hx => ?_⟩
    rw [ha, ite_eq_left ((w.mem _ _).1 (le hx)), w.scaleParameter, div_self (mul_ne_zero h0 h1), map_one]
  · obtain ⟨U, g, a, m, le, e, ha⟩ := equation2 l s z _ (inv_ne_zero h0)
      ⟨_, ((l C.X).1 u⁻¹).1.inter ((l C.X).1 (1 - u⁻¹)).2.1⟩ y
      ⟨(w.mem _ _).2 (mem_of_valuation_lt_one3 (valuation_inv_lt_one2 h)), (w.scaleParameter _ _).2 ((W y).valuation.map_one_sub_of_lt (valuation_inv_lt_one2 h))⟩
      fun x hx => k _ x (valuation_cut_inv_and_unit_ratio hu (w.base x) h0 ((w.mem _ _).1 hx.1) ((w.scaleParameter _ _).1 hx.2)).1
    refine ⟨U, g, a, m, e, fun x hx => ?_⟩
    rw [ha, w.scaleParameter]
    split_ifs with m'
    · exact (valuation_cut_inv_and_unit_ratio hu (w.base x) h0 ((w.mem _ _).1 (le hx).1) ((w.scaleParameter _ _).1 (le hx).2)).2 m'
    · rw [div_self (inv_ne_zero h0), map_one]

theorem Construction4.exists_point_valuation_lt_one (hu : F⟮u⟯ = ⊤) (n : ¬ ∃ c, algebraMap F _ c = u⁻¹) :
    ∃ x : C.RationalPoint2, (W x.centre2).valuation u < 1 := by
  have := mt (w.const _).1 n
  push Not at this
  obtain ⟨V, v, hV⟩ := this
  have e := valuation_inv_lt_one2 hV
  rw [inv_inv] at e
  obtain ⟨x, rfl⟩ := w.point V (mem_places_of_lt_one hu v e)
  exact ⟨x, e⟩

variable (w' : Construction4 W') (hF : ∀ (L : Type) [Field L], Subsingleton (F →+* L)) (v : PointEvaluationProperties) (r : RestrictionProperty)
  (hu : F⟮u⟯ = ⊤) (h0 : u ≠ 0)
include w' hF v r hu h0

theorem Construction4.exists_generator_of_three_points (σ : F →+* K) (i : C'.X ⟶ C.X)
    (g : adjoin K {z | ∃ f, HasValueAt (L := C'.field) (genericFieldPoint C'.X ≫ i) f z} = ⊤)
    (y : Fin 3 → C'.X) (hy : ∀ k, (W (i (y k))).valuation (threeUnits u k) < 1) :
    ∃ a, HasValueAt (L := C'.field) (genericFieldPoint C'.X ≫ i) u a ∧ K⟮a⟯ = ⊤ ∧ a ≠ 0 ∧
      ∀ k, (W' (y k)).valuation (threeUnits a k) < 1 := by
  have H : ∀ k, ∃ a, HasValueAt (L := C'.field) (genericFieldPoint C'.X ≫ i) (threeUnits u k) a ∧ (W' (y k)).valuation a < 1 := fun k => by
    have m := (w.mem _ _).2 (mem_of_valuation_lt_one3 (hy k))
    obtain ⟨a, h1, h2, h3, -⟩ := (r _ _ i).2 (y k) _ m
    exact ⟨a, h1, (w'.valuation_lt_one_iff3 h2).2 (mt h3.1 ((w.valuation_lt_one_iff3 m).1 (hy k)))⟩
  obtain ⟨a, ha, ha'⟩ := H 0
  obtain ⟨b, hb, hb'⟩ := H 1
  obtain ⟨c, hc, hc'⟩ := H 2
  have e1 : a = b + 1 := unique5 ha (by simpa [threeUnits] using add4 hb one5)
  have e2 : a * c = 1 := unique5 (by simpa [threeUnits, h0] using mul10 ha hc) one5
  refine ⟨a, ha, ?_, left_ne_zero_of_mul_eq_one e2, fun k => ?_⟩
  · rw [eq_top_iff, ← g, adjoin_le_iff]
    rintro z ⟨f, hf⟩
    obtain ⟨p, q, n, -, e⟩ := w.exists_fraction hF v hu ha ((algebraMap K _).comp σ) hf
    exact (mem_adjoin_simple_iff K z).2 ⟨p.map σ, q.map σ, by
      rw [aeval_def, aeval_def, eval₂_map, eval₂_map, eq_div_iff n, e]⟩
  · fin_cases k
    exacts [ha', by simpa [threeUnits, e1] using hb', by simpa [threeUnits, eq_inv_of_mul_eq_one_right e2] using hc']

theorem Construction4.pullback_unique (s : SectionEvaluationProperties) {t t' : Spec (.of K) ⟶ Spec (.of F)} {i i' : C'.X ⟶ C.X}
    (p : IsPullback i C'.hom C.hom t) (p' : IsPullback i' C'.hom C.hom t')
    (g : adjoin K {z | ∃ f, HasValueAt (L := C'.field) (genericFieldPoint C'.X ≫ i) f z} = ⊤)
    (g' : adjoin K {z | ∃ f, HasValueAt (L := C'.field) (genericFieldPoint C'.X ≫ i') f z} = ⊤)
    (y : Fin 3 → C'.RationalPoint2) (hy : Function.Injective y)
    (σ : Fin 3 → Fin 3) (h : ∀ j, (W (i (y j).centre2)).valuation (threeUnits u (σ j)) < 1)
    (h' : ∀ j, (W (i' (y j).centre2)).valuation (threeUnits u (σ j)) < 1) : i = i' := by
  have inj : Function.Injective σ := fun j k e => hy (Subtype.ext (p.hom_ext
    (w.ext hF v s (adjoin_three_point_coord_eq_top hu (σ j)) (w.hasValueAt_zero v (p := (y j).1 ≫ i) (h j)) (w.hasValueAt_zero v (p := (y k).1 ≫ i) (e ▸ h k)))
    (by rw [(y j).2, (y k).2])))
  obtain ⟨τ, hτ⟩ := (Finite.injective_iff_surjective.1 inj).hasRightInverse
  obtain ⟨a, h1, h2, -, h4⟩ := w.exists_generator_of_three_points w' hF v r hu h0 (Spec.preimage t).hom i g (fun k => (y (τ k)).centre2)
    fun k => by simpa only [hτ k] using h (τ k)
  obtain ⟨b, k1_2, k2, hLower8, hFirstTerm⟩ := w.exists_generator_of_three_points w' hF v r hu h0 (Spec.preimage t).hom i' g' (fun k => (y (τ k)).centre2)
    fun k => by simpa only [hτ k] using h' (τ k)
  obtain ⟨c, hc⟩ := (w'.const _).1 (div_mem2 h2 k2 (w'.base _) (w'.base _) (h4 0) (hFirstTerm 0) (h4 2) (hFirstTerm 2))
  rw [eq_div_iff hLower8] at hc
  have c1 : c = 1 := pairwise_first_rows_independent (u := a) (w'.base (y (τ 1)).centre2) (by
    rw [← hc, ← mul_sub_one, map_mul]
    exact (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 (w'.base _ c))).trans_lt (hFirstTerm 1))
      (by simpa [threeUnits] using h4 1)
  obtain rfl : b = a := by simpa [c1] using hc
  have : IsDominant (genericFieldPoint C'.X) := by
    refine ⟨Dense.mono ?_ (dense_iff_closure_eq.mpr (isGenericPoint_def.1 (genericPoint_spec C'.X)))⟩
    rintro _ rfl
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  have e : t = t' := by
    rw [← Spec.map_preimage t, ← Spec.map_preimage t', CommRingCat.hom_ext ((hF K).elim (Spec.preimage t).hom _)]
  exact ext_of_isDominant_of_isSeparated C.hom (by rw [p.w, p'.w, e]) _ (w.ext hF v s hu h1 k1_2)

omit w' in
theorem Construction4.base_change_iso [CharZero F] (b : BaseIngredients) (s : SectionEvaluationProperties) (g : ∀ [CharZero K] t (i : C'.X ⟶ C.X),
    IsPullback i C'.hom C.hom t → adjoin K {z | ∃ f, HasValueAt (L := C'.field) (genericFieldPoint C'.X ≫ i) f z} = ⊤)
    (x : C'.RationalPoint2) (y : Fin 3 → C'.RationalPoint2) (hy : Function.Injective y) (T : Set C.X)
    (hT : ∀ x, x ∈ T ↔ ∃ k, (W x).valuation (threeUnits u k) < 1) : {q : Spec (.of K) ⟶ C.X | ∃ i : C'.X ⟶ C.X,
      IsPullback i C'.hom C.hom (q ≫ C.hom) ∧ x.1 ≫ i = q ∧ ∀ j, i (y j).centre2 ∈ T}.Finite := by
  refine (Set.finite_iUnion (f := fun σ : Fin 3 → Fin 3 => {q : Spec (.of K) ⟶ C.X | ∃ i : C'.X ⟶ C.X,
    IsPullback i C'.hom C.hom (q ≫ C.hom) ∧ x.1 ≫ i = q ∧ ∀ j, (W (i (y j).centre2)).valuation (threeUnits u (σ j)) < 1})
    fun σ => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨i, p, rfl, h⟩ _ ⟨i', p', rfl, h'⟩
    let τ : F →+* K := (Spec.preimage ((x.1 ≫ i) ≫ C.hom)).hom
    have : CharZero K := charZero_of_injective_ringHom τ.injective
    obtain ⟨W', w'⟩ := valuationRingsAt b C'
    rw [w.pullback_unique w' hF v r hu h0 s p p' (g _ i p) (g _ i' p') y hy σ h h']
  · rintro q ⟨i, p, e, h⟩
    choose σ hσ using fun j => (hT _).1 (h j)
    exact Set.mem_iUnion.2 ⟨σ, i, p, e, hσ⟩

omit w' v r hF h0 in
theorem Construction4.three_points_of_pole {x₀ : C.RationalPoint2} (pole : u ∉ W x₀.centre2) : u ≠ 0 ∧ u - 1 ≠ 0 ∧
    (∀ a, ∃ x : C.RationalPoint2, (W x.centre2).valuation (u - algebraMap F C.field a) < 1) ∧ ∃ y : Fin 3 → C.RationalPoint2,
      Function.Injective y ∧ ∀ x, x ∈ Set.range (fun j => (y j).centre2) ↔ ∃ k, (W x).valuation (threeUnits u k) < 1 := by
  have h0 : u ≠ 0 := fun h => pole (by rw [h]; exact zero_mem _)
  have pt : ∀ a, ∃ x : C.RationalPoint2, (W x.centre2).valuation (u - algebraMap F C.field a) < 1 := fun a =>
    w.exists_point_valuation_lt_one (degLeCoeff_sub hu a) fun ⟨c, e⟩ => pole (by
      rw [← sub_add_cancel u (algebraMap F C.field a), ← inv_inv (u - _), ← e, ← map_inv₀, ← map_add]
      exact w.base _ _)
  have : ∀ k, ∃ x : C.RationalPoint2, (W x.centre2).valuation (threeUnits u k) < 1 := fun k => by
    fin_cases k
    exacts [by simpa [threeUnits] using pt 0, by simpa [threeUnits] using pt 1, ⟨x₀, valuation_inv_lt_one2 pole⟩]
  choose y hy using this
  exact ⟨h0, fun h => pole (by rw [sub_eq_zero.1 h]; exact one_mem _), pt, y,
    fun j k e => eq_of_valuation_lt_one (w.base _) h0 (hy j) (by rw [e]; exact hy k), fun x => exists_congr fun k =>
      ⟨by rintro rfl; exact hy k, fun e => w.inj (unique2 (adjoin_three_point_coord_eq_top hu k) (w.base _) (w.base _) (hy k) e)⟩⟩

omit w' v r hF in
open Classical in
theorem Construction4.chartRatio {x₀ : C.X} (pole : u ∉ W x₀) (h1 : u - 1 ≠ 0) {t c} (hc : IsLocalDifferentialGenerator C t c) : ∃ η ≠ 0, ∀ x,
    (W x).valuation (c x / if u ∈ W x then u * (u - 1) else u⁻¹) = (W x).valuation η * max 1 ((W x).valuation u) := by
  have ht : D F C.field t ≠ 0 := fun h => pole ((w.mem _ _).1 (by
    have := ((hc.2 x₀).2 (u * c x₀)).1 (by rw [h, smul_zero]; exact zero_mem _)
    rwa [mul_div_cancel_right₀ _ (hc.2 _).1] at this))
  obtain ⟨τ, -, hτ⟩ := EquivariantFiltrationPair.exists_derivative_eq_smul (W := ⊤) hu (fun _ => trivial) trivial (f := t) trivial
  exact ⟨_, inv_ne_zero (mul_ne_zero (fun h => ht (by rw [hτ, h, zero_smul])) (mul_ne_zero h0 h1)),
    fun x => valuation_log_differential_ratio hu (w.base x) h0 h1 ht hτ (hc.2 x).1 fun s => by
      rw [← w.mem, ← (hc.2 x).2, show (W x : Set C.field) = localRing2 x from Set.ext fun f => (w.mem x f).symm]⟩

omit w' v r hu in
theorem Construction4.pair2 (l : LocalRingProperties) (curveParamPoint : CurvePointEvaluationProperties) (A : Algebra F F) (y : Fin 3 → C.RationalPoint2) (inj : Function.Injective y)
    (hy : ∀ x, x ∈ Set.range (fun j => (y j).centre2) ↔ ∃ k, (W x).valuation (threeUnits u k) < 1) {η : C.field} (n : η ≠ 0)
    {a : F} (a0 : a ≠ 0) (a1 : a ≠ 1) (x : C.RationalPoint2) (hx : (W x.centre2).valuation (u - algebraMap F C.field a) < 1) :
    ∃ (P : Pair F) (σ : P.Split2 F 3) (t : _) (i : σ.C.X ⟶ C.X), P.C.genus2 = C.genus2 ∧ IsPullback i σ.C.hom C.hom t ∧
      i ⁻¹' Set.range (fun j => (y j).centre2) = σ.p ⁻¹' P.Δ ∧ IsImage2 (σ.x.1 ≫ i) ![η * u, η] ![a, 1] := by
  classical
  have D : ((Finset.univ.image fun j => (y j).centre2 : Finset C.X) : Set C.X) = Set.range fun j => (y j).centre2 := by
    simp
  have e : Spec.map (CommRingCat.ofHom (algebraMap F F)) = 𝟙 _ := by
    rw [(hF F).elim (algebraMap F F) (RingHom.id F), CommRingCat.ofHom_id, Spec.map_id]
  refine ⟨⟨C, x, Finset.univ.image fun j => (y j).centre2, fun p hp => ?_, fun hp => ?_⟩,
    ⟨C, 𝟙 _, x, y, e.symm.subst (motive := IsPullback (𝟙 _) C.hom C.hom) (IsPullback.id_horiz _), rfl, inj, D⟩,
      𝟙 _, 𝟙 _, rfl, IsPullback.id_horiz _, D.symm, by simp, η⁻¹, fun i => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact (isClosedImmersion_isClosed (y j)).2
  · exact ((hy _).1 (D.le hp)).elim (three_coord_not_small_of_residue (w.base _) h0 a0 a1 hx)
  · have m := (w.mem _ _).2 (mem_of_valuation_lt_one3 hx)
    have e : HasValueAt x.1 u a := ((curveParamPoint F C).2.2 x u a).2 (not_not.1 (mt (((l C.X).1 _).2.2 _ m).2 ((w.valuation_lt_one_iff3 m).1 hx)))
    fin_cases i
    · change HasValueAt (x.1 ≫ 𝟙 _) (η⁻¹ * (η * u)) a
      rwa [Category.comp_id, inv_mul_cancel_left₀ n]
    · change HasValueAt (x.1 ≫ 𝟙 _) (η⁻¹ * η) 1
      rw [inv_mul_cancel₀ n]
      exact one5

omit w w' v r hu h0 in
theorem final_consequence [NumberField F] (b : BaseIngredients) (S : WeightedCopyFamily.AuxiliaryParameterEstimates) (A : Algebra F F) (β : Spec (.of F) ⟶ Spec (.of ℚ))
    [IsProper β] : ∃ (Φ : PointedFamily2) (s : Fin 2 → Φ.X.functionField), IsAmple2 Φ.π Φ.chartRatio ∧ Φ.FiniteModuli2 3 ∧
      IsPresentation2 Φ.chartRatio s ![1] 1 ∧ ∀ a : F, a ≠ 0 → a ≠ 1 → ∃ (P : Pair F) (σ : P.Split2 F 3) (t : _)
        (i : σ.C.X ⟶ Φ.X), P.C.genus2 = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
          IsImage2 (σ.x.1 ≫ i) s ![a, 1] := by
  have l := S.interpolation2 b
  have s := S.box_estimate2 b
  have v := S.point_evaluation_fiber b l
  have r := S.column_bound b l v
  have curveParamPoint := S.gram_det b l v
  obtain ⟨P, u, hP⟩ := (b.genus_zero_monic_model F).2 1 monic_one (Polynomial.separable_one (R := F))
  have hStepAux5 := ((b.genus_zero_monic_model F).1 P).1.2 ⟨u, _, hP⟩
  obtain ⟨W, w⟩ := valuationRingsAt b P.C
  have pole := mt (w.mem _ _).2 hP.2.1
  obtain ⟨h0, h1, pt, y, inj, hy⟩ := w.three_points_of_pole hP.1 pole
  obtain ⟨Z, z, _, _, _, hz⟩ := w.ofBase y inj
  obtain ⟨t, c, hc, ne, ch⟩ := S.frame_solution b (S.height_upper b (S.base_change2 b)) l F P.C
  obtain ⟨η, n, size2⟩ := w.chartRatio hP.1 h0 pole h1 hc
  have : GeometricallyConnected P.C.hom := ⟨fun _ _ _ _ _ _ h =>
    have := GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ h
    inferInstance⟩
  have hz' := hy
  rw [← hz] at hz'
  let Ψ : NodalFamily2 := ⟨P.C.X, _, P.C.hom, β, _, ne, c, ch⟩
  let Φ : PointedFamily2 := ⟨Ψ, Z, z, _, w.equations l b.sections' hP.1 h0 h1 z hz'⟩
  refine ⟨Φ, ![η * u, η], ?_, fun K _ C' x y' hy' _ => ?_, ?_, fun a a0 a1 => ?_⟩
  · exact w.isAmple hP.1 n size2
  · exact w.base_change_iso hF v r hP.1 h0 b s (fun t i p => isUnit_ratio (S.sign_condition b l v s r curveParamPoint) Ψ K ⟨C', t, i, p⟩) x y' hy' _
      hz'
  · exact w.exists_presentation n size2
  · obtain ⟨x, hx⟩ := pt a
    have := w.pair2 hF h0 l curveParamPoint A y inj hy n a0 a1 x hx
    rw [hStepAux5, ← hz] at this
    exact this

end EquivariantFiltrationPair

theorem three_point_line_family_exists (b : BaseIngredients) (S : WeightedCopyFamily.AuxiliaryParameterEstimates) : ThreePointLineFamilyExists :=
  EquivariantFiltrationPair.final_consequence (fun _ _ => inferInstance) b S _ (𝟙 _)

end ArithmeticCore.SmoothCurveData.MainAssembly
