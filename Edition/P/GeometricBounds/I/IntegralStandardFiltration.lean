/- Reading edition
Constructs a standard saturated filtration whose ring is the image of a smooth integral
model and whose coefficients have finite absolute value at most one.
-/

import P.GeometricBounds.D.DivisorHeightReductionFramework

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Divisor2.IntegralFiltration2

open ArithmeticCore.MilnorWood2 ArithmeticCore.MilnorWood2.Genus2 ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

private theorem finite_place_le_one_iff_valuation_le_one3 {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (a : F) : w a ≤ 1 ↔ (NumberField.FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem exists_integral_standard_filtration (cells : CellDecomposition) {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 0 < g)
    {A : Subalgebra F F⸨X⸩} (hA : IsPointedCurve2 g A) {w : FinitePlace F} {ι : A →ₐ[F] F⸨X⸩} {μ : F}
    {O : Subring F} {B : Subalgebra O A} (hB : IsSmoothIntegralModel g w.1 ι μ B) :
    ∃ E : SaturatedFiltration F g, E.IsStandard ∧ E.ring = ι.range ∧ ∀ l n, w ((E.f l).coeff n) ≤ 1 := by
  obtain ⟨-, hValEq, hData3⟩ := hA
  obtain ⟨⟨hμ, orderSpec, hMon⟩, hO, hB, hSpan, -⟩ := hB
  have polynomial_action := cells.polynomial_action
  have hValSubring : O = ((NumberField.FinitePlace.maximalIdeal w).valuation F).integer := by
    ext a
    exact (hO a).trans (finite_place_le_one_iff_valuation_le_one3 w a)
  have : IsDiscreteValuationRing O := hValSubring ▸ inferInstance
  have : IsFractionRing O F := hValSubring ▸ inferInstance
  have hOrderNonpos : ∀ f ∈ ι.range, f.order ≤ 0 := by
    intro f hf
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
    rw [(orderSpec a).1]
    exact hValEq a.1 a.2
  have hGapCard : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -k}.encard = g := by
    rw [← hData3]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have := h (ι ⟨f, hf⟩) (AlgHom.mem_range_self _ _)
      rwa [(orderSpec _).1] at this
    · intro h f hf
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
      rw [(orderSpec a).1]
      exact h a.1 a.2
  obtain ⟨C', hMoveAux, -, hCellRange⟩ := (polynomial_action.hMinimalVectors F g ι.range).1 hOrderNonpos hGapCard
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  have hIotaSmul : ∀ (c : F) (y : A), ι (c • y) = c • ι y := fun c y => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, smul_eq_algebraMap_mul]
  have hCoeffLe6 : ∀ (x : A) (n : ℤ), x ∈ B → w ((ι x).coeff n) ≤ 1 := fun x n hx => (hB x).1 hx n
  have hMapAux14 : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C'.ring, IsMonicPole j y ∧
      SupportedIn (algebraMap O F).range y := by
    intro j hj
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := hMon j hj
    have hfR : f ∈ ι.range := by
      clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact AlgHom.mem_range_self _ _
      | zero => exact Subalgebra.zero_mem _
      | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
      | smul c y _ hy => exact smul_mem_laurent_subalgebra _ c hy
    refine ⟨f, hCellRange ▸ hfR, ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hfo ▸ hn)⟩,
      fun n => ⟨⟨f.coeff n, (hO _).2 (hfw n)⟩, rfl⟩⟩
    rw [← hfo, ← HahnSeries.leadingCoeff_eq, hfl]
  have hint : ∀ x : A, ∃ a : F, a ≠ 0 ∧ w a ≤ 1 ∧ ∀ n, w ((a • ι x).coeff n) ≤ 1 := by
    intro x
    have hx : x ∈ Submodule.span F (B : Set A) := hSpan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by simp, fun n => by simpa using hCoeffLe6 y n hy⟩
    | zero => exact ⟨1, one_ne_zero, by simp, fun n => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha0, hValLe25, ha⟩ := hy
      obtain ⟨c, hc0, hc1, hc⟩ := hz
      refine ⟨a * c, mul_ne_zero ha0 hc0, ?_, fun n => ?_⟩
      · rw [map_mul]
        exact hm1 _ _ hValLe25 (by positivity) hc1
      · have he : ((a * c) • ι (y + z)).coeff n = c * (a • ι y).coeff n + a * (c • ι z).coeff n := by
          simp only [map_add, HahnSeries.coeff_smul, HahnSeries.coeff_add, smul_eq_mul]
          ring
        rw [he]
        refine (NumberField.FinitePlace.add_le w _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
        · exact hm1 _ _ hc1 (by positivity) (ha n)
        · exact hm1 _ _ hValLe25 (by positivity) (hc n)
    | smul c y _ hy =>
      obtain ⟨a, ha0, hValLe25, ha⟩ := hy
      by_cases hc : w c ≤ 1
      · refine ⟨a, ha0, hValLe25, fun n => ?_⟩
        have he : (a • ι (c • y)).coeff n = c * (a • ι y).coeff n := by
          simp only [hIotaSmul, HahnSeries.coeff_smul, smul_eq_mul]
          ring
        rw [he, map_mul]
        exact hm1 _ _ hc (by positivity) (ha n)
      · have hc0 : c ≠ 0 := by
          rintro rfl
          simp at hc
        refine ⟨a * c⁻¹, mul_ne_zero ha0 (inv_ne_zero hc0), ?_, fun n => ?_⟩
        · rw [map_mul, map_inv₀]
          exact hm1 _ _ hValLe25 (by positivity) (inv_le_one_of_one_le₀ (le_of_not_ge hc))
        · have he : ((a * c⁻¹) • ι (c • y)).coeff n = (a • ι y).coeff n := by
            simp only [hIotaSmul, HahnSeries.coeff_smul, smul_eq_mul]
            field_simp
          rw [he]
          exact ha n
  have hScale9 : ∀ h < 2 * g, ∃ a ≠ (0 : F),
      SupportedIn (algebraMap O F).range (a • C'.f h) := by
    intro h _
    have hmem : C'.f h ∈ ι.range := hCellRange ▸ Algebra.subset_adjoin ⟨h, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).1 hmem
    obtain ⟨a, ha0, -, ha⟩ := hint x
    exact ⟨a, ha0, fun n => ⟨⟨_, (hO _).2 (hx ▸ ha n)⟩, rfl⟩⟩
  obtain ⟨D, hDSpec, hDAux8, -⟩ := cells.model O F g C' hg hMoveAux hMapAux14 hScale9
  have hReduceSpec := (polynomial_action.hReduce O g D hDSpec).2.2.2.2.2.1 F (algebraMap O F)
  refine ⟨D.map (algebraMap O F), hReduceSpec.1, hDAux8.trans hCellRange, fun l n => ?_⟩
  change w (((D.f l).map (algebraMap O F)).coeff n) ≤ 1
  rw [HahnSeries.map_coeff]
  exact (hO _).1 ((D.f l).coeff n).2

end ArithmeticCore.MilnorWood2.StepBounds.Divisor2.IntegralFiltration2
