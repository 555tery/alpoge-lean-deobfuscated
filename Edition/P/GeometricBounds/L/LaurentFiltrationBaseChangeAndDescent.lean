/- Reading edition
Proves compatibility of Laurent operations and filtration properties with coefficient maps
and constructs a standard filtration over a subring containing the required coefficients.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.BaseChange
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

def mapRingHom3 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* R')
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

theorem laurent_base_change_apply (ρ : R →+* R') (y : R⸨X⸩) : mapRingHom3 ρ y = y.map ρ := rfl

theorem map_smul7 (ρ : R →+* R') (a : R) (y : R⸨X⸩) : (a • y).map ρ = ρ a • y.map ρ := by
  ext n; simp

theorem map_single2 (ρ : R →+* R') (n : ℤ) (a : R) : (single n a).map ρ = single n (ρ a) := by
  ext m; simp [HahnSeries.coeff_single]; split_ifs <;> simp

theorem derivative_map5 (ρ : R →+* R') (y : R⸨X⸩) :
    (LaurentSeries.derivative R y).map ρ = LaurentSeries.derivative R' (y.map ρ) := by
  ext n; simp

theorem map_injective5 {R₀ : Type} [CommRing R₀] {ρ : R₀ →+* R} (hρ : Function.Injective ρ) :
    Function.Injective fun y : R₀⸨X⸩ => y.map ρ := by
  intro y z h
  ext n
  exact hρ (by simpa using congrArg (fun w : R⸨X⸩ => w.coeff n) h)

theorem finite_nonzero_nonpos_coeffs (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hl' : y.coeff (-(l : ℤ)) ≠ 0 := hl
  simp only [Set.mem_Iic]
  by_contra h
  exact hl' (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem map_filtration_functional (ρ : R →+* R') (C : SaturatedFiltration R g) (i : ℕ) (y : R⸨X⸩) :
    (C.map ρ).partner_orientation_spec i (y.map ρ) = ρ (C.partner_orientation_spec i y) := by
  simp only [SaturatedFiltration.partner_orientation_spec, map_sub, HahnSeries.map_coeff, SaturatedFiltration.map]
  rw [map_finsum ρ]
  · simp [map_mul]
  · exact (finite_nonzero_nonpos_coeffs y).subset fun l hl => by
      simp only [Function.mem_support] at hl
      exact left_ne_zero_of_mul hl

theorem binaryValuesInput_map (ρ : R →+* R') (C : SaturatedFiltration R g) : (C.map ρ).base_scale_input = ρ C.base_scale_input := by
  rw [SaturatedFiltration.base_scale_input, SaturatedFiltration.base_scale_input, RingHom.map_det]
  congr 1
  ext h h'
  show _ = ρ (C.partner_orientation_spec C.top _)
  rw [← map_filtration_functional]
  rw [← laurent_base_change_apply, map_mul, map_mul, laurent_base_change_apply, laurent_base_change_apply, laurent_base_change_apply,
    map_single2, derivative_map5, ρ.map_one]
  rfl

theorem map_mem_span_image (ρ : R →+* R') {s : Set R⸨X⸩} {y : R⸨X⸩} (hy : y ∈ Submodule.span R s) :
    y.map ρ ∈ Submodule.span R' ((fun z : R⸨X⸩ => z.map ρ) '' s) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [← laurent_base_change_apply, map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [← laurent_base_change_apply, map_add]; exact add_mem hx hz
  | smul a x _ hx => rw [map_smul7]; exact Submodule.smul_mem _ _ hx

theorem isStandard_map2 (ρ : R →+* R') {C : SaturatedFiltration R g} (hC : C.IsStandard) : (C.map ρ).IsStandard where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one, ← laurent_base_change_apply, map_one]
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj, ← laurent_base_change_apply, map_zero]
  coeffSingle j hj i hi := by
    show ((C.f j).map ρ).coeff _ = _
    rw [HahnSeries.map_coeff, hC.coeffSingle j hj i hi]
    split_ifs <;> simp
  mul i j := by
    have h := map_mem_span_image ρ (hC.mul i j)
    rw [← Set.range_comp] at h
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← laurent_base_change_apply, ← laurent_base_change_apply, ← map_mul]
    exact h

theorem matched_generated_map (ρ : R →+* R') {C : SaturatedFiltration R g} (h : C.MatchedGenerated) : (C.map ρ).MatchedGenerated := by
  refine ⟨?_, fun k hk hkLeG2 => ?_⟩
  · show (C.f (2 * g)).map ρ = _
    rw [h.1, map_single2, map_one]
  · show ((C.f (C.top + 2 * g - k)).map ρ).coeff _ = 0
    rw [HahnSeries.map_coeff]
    exact (congrArg ρ (h.2 k hk hkLeG2)).trans (map_zero ρ)

theorem map_mem_filtration_ring (ρ : R →+* R') {C : SaturatedFiltration R g} {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y.map ρ ∈ (C.map ρ).ring := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [algebraMap_eq_single_zero, map_single2, ← algebraMap_eq_single_zero]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz => rw [← laurent_base_change_apply, map_add]; exact add_mem hx hz
  | mul x z _ _ hx hz => rw [← laurent_base_change_apply, map_mul]; exact mul_mem hx hz

theorem equivariant_basis_change_map (ρ : R →+* R') {C C' : SaturatedFiltration R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    {Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩} (h : C.EquivariantBasisChanges C' μ Φ) (hPhiAux : IsLeadingScaledAuto (Units.map (ρ : R →* R') μ) Φ')
    (hcomm : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).EquivariantBasisChanges (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  refine ⟨hPhiAux, le_antisymm ?_ ?_⟩
  · rw [Subalgebra.map_le, SaturatedFiltration.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    show Φ' ((C.f j).map ρ) ∈ (C'.map ρ).ring
    rw [hcomm]
    apply map_mem_filtration_ring
    rw [← h.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · rw [SaturatedFiltration.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hj : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hj
    obtain ⟨y, hy, hyAux6⟩ := Subalgebra.mem_map.1 hj
    refine Subalgebra.mem_map.2 ⟨y.map ρ, map_mem_filtration_ring ρ hy, ?_⟩
    show Φ' (y.map ρ) = (C'.f j).map ρ
    rw [hcomm]
    exact congrArg (fun w : R⸨X⸩ => w.map ρ) hyAux6

open Classical in
def renameWittVariables {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (y : R⸨X⸩) : R₀⸨X⸩ where
  coeff n := if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)
  isPWO_support' := y.isPWO_support.mono fun n hn => by
    by_contra h
    have h0 : y.coeff n = 0 := by simpa using h
    exact hn (by simp [h0])

open Classical in
theorem map_lift_laurent_coefficients {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) {y : R⸨X⸩} (hy : ∀ n, y.coeff n ∈ ρ.range) :
    (renameWittVariables ρ y).map ρ = y := by
  ext n
  show ρ (if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)) = y.coeff n
  split_ifs with h
  · rw [map_zero, h]
  · exact Function.invFun_eq (hy n)

theorem descend_standard_filtration {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (hρ : Function.Injective ρ)
    {C : SaturatedFiltration R g} (hC : C.IsStandard) (hDecomp : ∀ y, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hc : ∀ j w, C.c j w ∈ ρ.range) :
    ∃ C₀ : SaturatedFiltration R₀ g, C₀.IsStandard ∧ C₀.map ρ = C ∧ (C.MatchedGenerated → C₀.MatchedGenerated) ∧ (C.IsAdmissibleZeta → C₀.IsAdmissibleZeta) := by
  have hrange : ∀ j n, (C.f j).coeff n ∈ ρ.range := fun j n => by
    simpa [SaturatedFiltration.c] using hc j (n + j)
  let C₀ : SaturatedFiltration R₀ g := ⟨C.order_nonpos_and_gap_encard_eq, fun j => renameWittVariables ρ (C.f j)⟩
  have hf : ∀ j, (C₀.f j).map ρ = C.f j := fun j => map_lift_laurent_coefficients ρ (hrange j)
  have hinj := map_injective5 hρ
  have hcoeff : ∀ j n, ρ ((C₀.f j).coeff n) = (C.f j).coeff n := fun j n => by
    rw [← HahnSeries.map_coeff, hf]
  have hMapEq12 : C₀.map ρ = C := by
    show SaturatedFiltration.mk C.order_nonpos_and_gap_encard_eq (fun j => (renameWittVariables ρ (C.f j)).map ρ) = C
    simp only [map_lift_laurent_coefficients ρ (hrange _)]
  refine ⟨C₀, ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩, hMapEq12, fun hN => ?_,
    fun hE j w hw => ?_⟩
  · apply hinj
    simp only [hf, hC.one]
    rw [← laurent_base_change_apply, map_one]
  · apply hinj
    simp only [hf, hC.zero j hj]
    rw [← laurent_base_change_apply, map_zero]
  · apply hρ
    rw [hcoeff, hC.coeffSingle j hj i hi]
    split_ifs <;> simp
  · set P₀ := C₀.f i * C₀.f j
    have hP : P₀.map ρ = C.f i * C.f j := by
      rw [← laurent_base_change_apply, map_mul, laurent_base_change_apply, laurent_base_change_apply, hf, hf]
    have hmem : C.f i * C.f j ∈ C.ring :=
      mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)
    have hfin : (Function.support fun l : ℕ => P₀.coeff (-(l : ℤ)) • C₀.f l).Finite :=
      (finite_nonzero_nonpos_coeffs P₀).subset fun l hl => by
        simp only [Function.mem_support] at hl
        exact fun h0 => hl (by rw [h0, zero_smul])
    have hPZeroExpansion : P₀ = ∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l := by
      apply hinj
      show P₀.map ρ = (∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l).map ρ
      rw [← laurent_base_change_apply, ← laurent_base_change_apply, map_finsum (mapRingHom3 ρ) hfin]
      simp only [laurent_base_change_apply, map_smul7, hf]
      rw [hP, (hDecomp _).1 hmem]
      congr 1
      ext1 l
      rw [← HahnSeries.map_coeff, hP]
    rw [hPZeroExpansion, finsum_eq_sum _ hfin]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · refine ⟨hinj ?_, fun k hk hkLeG2 => hρ ?_⟩
    · show (C₀.f (2 * g)).map ρ = (single (-(2 * g : ℕ) : ℤ) (1 : R₀)).map ρ
      rw [hf, hN.1, map_single2, ρ.map_one]
    · show ρ ((C₀.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ))) = ρ 0
      rw [hcoeff, map_zero]
      exact hN.2 k hk hkLeG2
  · apply hρ
    show ρ ((C₀.f j).coeff (w - j)) = ρ 0
    rw [hcoeff, map_zero]
    exact hE j w hw

end ArithmeticCore.MilnorWood2.Genus2.BaseChange
