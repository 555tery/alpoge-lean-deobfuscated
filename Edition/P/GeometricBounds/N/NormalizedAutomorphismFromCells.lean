/- Reading edition
Constructs from a cell decomposition a normalized Laurent automorphism matching an order
preserving embedding, using finite weighted sums of basis elements indexed by negative
coefficients.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Approximation3.AuxiliaryBounds3.NormalizedAutomorphism
open Genus2 Genus2.LaurentFiltrations

private theorem finite_negCoeff_support {E : Type} [Field E] (y : E⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Set.mem_Iic]
  by_contra h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem order_eq_of_first_nonzero2 {E : Type} [Field E] {x : E⸨X⸩} {n : ℤ} (h : x.coeff n ≠ 0)
    (hl : ∀ m < n, x.coeff m = 0) : x.order = n := by
  have hx := HahnSeries.ne_zero_of_coeff_ne_zero h
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h) (not_lt.mp fun hlt => ?_)
  have h0 := hl _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h0
  exact hx (HahnSeries.leadingCoeff_eq_zero.mp h0)

private def principalPartEval {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • u l

private theorem weightedSum_support_finite {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • u l).Finite :=
  (finite_negCoeff_support y).subset fun l hl h => hl (by simp only [h, zero_smul])

private theorem principalPartEval_add {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y y' : E⸨X⸩) :
    principalPartEval u (y + y') = principalPartEval u y + principalPartEval u y' := by
  unfold principalPartEval
  rw [← finsum_add_distrib (weightedSum_support_finite u y) (weightedSum_support_finite u y')]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_add, add_smul]

private theorem principalPartEval_smul {E : Type} [Field E] (u : ℕ → E⸨X⸩) (c : E) (y : E⸨X⸩) :
    principalPartEval u (c • y) = c • principalPartEval u y := by
  unfold principalPartEval
  rw [smul_finsum' c (weightedSum_support_finite u y)]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_smul]

private theorem principalPartEval_zero {E : Type} [Field E] (u : ℕ → E⸨X⸩) : principalPartEval u 0 = 0 := by
  simp [principalPartEval]

private theorem finsum_eq_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) (hf : ∀ l, N ≤ l → f l = 0) :
    ∑ᶠ l, f l = ∑ l ∈ Finset.range N, f l :=
  finsum_eq_sum_of_support_subset f fun l hl => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (hf l (not_lt.mp h))

private theorem coeff_eq_zero_beyond_order {E : Type} [Field E] (y : E⸨X⸩) (l : ℕ) (hl : (-y.order).toNat < l) :
    y.coeff (-(l : ℤ)) = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (by omega)

private theorem weightedSum_leading_coeff {E : Type} [Field E] (u : ℕ → E⸨X⸩) (hu : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0)
    (y : E⸨X⸩) (L : ℕ) (hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0) :
    (∀ n < -(L : ℤ), (principalPartEval u y).coeff n = 0) ∧
      (principalPartEval u y).coeff (-(L : ℤ)) = y.coeff (-(L : ℤ)) * (u L).coeff (-(L : ℤ)) := by
  have hsum : principalPartEval u y = ∑ l ∈ Finset.range (L + 1), y.coeff (-(l : ℤ)) • u l :=
    finsum_eq_sum_range _ _ fun l hl => by rw [hL l (by omega), zero_smul]
  rw [hsum]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [HahnSeries.coeff_smul, hu l n (by omega), smul_zero]
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single L]
    · rw [HahnSeries.coeff_smul, smul_eq_mul]
    · intro l hl hNonzero
      rw [Finset.mem_range] at hl
      rw [HahnSeries.coeff_smul, hu l (-(L : ℤ)) (by omega), smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) h

private theorem map_mul_algebraMap {F E : Type} [Field F] [Field E] [Algebra F E] (x y : F⸨X⸩) :
    (x * y).map (algebraMap F E) = x.map (algebraMap F E) * y.map (algebraMap F E) :=
  HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)

theorem exists_normalized_automorphism (cells : CellDecomposition) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (hA : IsGenusGapAlgebra g A) (ι : A →ₐ[F] E⸨X⸩) (μ : Eˣ)
    (hι : ∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : E) ^ f.1.order * algebraMap F E f.1.leadingCoeff) :
    ∃ Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩, IsLeadingScaledAuto μ Φ ∧ (∀ a : A, Φ (a.1.map (algebraMap F E)) = ι a) ∧
      ∃ C : SaturatedFiltration E g, C.IsStandard ∧ C.ring = Algebra.adjoin E (Set.range ι) := by
  classical
  obtain ⟨C, hC, hWeightMul, hCA⟩ := (cells.polynomial_action.hMinimalVectors F g A).1 hA.1 hA.2
  have hbl := cells.polynomial_action.hReduce F g C hC
  obtain ⟨hMoveAux, -, -, hUnitStalk, -⟩ := hbl.2.2.2.2.2.1 E (algebraMap F E)
  have hCoeffAux15 := cells.polynomial_action.hReduce E g (C.map (algebraMap F E)) hMoveAux
  have hfA : ∀ l, C.f l ∈ A := fun l => by rw [← hCA]; exact Algebra.subset_adjoin ⟨l, rfl⟩
  set ρ := algebraMap F E with hρ
  set b : ℕ → A := fun l => ⟨C.f l, hfA l⟩ with hb
  set u : ℕ → E⸨X⸩ := fun l => ι (b l) with hu
  have hCoeffBelow : ∀ l : ℕ, ∀ n < -(l : ℤ), (C.f l).coeff n = 0 := fun l n hn => by
    have := hWeightMul l (n + l) (by omega)
    simpa [SaturatedFiltration.c] using this
  have hf_top : ∀ l ∉ C.order_nonpos_and_gap_encard_eq, (C.f l).coeff (-(l : ℤ)) = 1 := fun l hl => by
    simpa using hC.coeffSingle l hl l hl
  have hfOrder : ∀ l ∉ C.order_nonpos_and_gap_encard_eq, (C.f l).order = -(l : ℤ) := fun l hl =>
    order_eq_of_first_nonzero2 (by rw [hf_top l hl]; exact one_ne_zero) (hCoeffBelow l)
  have huGap : ∀ l ∈ C.order_nonpos_and_gap_encard_eq, u l = 0 := fun l hl => by
    have : b l = 0 := Subtype.ext (hC.zero l hl)
    simp only [hu, this, map_zero]
  have huOrderLead : ∀ l ∉ C.order_nonpos_and_gap_encard_eq, (u l).order = -(l : ℤ) ∧ (u l).leadingCoeff = (μ : E) ^ (-(l : ℤ)) := by
    intro l hl
    obtain ⟨h1, h2⟩ := hι (b l)
    rw [show ((b l : A) : F⸨X⸩) = C.f l from rfl] at h1 h2
    have hlead : (C.f l).leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, hfOrder l hl, hf_top l hl]
    refine ⟨h1.trans (hfOrder l hl), ?_⟩
    rw [h2, hfOrder l hl, hlead, map_one, mul_one]
  have huCoeffBelow : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0 := fun l n hn => by
    by_cases hl : l ∈ C.order_nonpos_and_gap_encard_eq
    · rw [huGap l hl, HahnSeries.coeff_zero]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [(huOrderLead l hl).1]; exact hn)
  have huLeadCoeff : ∀ l ∉ C.order_nonpos_and_gap_encard_eq, (u l).coeff (-(l : ℤ)) = (μ : E) ^ (-(l : ℤ)) := fun l hl => by
    rw [← (huOrderLead l hl).2, HahnSeries.leadingCoeff_eq, (huOrderLead l hl).1]
  have halg : ∀ c : F, algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (ρ c) := fun c => by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply']
    simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, hρ]
  have hEvalMap5 : ∀ a : A, principalPartEval u (a.1.map ρ) = ι a := by
    intro a
    set N := (-a.1.order).toNat + 1
    have hz : ∀ l, N ≤ l → a.1.coeff (-(l : ℤ)) = 0 := fun l hl => coeff_eq_zero_beyond_order _ l (by omega)
    have hrep : a = ∑ l ∈ Finset.range N, a.1.coeff (-(l : ℤ)) • b l := by
      apply Subtype.ext
      have h := (hbl.1 a.1).1 (by rw [hCA]; exact a.2)
      rw [finsum_eq_sum_range _ N fun l hl => by rw [hz l hl, zero_smul]] at h
      refine h.trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
        Subalgebra.coe_mul, smul_eq_algebraMap_mul]
      rfl
    conv_rhs => rw [hrep]
    rw [map_sum, principalPartEval, finsum_eq_sum_range _ N fun l hl => by simp [hz l hl]]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
      map_mul, AlgHom.commutes, HahnSeries.map_coeff, smul_eq_algebraMap_mul, halg]
  set C' := C.map ρ with hC'
  have hfMap : ∀ l, C'.f l = (C.f l).map ρ := fun l => rfl
  have hEvalBasis : ∀ l, principalPartEval u (C'.f l) = u l := fun l => hEvalMap5 (b l)
  have hSpan : ∀ y ∈ C'.ring, y ∈ Submodule.span E (Set.range C'.f) := by
    intro y hy
    have h := (hCoeffAux15.1 y).1 hy
    rw [finsum_eq_sum_range _ ((-y.order).toNat + 1)
      fun l hl => by rw [coeff_eq_zero_beyond_order y l (by omega), zero_smul]] at h
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hMulBasis2 : ∀ l m, principalPartEval u (C'.f l * C'.f m) = principalPartEval u (C'.f l) * principalPartEval u (C'.f m) := by
    intro l m
    rw [hEvalBasis, hEvalBasis, hfMap, hfMap, ← map_mul_algebraMap]
    exact (hEvalMap5 (b l * b m)).trans (map_mul ι (b l) (b m))
  have hMulSpan : ∀ y ∈ Submodule.span E (Set.range C'.f), ∀ y' ∈ Submodule.span E (Set.range C'.f),
      principalPartEval u (y * y') = principalPartEval u y * principalPartEval u y' := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      intro y' hy'
      induction hy' using Submodule.span_induction with
      | mem x' hx' =>
        obtain ⟨m, rfl⟩ := hx'
        exact hMulBasis2 l m
      | zero => rw [mul_zero, principalPartEval_zero, mul_zero]
      | add x' y' _ _ h1 h2 => rw [mul_add, principalPartEval_add, principalPartEval_add, h1, h2, mul_add]
      | smul c x' _ h =>
        rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul, ← smul_eq_algebraMap_mul, principalPartEval_smul,
          principalPartEval_smul, h, smul_eq_algebraMap_mul, smul_eq_algebraMap_mul, mul_left_comm]
    | zero => intro y' _; rw [zero_mul, principalPartEval_zero, zero_mul]
    | add x x' _ _ h1 h2 =>
      intro y' hy'
      rw [add_mul, principalPartEval_add, principalPartEval_add, h1 y' hy', h2 y' hy', add_mul]
    | smul c x _ h =>
      intro y' hy'
      rw [smul_eq_algebraMap_mul, mul_assoc, ← smul_eq_algebraMap_mul, ← smul_eq_algebraMap_mul, principalPartEval_smul, principalPartEval_smul,
        h y' hy', smul_eq_algebraMap_mul, smul_eq_algebraMap_mul, mul_assoc]
  have hMapBound2 : (1 : F⸨X⸩).map ρ = 1 := by ext n; simp [HahnSeries.coeff_one]
  have hEvalOne3 : principalPartEval u 1 = 1 := by
    have h1 := hEvalMap5 1
    rw [OneMemClass.coe_one, hMapBound2, map_one] at h1
    exact h1
  let ι' : C'.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun y => principalPartEval u y.1
      map_one' := hEvalOne3
      map_mul' := fun y y' => hMulSpan y.1 (hSpan y.1 y.2) y'.1 (hSpan y'.1 y'.2)
      map_zero' := principalPartEval_zero u
      map_add' := fun y y' => principalPartEval_add u y.1 y'.1
      commutes' := fun c => by
        show principalPartEval u (algebraMap E E⸨X⸩ c) = algebraMap E E⸨X⸩ c
        rw [← mul_one (algebraMap E E⸨X⸩ c), ← smul_eq_algebraMap_mul, principalPartEval_smul, hEvalOne3] }
  have hMappedCoeffBelow : ∀ l : ℕ, ∀ n < -(l : ℤ), (C'.f l).coeff n = 0 := fun l n hn => by
    rw [hfMap, HahnSeries.map_coeff, hCoeffBelow l n hn, map_zero]
  have horder : ∀ y : C'.ring, (ι' y).order = y.1.order ∧
      (ι' y).leadingCoeff = (μ : E) ^ y.1.order * y.1.leadingCoeff := by
    rintro ⟨y, hy⟩
    show (principalPartEval u y).order = y.order ∧ (principalPartEval u y).leadingCoeff = (μ : E) ^ y.order * y.leadingCoeff
    by_cases hy0 : y = 0
    · subst hy0
      simp [principalPartEval_zero]
    have hrep : principalPartEval C'.f y = y := ((hCoeffAux15.1 y).1 hy).symm
    have hValEq : y.order ≤ 0 := by
      by_contra hpos
      replace hpos := not_le.mp hpos
      apply hy0
      rw [← hrep, principalPartEval]
      refine finsum_eq_zero_of_forall_eq_zero fun l => ?_
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]
    set L := (-y.order).toNat with hLDef
    have hPointwise3 : y.order = -(L : ℤ) := by omega
    have hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0 := fun l hl => coeff_eq_zero_beyond_order y l hl
    have hyL : y.coeff (-(L : ℤ)) ≠ 0 := by
      rw [← hPointwise3, ← HahnSeries.leadingCoeff_eq]
      exact mt HahnSeries.leadingCoeff_eq_zero.mp hy0
    have hGapLe : L ∉ C.order_nonpos_and_gap_encard_eq := by
      intro hg
      obtain ⟨-, hyc⟩ := weightedSum_leading_coeff C'.f hMappedCoeffBelow y L hL
      rw [hrep, hfMap, hC.zero L hg, HahnSeries.map_coeff, HahnSeries.coeff_zero, map_zero, mul_zero] at hyc
      exact hyL hyc
    obtain ⟨hLow4, htop⟩ := weightedSum_leading_coeff u huCoeffBelow y L hL
    rw [huLeadCoeff L hGapLe] at htop
    have hNonzero : (principalPartEval u y).coeff (-(L : ℤ)) ≠ 0 := by
      rw [htop]
      exact mul_ne_zero hyL (zpow_ne_zero _ μ.ne_zero)
    have hBaseGe := order_eq_of_first_nonzero2 hNonzero hLow4
    refine ⟨hBaseGe.trans hPointwise3.symm, ?_⟩
    rw [HahnSeries.leadingCoeff_eq, hBaseGe, htop, HahnSeries.leadingCoeff_eq, hPointwise3, mul_comm]
  obtain ⟨-, hIsIso, hLiftExists2⟩ := cells.hNormalFormData E g C' μ hMoveAux
  obtain ⟨Φ, hΦ, hPhiSpec15⟩ := hLiftExists2 ι' horder
  have hPhiMem11 : ∀ a : A, Φ (a.1.map ρ) = ι a := by
    intro a
    have := hPhiSpec15 ⟨a.1.map ρ, hUnitStalk a.1 (by rw [hCA]; exact a.2)⟩
    rw [← hEvalMap5 a]
    exact this.symm
  obtain ⟨C'', hOtherStandard, -, hiso⟩ := hIsIso Φ hΦ
  refine ⟨Φ, hΦ, hPhiMem11, C'', hOtherStandard, ?_⟩
  rw [← hiso.2]
  apply le_antisymm
  · show (Algebra.adjoin E (Set.range C'.f)).map (Φ : E⸨X⸩ →ₐ[E] E⸨X⸩) ≤ _
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨b l, (hPhiMem11 (b l)).symm⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨a.1.map ρ, hUnitStalk a.1 (by rw [hCA]; exact a.2), hPhiMem11 a⟩

end ArithmeticCore.MilnorWood2.Approximation3.AuxiliaryBounds3.NormalizedAutomorphism
