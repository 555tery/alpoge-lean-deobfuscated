/- Reading edition
Lifts an admissible standard filtration over the residue field of a valuation ring to a
standard filtration with the same ring over the fraction field whose basis elements are
integral and reduce to the residue basis.
-/

import P.GeometricBounds.R.ResidueSubalgebraOfLaurentRing

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ResidueFiltrationLifting

open ArithmeticCore.MilnorWood2.Genus2 ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ResidueSubalgebra

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]


theorem exists_integral_lift_with_nongap_coeffs {g : ℕ} (C : SaturatedFiltration K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, IsMonicPole j y ∧ SupportedIn (algebraMap O K).range y)
    (Cb : SaturatedFiltration (ResidueField O) g) (hC2 : Cb.IsStandard) (hBeMap : Cb.IsAdmissibleZeta) (hCbAux : Cb.ring = reductionSubalgebra C.ring)
    (j N : ℕ) (hj : j ∉ Cb.order_nonpos_and_gap_encard_eq) (hJMem : j ≤ N) (hN : 2 * g ≤ N + 1) :
    ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧ (∀ n < -(N : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ Cb.order_nonpos_and_gap_encard_eq, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  classical
  set T : Finset ℕ := (Finset.range (N + 1)).filter (· ∉ Cb.order_nonpos_and_gap_encard_eq) with hT
  have hlift : ∀ l : T, ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = Cb.f l ∧
      ∀ n < -(N : ℤ), y.coeff n = 0 := by
    intro l
    have hl := Finset.mem_filter.1 l.2
    have hLevelParam := Finset.mem_range.1 hl.1
    refine residue_reduction_of_mem C hg hy ?_ N hN ?_
    · rw [← hCbAux]; exact Algebra.subset_adjoin ⟨l, rfl⟩
    · intro n hn
      have := hBeMap l (n + l) (by omega)
      simpa [SaturatedFiltration.c] using this
  choose y hyA hyr hClosed3 using hlift
  let M : Matrix T T O := Matrix.of fun l i => (y l).coeff (-(i : ℤ))
  have hMr : M.map (residue O) = 1 := by
    ext l i
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have := congrArg (fun z => HahnSeries.coeff z (-((i : ℕ) : ℤ))) (hyr l)
    simp only [HahnSeries.map_coeff] at this
    rw [this, hC2.coeffSingle l (Finset.mem_filter.1 l.2).2 i (Finset.mem_filter.1 i.2).2]
    by_cases h : l = i
    · subst h; simp
    · have h' : (i : ℕ) ≠ l := fun e => h (Subtype.ext e.symm)
      simp [h, h']
  have hDetAux4 : IsUnit M.det := by
    have h1 : residue O M.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hMr, Matrix.det_one]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h1]; exact one_ne_zero)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hDetAux4
  let jMap : T := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj⟩⟩
  have hCoeffBound : ∀ n, (∑ l, HahnSeries.C (M⁻¹ jMap l) * y l).coeff n = ∑ l, M⁻¹ jMap l * (y l).coeff n := by
    intro n
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨∑ l, HahnSeries.C (M⁻¹ jMap l) * y l, ?_, ?_, ?_⟩
  · have : (∑ l, HahnSeries.C (M⁻¹ jMap l) * y l).map (algebraMap O K) =
        ∑ l, HahnSeries.C (algebraMap O K (M⁻¹ jMap l)) * (y l).map (algebraMap O K) := by
      change laurentSeriesMap3 (algebraMap O K) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]
      congr 1
      exact HahnSeries.map_C _ _
    rw [this]
    refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ (hyA l)
    rw [HahnSeries.C_apply, ← algebraMap_eq_single_zero]
    exact Subalgebra.algebraMap_mem _ _
  · intro n hn
    rw [hCoeffBound]
    exact Finset.sum_eq_zero fun l _ => by rw [hClosed3 l n hn, mul_zero]
  · intro i hi upperScaleNN
    have hiAux2 : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
    rw [hCoeffBound]
    have := congrFun (congrFun hinv jMap) ⟨i, hiAux2⟩
    rw [Matrix.mul_apply] at this
    simp only [M, Matrix.of_apply] at this
    rw [this, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [jMap]
    · have h' : jMap ≠ ⟨i, hiAux2⟩ := fun e => h (congrArg Subtype.val e).symm
      simp [h, h']


private theorem nth_nongap_bij_below_two_genus {g : ℕ} (G : Finset ℕ) (hG : G.card = g) (hGBound3 : ∀ i ∈ G, 1 ≤ i ∧ i < 2 * g) :
    (∀ a : Fin g, Nat.nth (· ∉ G) a ∉ G ∧ Nat.nth (· ∉ G) a < 2 * g) ∧
    Function.Injective (fun a : Fin g => Nat.nth (· ∉ G) a) ∧
    ∀ i < 2 * g, i ∉ G → ∃ a : Fin g, Nat.nth (· ∉ G) a = i := by
  classical
  have hinf : (Set.ofPred (· ∉ G)).Infinite := by
    have : Set.ofPred (· ∉ G) = (↑G : Set ℕ)ᶜ := rfl
    rw [this]; exact G.finite_toSet.infinite_compl
  have hCount : Nat.count (· ∉ G) (2 * g) = g := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_not, Finset.card_sdiff]
    have hsub : G ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (hGBound3 i hi).2
    have : Finset.filter (· ∈ G) (Finset.range (2 * g)) = G := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨(hGBound3 i h).2, h⟩⟩
    rw [this, Finset.card_range, Finset.inter_eq_left.2 hsub, hG]
    omega
  refine ⟨fun a => ⟨Nat.nth_mem_of_infinite hinf a, Nat.nth_lt_of_lt_count (by rw [hCount]; exact a.2)⟩,
    fun a b h => Fin.ext (Nat.nth_injective hinf h), fun i hi hiBound5 => ?_⟩
  refine ⟨⟨Nat.count (· ∉ G) i, ?_⟩, Nat.nth_count hiBound5⟩
  rw [← hCount]; exact Nat.count_strict_mono hiBound5 hi

private theorem eq_basis_of_nongap_coeffs {R : Type} [CommRing R] {g : ℕ} (D : SaturatedFiltration R g) (hD : D.IsStandard)
    (hb : ∀ y : R⸨X⸩, y ∈ D.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • D.f l) {y : R⸨X⸩} (hy : y ∈ D.ring) (j : ℕ)
    (hyc : ∀ l ∉ D.order_nonpos_and_gap_encard_eq, y.coeff (-(l : ℤ)) = if l = j then 1 else 0) (hj : j ∉ D.order_nonpos_and_gap_encard_eq) : y = D.f j := by
  rw [(hb y).1 hy, finsum_eq_single _ j]
  · rw [hyc j hj, if_pos rfl, one_smul]
  · intro l hl
    by_cases hGScale : l ∈ D.order_nonpos_and_gap_encard_eq
    · rw [hD.zero l hGScale, smul_zero]
    · rw [hyc l hGScale, if_neg hl, zero_smul]

private theorem mem_span_low_nongap_basis {g : ℕ} {C : SaturatedFiltration K g} (hg : 0 < g) (hC : C.IsStandard)
    (hb : ∀ y : K⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hsurj : ∀ i < 2 * g, i ∉ C.order_nonpos_and_gap_encard_eq → ∃ a : Fin g, Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a = i)
    {y : K⸨X⸩} (hy : y ∈ C.ring) (hLow4 : ∀ n < -((2 * g - 1 : ℕ) : ℤ), y.coeff n = 0) :
    y ∈ Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a)) := by
  classical
  rw [(hb y).1 hy, finsum_eq_sum_of_support_subset _ (s := Finset.range (2 * g))]
  · refine Submodule.sum_mem _ fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    by_cases hGScale : l ∈ C.order_nonpos_and_gap_encard_eq
    · rw [hC.zero l hGScale, smul_zero]; exact Submodule.zero_mem _
    · obtain ⟨a, ha⟩ := hsurj l hl hGScale
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by simp [ha]⟩)
  · intro l hl
    simp only [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (by rw [hLow4 _ (by omega), zero_smul])

private theorem map_nongap_coeff_kronecker {R : Type} [CommRing R] (σ : O →+* R) (S : Finset ℕ) {e : O⸨X⸩} {j N : ℕ}
    (hJMem : j ≤ N) (heN : ∀ n < -(N : ℤ), e.coeff n = 0)
    (hec : ∀ i ∉ S, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    ∀ l ∉ S, (e.map σ).coeff (-(l : ℤ)) = if l = j then 1 else 0 := by
  intro l hl
  simp only [HahnSeries.map_coeff]
  by_cases hLevelParam : l ≤ N
  · rw [hec l hl hLevelParam]; split_ifs <;> simp
  · rw [heN _ (by omega), if_neg (by omega), map_zero]

theorem exists_standard_lift_from_residue (hS : FiltrationProperties) {g : ℕ} (C : SaturatedFiltration K g) (hg : 0 < g) (hC : C.IsStandard)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, IsMonicPole j y ∧ SupportedIn (algebraMap O K).range y)
    (Cb : SaturatedFiltration (ResidueField O) g) (hC2 : Cb.IsStandard) (hBeMap : Cb.IsAdmissibleZeta) (hCbAux : Cb.ring = reductionSubalgebra C.ring) :
    ∃ C' : SaturatedFiltration K g, C'.IsStandard ∧ C'.order_nonpos_and_gap_encard_eq = Cb.order_nonpos_and_gap_encard_eq ∧ C'.ring = C.ring ∧
      ∀ j, ∃ y : O⸨X⸩, y.map (algebraMap O K) = C'.f j ∧ y.map (residue O) = Cb.f j := by
  classical
  set S := Cb.order_nonpos_and_gap_encard_eq with hS4
  obtain ⟨hDLe4, hRangeBound6, hCardBound12⟩ := nth_nongap_bij_below_two_genus S hC2.card hC2.range
  obtain ⟨hSRel, hInjective19, hComparison31⟩ := nth_nongap_bij_below_two_genus C.order_nonpos_and_gap_encard_eq hC.card hC.range
  have hBAux6 := (hS.hReduce K g C hC).1
  have hE : ∀ b : Fin g, ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧
      (∀ n < -((2 * g - 1 : ℕ) : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ S, i ≤ 2 * g - 1 → e.coeff (-(i : ℤ)) = if i = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    exists_integral_lift_with_nongap_coeffs C hg hy Cb hC2 hBeMap hCbAux _ _ (hDLe4 b).1 (by have := (hDLe4 b).2; omega) (by omega)
  choose e heAux3 heN hec using hE
  set E : Fin g → K⸨X⸩ := fun b => (e b).map (algebraMap O K) with hEEq
  have hComponent : ∀ b, ∀ l ∉ S, (E b).coeff (-(l : ℤ)) = if l = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    map_nongap_coeff_kronecker _ S (by have := (hDLe4 b).2; omega) (heN b) (hec b)
  set V := Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a)) with hV
  have hExtra : Submodule.span K (Set.range E) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine mem_span_low_nongap_basis hg hC hBAux6 hComparison31 (heAux3 b) fun n hn => ?_
    simp only [hEEq, HahnSeries.map_coeff, heN b n hn, map_zero]
  have hEIndependent2 : LinearIndependent K E := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ b
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single b] at this
    · rw [hComponent b _ (hDLe4 b).1, if_pos rfl, mul_one] at this; exact this
    · intro b' _ hb'
      rw [hComponent b' _ (hDLe4 b).1, if_neg (fun h => hb' (hRangeBound6 h).symm), mul_zero]
    · simp
  have hSpan : Submodule.span K (Set.range E) = V := by
    have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_le hExtra ?_
    rw [finrank_span_eq_card hEIndependent2]
    exact finrank_range_le_card (R := K) (fun a : Fin g => C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a))
  have hunit : IsUnit (C.gapMinorDet (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) S) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hNz2, hWitness⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hNz2
    set w := ∑ a, v a • C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a) with hw
    have hwV : w ∈ Submodule.span K (Set.range E) := by
      rw [hSpan]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hwV
    have hBeta : β = 0 := by
      funext b
      have h1 := congrFun hWitness b
      simp only [Matrix.vecMul, dotProduct, SaturatedFiltration.gapMinorDet, Matrix.of_apply, AlgEquiv.coe_refl, id_eq,
        Pi.zero_apply] at h1
      have h2 := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
      simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at h2
      rw [Finset.sum_eq_single b] at h2
      · rw [hComponent b _ (hDLe4 b).1, if_pos rfl, mul_one] at h2
        rw [h2]
        simpa using h1
      · intro b' _ hb'
        rw [hComponent b' _ (hDLe4 b).1, if_neg (fun h => hb' (hRangeBound6 h).symm), mul_zero]
      · simp
    have hw0 : w = 0 := by rw [← hβ, hBeta]; simp
    funext a
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a : ℕ) : ℤ))) hw0
    simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · rw [hC.coeffSingle _ (hSRel a).1 _ (hSRel a).1, if_pos rfl, mul_one] at this; exact this
    · intro a' _ ha'
      rw [hC.coeffSingle _ (hSRel a').1 _ (hSRel a).1, if_neg (fun h => ha' (hInjective19 h).symm), mul_zero]
    · simp
  obtain ⟨C', hC', hData3, hiso⟩ := (hS.move K g C 1 AlgEquiv.refl S hC (hS.base2 K).1
    ⟨hC2.card, hC2.range⟩).1 hunit
  have hMulEq : C'.ring = C.ring := by
    rw [← hiso.2]
    ext x
    simp [Subalgebra.mem_map]
  have hBaseBound10 := (hS.hReduce K g C' hC').1
  have hResidueBound := (hS.hReduce (ResidueField O) g Cb hC2).1
  refine ⟨C', hC', hData3, hMulEq, fun j => ?_⟩
  by_cases hj : j ∈ S
  · refine ⟨0, ?_, ?_⟩
    · rw [hC'.zero j (hData3 ▸ hj)]; ext; simp
    · rw [hC2.zero j hj]; ext; simp
  · obtain ⟨e, heAux3, heN, hec⟩ := exists_integral_lift_with_nongap_coeffs C hg hy Cb hC2 hBeMap hCbAux j (max j (2 * g - 1)) hj
      (le_max_left _ _) (by omega)
    refine ⟨e, ?_, ?_⟩
    · refine eq_basis_of_nongap_coeffs C' hC' hBaseBound10 (hMulEq ▸ heAux3) j ?_ (hData3 ▸ hj)
      rw [hData3]
      exact map_nongap_coeff_kronecker _ S (le_max_left _ _) heN hec
    · refine eq_basis_of_nongap_coeffs Cb hC2 hResidueBound (hCbAux ▸ ⟨e, heAux3, rfl⟩) j ?_ hj
      exact map_nongap_coeff_kronecker _ S (le_max_left _ _) heN hec

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ResidueFiltrationLifting
