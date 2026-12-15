/- Reading edition
Shows that the power condition obstructs integral closedness, follows from specified
coefficient vanishings under normalization, and persists under basis changes and field
extensions.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open ArithmeticCore.MilnorWood2.Genus2
open HahnSeries (single)

variable {K : Type} [Field K]

private theorem ne_zero_and_order_eq_of_first_nonzero_coeff {y : K⸨X⸩} {n : ℤ} (hn : y.coeff n ≠ 0) (hlt : ∀ m < n, y.coeff m = 0) :
    y ≠ 0 ∧ y.order = n := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn rfl
  refine ⟨hy, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ?_⟩
  by_contra h
  exact hy (HahnSeries.coeff_order_eq_zero.mp (hlt _ (not_le.mp h)))

private theorem monic_pole_iff_order_leading_coeff {k : ℕ} {y : K⸨X⸩} :
    IsMonicPole k y ↔ y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · intro h
    obtain ⟨hy, ho⟩ := ne_zero_and_order_eq_of_first_nonzero_coeff (by rw [h.1]; exact one_ne_zero) h.2
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨by rw [← ho, ← HahnSeries.leadingCoeff_eq, hl], fun n hn => ?_⟩
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)

private theorem is_monic_pole_mul {a b : ℕ} {y z : K⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z) :
    IsMonicPole (a + b) (y * z) := by
  rw [monic_pole_iff_order_leading_coeff] at hy hz ⊢
  refine ⟨mul_ne_zero hy.1 hz.1, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy.1 hz.1, hy.2.1, hz.2.1]
    push_cast
    ring
  · rw [HahnSeries.leadingCoeff_mul, hy.2.2, hz.2.2, one_mul]

private theorem monic_pole_pow {a : ℕ} {y : K⸨X⸩} (hy : IsMonicPole a y) (n : ℕ) : IsMonicPole (n * a) (y ^ n) := by
  induction n with
  | zero =>
    simpa using (monic_pole_iff_order_leading_coeff (k := 0) (y := (1 : K⸨X⸩))).2
      ⟨one_ne_zero, HahnSeries.order_one, HahnSeries.leadingCoeff_one⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact is_monic_pole_mul ih hy

private theorem is_monic_pole_single_neg (k : ℕ) : IsMonicPole k (single (-(k : ℤ)) (1 : K)) :=
  ⟨by simp, fun n hn => by simp [hn.ne]⟩

private theorem eq_zero_of_nonpositive_coeffs_zero (hB : BasisReduction) {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {y : K⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ n : ℤ, n ≤ 0 → y.coeff n = 0) : y = 0 := by
  rw [((hB K g C hC).1 y).1 hy]
  have hl : ∀ l : ℕ, y.coeff (-(l : ℤ)) • C.f l = 0 := fun l => by rw [h _ (by omega), zero_smul]
  simp only [hl, finsum_zero]

private theorem simple_monic_pole_not_mem_ring (hE : FieldStructure) {g : ℕ} (hg : 0 < g) {C : SaturatedFiltration K g} (hC : C.IsStandard)
    {T : K⸨X⸩} (hT : IsMonicPole 1 T) : T ∉ C.ring := by
  intro hT4
  have hcard := ((hE K g C.ring).2 C hC rfl).2.1
  have hempty : {k : ℕ | ∀ f ∈ C.ring, f.order ≠ -(k : ℤ)} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    refine ⟨T ^ k, C.ring.pow_mem hT4 k, ?_⟩
    rw [((monic_pole_iff_order_leading_coeff.1 (monic_pole_pow hT k))).2.1]
    simp
  rw [hempty, Set.encard_empty] at hcard
  exact absurd hcard.symm (by exact_mod_cast hg.ne')

private theorem not_integrally_closed_of_power_cond (hE : FieldStructure) {g : ℕ} (hg : 0 < g) {C : SaturatedFiltration K g} (hC : C.IsStandard)
    (hErrorSubspace : C.errorSubspace) : ¬ IsIntegrallyClosed C.ring := by
  obtain ⟨T, hT, hTSpec19⟩ := hErrorSubspace
  intro hic
  let a : C.ring := ⟨T ^ (2 * g), hTSpec19 _ le_rfl⟩
  let b : C.ring := ⟨T ^ (2 * g + 1), hTSpec19 _ (Nat.le_succ _)⟩
  have hdvd : a ^ (2 * g) ∣ b ^ (2 * g) := by
    refine ⟨a, Subtype.ext ?_⟩
    simp only [a, b, SubmonoidClass.coe_pow, MulMemClass.coe_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by omega : 2 * g ≠ 0)).1 hdvd
  have hc' : T ^ (2 * g) * T = T ^ (2 * g) * c.1 := by
    have := congrArg Subtype.val hc
    simpa [a, b, pow_succ] using this
  have hT0 : T ^ (2 * g) ≠ 0 := pow_ne_zero _ (monic_pole_iff_order_leading_coeff.1 hT).1
  have hCountBound : T = c.1 := mul_left_cancel₀ hT0 hc'
  exact simple_monic_pole_not_mem_ring hE hg hC hT (hCountBound ▸ c.2)

private theorem basis_eq_single_of_coeffs_zero (hB : BasisReduction) {g : ℕ} (hg : 0 < g) {C : SaturatedFiltration K g} (hC : C.IsStandard)
    (h2g : ((2 * g : ℕ) : K) ≠ 0) (hN : C.MatchedGenerated) (hdisc : ∀ p ∈ scalingBox g, C.c p.1 p.2 = 0) {j : ℕ}
    (hj1 : 2 * g ≤ j) (hj2 : j ≤ 4 * g + 1) : C.f j = single (-(j : ℤ)) 1 := by
  set z := C.f j with hz
  set t : K⸨X⸩ := single (-(j : ℤ)) 1 with ht
  have hFirstMoment : IsMonicPole j z := (hB K g C hC).2.1 j hj1
  set d := z - t with hd
  have hdc : ∀ n : ℤ, n ≤ (4 * g + 2 : ℤ) ^ 2 - j → d.coeff n = 0 := by
    intro n hn
    rw [hd, HahnSeries.coeff_sub]
    rcases lt_trichotomy n (-(j : ℤ)) with hlt | heq | hgt
    · rw [hFirstMoment.2 n hlt, (is_monic_pole_single_neg (K := K) j).2 n hlt, sub_zero]
    · rw [heq, hFirstMoment.1, (is_monic_pole_single_neg (K := K) j).1, sub_self]
    · have hw : (j, n + j) ∈ scalingBox g := by
        simp only [scalingBox, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hj1, hj2⟩, by omega, by omega⟩
      have := hdisc _ hw
      simp only [SaturatedFiltration.c, add_sub_cancel_right] at this
      rw [← hz] at this
      simp [this, ht, hgt.ne']
  by_contra hNonzero
  have hdNonneg : d ≠ 0 := sub_ne_zero.mpr hNonzero
  set Q := ∑ k ∈ Finset.range (2 * g), z ^ k * t ^ (2 * g - 1 - k) with hQ
  have hPointwise : ∀ k ∈ Finset.range (2 * g), IsMonicPole ((2 * g - 1) * j) (z ^ k * t ^ (2 * g - 1 - k)) := by
    intro k hk
    have := is_monic_pole_mul (monic_pole_pow hFirstMoment k) (monic_pole_pow (is_monic_pole_single_neg (K := K) j) (2 * g - 1 - k))
    have he : k * j + (2 * g - 1 - k) * j = (2 * g - 1) * j := by
      rw [← add_mul]
      congr 1
      have := Finset.mem_range.mp hk
      omega
    rwa [he] at this
  have hOpenAux3 : Q ≠ 0 ∧ Q.order = -(((2 * g - 1) * j : ℕ) : ℤ) := by
    apply ne_zero_and_order_eq_of_first_nonzero_coeff
    · rw [hQ, HahnSeries.coeff_sum, Finset.sum_congr rfl (fun k hk => (hPointwise k hk).1)]
      simpa using h2g
    · intro m hm
      rw [hQ, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero (fun k hk => (hPointwise k hk).2 m hm)
  have hApproachF : C.f (2 * g) ^ j = t ^ (2 * g) := by
    rw [hN.1, ht, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow]
    congr 2
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hP : z ^ (2 * g) - C.f (2 * g) ^ j = Q * d := by
    rw [hApproachF, hQ, hd]
    exact (geom_sum₂_mul z t (2 * g)).symm
  have hmem : z ^ (2 * g) - C.f (2 * g) ^ j ∈ C.ring := by
    have hfm : ∀ i, C.f i ∈ C.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
    exact C.ring.sub_mem (C.ring.pow_mem (hfm j) _) (C.ring.pow_mem (hfm _) _)
  have hDistO : (4 * g + 2 : ℤ) ^ 2 - j < d.order := by
    by_contra h
    exact hdNonneg (HahnSeries.coeff_order_eq_zero.mp (hdc _ (not_lt.mp h)))
  have hPderivDegree : 0 < (Q * d).order := by
    rw [HahnSeries.order_mul hOpenAux3.1 hdNonneg, hOpenAux3.2]
    have hj : ((2 * g - 1) * j : ℕ) + j = 2 * g * j := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have hle : 2 * g * j ≤ 2 * g * (4 * g + 1) := Nat.mul_le_mul_left _ hj2
    have hcast : (((2 * g - 1) * j : ℕ) : ℤ) + j ≤ 2 * g * (4 * g + 1) := by exact_mod_cast hj ▸ hle
    nlinarith
  have h0 := eq_zero_of_nonpositive_coeffs_zero hB hC hmem (fun n hn => by
    rw [hP]
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hn hPderivDegree))
  rw [hP] at h0
  exact mul_ne_zero hOpenAux3.1 hdNonneg h0

private theorem power_condition_of_coeffs_zero (hB : BasisReduction) {g : ℕ} (hg : 0 < g) {C : SaturatedFiltration K g} (hC : C.IsStandard)
    (hSmallNe2 : (small g : K) ≠ 0) (hN : C.MatchedGenerated) (hdisc : ∀ p ∈ scalingBox g, C.c p.1 p.2 = 0) : C.errorSubspace := by
  have h2g : ((2 * g : ℕ) : K) ≠ 0 := by
    intro h
    apply hSmallNe2
    obtain ⟨m, hm⟩ : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    rw [hm, Nat.cast_mul, h, zero_mul]
  refine ⟨single (-1) 1, by simpa using is_monic_pole_single_neg (K := K) 1, fun j hj => ?_⟩
  rw [HahnSeries.single_pow, one_pow]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj2 : j ≤ 4 * g + 1
    · rw [show j • (-1 : ℤ) = -(j : ℤ) by simp, ← basis_eq_single_of_coeffs_zero hB hg hC h2g hN hdisc hj hj2]
      exact Algebra.subset_adjoin (Set.mem_range_self j)
    · have h1 := ih (j - 2 * g) (by omega) (by omega)
      have h2 : single (-(2 * g : ℕ) : ℤ) (1 : K) ∈ C.ring := by
        rw [← hN.1]
        exact Algebra.subset_adjoin (Set.mem_range_self _)
      have := C.ring.mul_mem h1 h2
      rw [HahnSeries.single_mul_single, one_mul] at this
      convert this using 3
      rw [nsmul_eq_mul, nsmul_eq_mul]
      push_cast [show 2 * g ≤ j by omega]
      ring

private theorem power_condition_of_basis_change {g : ℕ} {C C' : SaturatedFiltration K g} {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hI : C.EquivariantBasisChanges C' μ Φ)
    (hErrorSubspace : C.errorSubspace) : C'.errorSubspace := by
  obtain ⟨T, hT, hTSpec19⟩ := hErrorSubspace
  obtain ⟨hΦ, hMulEq⟩ := hI
  have hc := hΦ (-((1 : ℕ) : ℤ)) T hT.2
  refine ⟨algebraMap K K⸨X⸩ (μ : K) * Φ T, ⟨?_, fun n hn => ?_⟩, fun j hj => ?_⟩
  · rw [algebraMap_eq_single_zero, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.2, hT.1, mul_one,
      smul_eq_mul]
    simp
  · rw [algebraMap_eq_single_zero, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.1 n hn, smul_zero]
  · rw [mul_pow, ← map_pow, ← map_pow, ← hMulEq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ⟨T ^ j, hTSpec19 j hj, rfl⟩

private theorem laurent_map_pow {L : Type} [Field L] (ρ : K →+* L) (T : K⸨X⸩) (j : ℕ) :
    (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    ext n
    simp only [pow_zero, HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul (ρ : K →ₙ+* L)

private theorem error_subspace_map_of_standard (hB : BasisReduction) {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {L : Type} [Field L] (ρ : K →+* L)
    (hErrorSubspace : C.errorSubspace) : (C.map ρ).errorSubspace := by
  obtain ⟨T, hT, hTSpec19⟩ := hErrorSubspace
  refine ⟨T.map ρ, ⟨by simpa using congrArg ρ hT.1, fun n hn => by simp [hT.2 n hn]⟩, fun j hj => ?_⟩
  rw [← laurent_map_pow]
  exact ((hB K g C hC).2.2.2.2.2.1 L ρ).2.2.2.1 _ (hTSpec19 j hj)

theorem power_condition_properties : PowerPropertiesFromSeries := by
  intro hS K _ g C hg hC
  exact ⟨not_integrally_closed_of_power_cond hS.hMinimalVectors hg hC,
    fun hSmallNe2 hN hdisc => power_condition_of_coeffs_zero hS.hReduce hg hC hSmallNe2 hN hdisc,
    fun _ _ _ hI hErrorSubspace => power_condition_of_basis_change hI hErrorSubspace,
    fun _ _ ρ hErrorSubspace => error_subspace_map_of_standard hS.hReduce hC ρ hErrorSubspace⟩

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
