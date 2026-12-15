/- Reading edition
Derives the monomial lifting result from the series hypotheses using lower generator
adjustments that preserve monic poles and commute with coefficient maps.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open ArithmeticCore.MilnorWood2.Genus2
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem is_monic_pole_of_leading_scaled_auto_one {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ) {k : ℕ} {y : R⸨X⸩}
    (hy : IsMonicPole k y) : IsMonicPole k (Φ y) := by
  obtain ⟨h0, h1⟩ := hΦ (-(k : ℤ)) y hy.2
  refine ⟨?_, h0⟩
  rw [h1, hy.1]
  simp

private theorem is_monic_pole_single_neg2 (k : ℕ) : IsMonicPole k (single (-(k : ℤ)) (1 : R)) :=
  ⟨HahnSeries.coeff_single_same _ _, fun _ hn => HahnSeries.coeff_single_of_ne hn.ne⟩

private theorem single_neg_one_pow (k : ℕ) : (single (-1 : ℤ) (1 : R)) ^ k = single (-(k : ℤ)) 1 := by
  rw [HahnSeries.single_pow]
  simp

private theorem map_single_one2 (ρ : R →+* R') (n : ℤ) : (single n (1 : R)).map ρ = single n (1 : R') := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_f_neg_of_two_mul_genus_le {g : ℕ} {C : SaturatedFiltration R g} (hC : C.IsStandard) (l : ℕ) {i : ℕ} (hi : 2 * g ≤ i) :
    (C.f l).coeff (-(i : ℤ)) = if i = l then 1 else 0 := by
  have hi' : i ∉ C.order_nonpos_and_gap_encard_eq := fun h => by
    have := (hC.range i h).2
    omega
  by_cases hl : l ∈ C.order_nonpos_and_gap_encard_eq
  · have := (hC.range l hl).2
    rw [hC.zero l hl]
    simp [show i ≠ l by omega]
  · exact hC.coeffSingle l hl i hi'

private def triangularCombination {g : ℕ} (C : SaturatedFiltration R g) (j : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  C.f j + ∑ l ∈ Finset.range j, c l • C.f l

private theorem triangular_combination_mem_ring {g : ℕ} (C : SaturatedFiltration R g) (j : ℕ) (c : ℕ → R) :
    triangularCombination C j c ∈ C.ring := by
  have hf : ∀ l, C.f l ∈ C.ring := fun l => Algebra.subset_adjoin (Set.mem_range_self l)
  exact add_mem (hf j) (Subalgebra.sum_mem _ fun l _ => smul_mem_laurent_subalgebra _ _ (hf l))

private theorem is_monic_pole_triangular_combination {g : ℕ} {C : SaturatedFiltration R g} (hC : C.IsStandard) {j : ℕ} (hj : 2 * g ≤ j)
    (c : ℕ → R) : IsMonicPole j (triangularCombination C j c) := by
  have key : ∀ i : ℕ, j ≤ i → (triangularCombination C j c).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
    intro i hi
    simp only [triangularCombination, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul]
    rw [coeff_f_neg_of_two_mul_genus_le hC j (by omega), Finset.sum_eq_zero, add_zero]
    intro l hl
    have : i ≠ l := by simp at hl; omega
    rw [coeff_f_neg_of_two_mul_genus_le hC l (by omega)]
    simp [this]
  refine ⟨by simpa using key j le_rfl, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [key i (by omega)]
  simp only [ite_eq_right_iff]
  omega

private theorem map_triangular_combination {g : ℕ} (C : SaturatedFiltration R g) (ρ : R →+* R') (j : ℕ) (c : ℕ → R) :
    (triangularCombination C j c).map ρ = triangularCombination (C.map ρ) j (fun l => ρ (c l)) := by
  ext n
  simp [triangularCombination, SaturatedFiltration.map, HahnSeries.coeff_sum, map_sum]

theorem monomial_lift_from_series : MonomialLiftFromSeries := by
  intro hS O _ _ g D hg hUpper hD hBadCard
  obtain ⟨T, hT, hTPowBound⟩ := hBadCard
  have hAuxiliary2 : (D.map (residue O)).IsStandard :=
    ((hS.hReduce O g D hD).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨Φ₁, ⟨hΦ₁, hPhi1T⟩, -⟩ := hS.root (ResidueField O) 1 T one_pos (by simp) hT
  have hPhi1Eq : Φ₁ T = single (-1 : ℤ) 1 := by simpa using hPhi1T
  have hPhi1Symm : IsLeadingScaledAuto 1 Φ₁.symm := by
    simpa using (((hS.base2 (ResidueField O)).2 1).2 Φ₁ hΦ₁).1
  have hTEq : ∀ j : ℕ, T ^ j = Φ₁.symm (single (-(j : ℤ)) 1) := by
    intro j
    rw [← single_neg_one_pow, ← hPhi1Eq, ← map_pow, AlgEquiv.symm_apply_apply]
  have hTPowRel : ∀ j : ℕ, IsMonicPole j (T ^ j) := fun j => by
    rw [hTEq j]
    exact is_monic_pole_of_leading_scaled_auto_one hPhi1Symm (is_monic_pole_single_neg2 j)
  have hPhi1Pow : ∀ j : ℕ, Φ₁ (T ^ j) = single (-(j : ℤ)) 1 := fun j => by
    rw [hTEq j, AlgEquiv.apply_symm_apply]
  have hPowExpansion : ∀ j, 2 * g ≤ j →
      T ^ j = triangularCombination (D.map (residue O)) j (fun l => (T ^ j).coeff (-(l : ℤ))) := by
    intro j hj
    have hExp := ((hS.hReduce _ g _ hAuxiliary2).1 (T ^ j)).1 (hTPowBound j hj)
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))] at hExp
    · conv_lhs => rw [hExp]
      rw [Finset.sum_range_succ, (hTPowRel j).1, one_smul, add_comm]
      rfl
    · intro l hl
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
      by_contra hlj
      exact hl (by rw [(hTPowRel j).2 _ (by omega), zero_smul])
  let σ := Function.surjInv (residue_surjective (R := O))
  let L : ℕ → O⸨X⸩ := fun j => triangularCombination D j (fun l => σ ((T ^ j).coeff (-(l : ℤ))))
  have hLRed : ∀ j, 2 * g ≤ j → (L j).map (residue O) = T ^ j := by
    intro j hj
    rw [map_triangular_combination]
    simp only [σ, Function.surjInv_eq]
    exact (hPowExpansion j hj).symm
  have hLSpec3 : ∀ j, 2 * g ≤ j → IsMonicPole j (L j) := fun j hj => is_monic_pole_triangular_combination hD hj _
  have hunit : IsUnit ((2 * g : ℕ) : O) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hUpper
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨Θ, ⟨hΘ, hThetaEq10⟩, -⟩ := hS.root O (2 * g) (L (2 * g)) (by omega) hunit (hLSpec3 _ le_rfl)
  obtain ⟨thetaAux, hLogQ3, hThetaAux17⟩ :=
    (((hS.base2 O).2 1).2 Θ hΘ).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at hLogQ3
  have hThetaEq8 : thetaAux = Φ₁ := by
    have hUnitNum : IsUnit ((2 * g : ℕ) : ResidueField O) := by
      rw [← map_natCast (residue O)]
      exact hunit.map _
    obtain ⟨Φ₀, -, huniq⟩ := hS.root (ResidueField O) (2 * g) (T ^ (2 * g)) (by omega) hUnitNum (hTPowRel _)
    have h1 : thetaAux = Φ₀ := huniq thetaAux ⟨hLogQ3, by
      rw [← hLRed _ le_rfl, hThetaAux17, hThetaEq10, map_single_one2]⟩
    have h2 : Φ₁ = Φ₀ := huniq Φ₁ ⟨hΦ₁, by rw [hPhi1Pow]⟩
    rw [h1, h2]
  have hReductionBound : ∀ j, 2 * g ≤ j → (Θ (L j)).map (residue O) = single (-(j : ℤ)) 1 := by
    intro j hj
    rw [← hThetaAux17, hLRed j hj, hThetaEq8, hPhi1Pow]
  refine ⟨Θ, fun j => Θ (L j), hΘ, ⟨hThetaEq10, fun j hj => ⟨Subalgebra.mem_map.2 ⟨L j, triangular_combination_mem_ring D _ _, rfl⟩,
    is_monic_pole_of_leading_scaled_auto_one hΘ (hLSpec3 j hj.1)⟩⟩, fun j hj n => ?_⟩
  have hn := congrArg (fun y : (ResidueField O)⸨X⸩ => y.coeff n) (hReductionBound j hj.1)
  simp only [HahnSeries.map_coeff] at hn
  show (Θ (L j) - single (-(j : ℤ)) 1).coeff n ∈ maximalIdeal O
  rw [← residue_eq_zero_iff, HahnSeries.coeff_sub, map_sub, hn, ← map_single_one2 (residue O), HahnSeries.map_coeff,
    sub_self]

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
