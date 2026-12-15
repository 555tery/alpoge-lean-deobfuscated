/- Reading edition
Uses uniqueness of the automorphism normalizing a pole of order 2g to establish uniqueness
and base change properties of normalized filtrations.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem is_unit_two_genus_of_small (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) hle)) hs

private theorem is_monic_pole_single_neg2 (k : ℕ) : IsMonicPole k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem f_mem_ring3 (C : SaturatedFiltration R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem shift_mem_ring (C : SaturatedFiltration R g) {a : ℕ} (b : Fin a → R) : C.subst_computed_inputs b ∈ C.ring :=
  add_mem (f_mem_ring3 C a) (sum_mem fun h _ => smul_mem_laurent_subalgebra _ _ (f_mem_ring3 C h))

private theorem normalizing_auto_unique (hL : ScaledAutoGroupoidProperties) (hR : UniqueNormalizingAuto) (hg : 0 < g)
    (hu : IsUnit ((2 * g : ℕ) : R)) {x : R⸨X⸩} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ) (hΨ : IsLeadingScaledAuto 1 Ψ)
    (hAevalZero15 : Φ x = single (-(2 * g : ℕ) : ℤ) 1) (hPsiMem17 : Ψ x = single (-(2 * g : ℕ) : ℤ) 1) : Φ = Ψ := by
  have hsymm : IsLeadingScaledAuto 1⁻¹ Φ.symm := (((hL R).2 1).2 Φ hΦ).1
  have hΘ : IsLeadingScaledAuto (1⁻¹ * 1) (Φ.symm.trans Ψ) := (((hL R).2 1⁻¹).2 Φ.symm hsymm).2.1 1 Ψ hΨ
  rw [inv_one, one_mul] at hΘ
  have hx : Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) = x := by rw [AlgEquiv.symm_apply_eq, hAevalZero15]
  have hThetaEq : (Φ.symm.trans Ψ) (single (-(2 * g : ℕ) : ℤ) 1) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [AlgEquiv.trans_apply, hx, hPsiMem17]
  have h1 := (hR R (2 * g) (single (-(2 * g : ℕ) : ℤ) 1) (by omega) hu (is_monic_pole_single_neg2 _)).unique
    ⟨hΘ, hThetaEq⟩ ⟨(hL R).1, rfl⟩
  refine AlgEquiv.ext fun z => ?_
  have h2 := congrArg (fun e : R⸨X⸩ ≃ₐ[R] R⸨X⸩ => e (Φ z)) h1
  simpa using h2.symm

private theorem subst_computed_inputs_map (C : SaturatedFiltration R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).subst_computed_inputs (ρ ∘ b) = (C.subst_computed_inputs b).map ρ := by
  ext n
  simp [SaturatedFiltration.subst_computed_inputs, SaturatedFiltration.map, HahnSeries.coeff_sum]

theorem normalized_basis_change_properties : NormalizedChangesFromSeries := by
  intro hS R _ g C hg hs hWitness
  have hu := is_unit_two_genus_of_small hg hs
  refine ⟨fun S b C' hst => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, hC', -, Φ, hiso, hΦ⟩ := hst
    have hmem : single (-(2 * g : ℕ) : ℤ) (1 : R) ∈ C'.ring := by
      rw [← hiso.2]
      exact Subalgebra.mem_map.2 ⟨C.subst_computed_inputs b, shift_mem_ring C b, hΦ⟩
    rw [(hS.hReduce R g C' hC').1 _ |>.1 hmem]
    rw [finsum_eq_single _ (2 * g) fun l hl => by
      rw [HahnSeries.coeff_single_of_ne (fun h => hl (by omega)), zero_smul]]
    simp
  · intro C'' hAdmissible7
    obtain ⟨-, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨-, hC'', hS'', Ψ, hPsiData2, hΨ⟩ := hAdmissible7
    have hPhiFactor := normalizing_auto_unique hS.base2 hS.root hg hu hiso.1 hPsiData2.1 hΦ hΨ
    refine (hS.hReduce R g C' hC').2.2.1 C'' hC'' (hS''.trans hS'.symm) ?_
    rw [← hPsiData2.2, ← hiso.2, hPhiFactor]
  · intro R' _ ρ
    obtain ⟨hb, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨Φ', hPhiAux, hcomm⟩ := (((hS.base2 R).2 1).2 Φ hiso.1).2.2.1 R' ρ
    have hEquivariantBasisChanges := ((hS.hReduce R g C hWitness).2.2.2.2.2.1 R' ρ).2.2.2.2 C' 1 Φ Φ' hC' hiso hPhiAux hcomm
    rw [map_one] at hEquivariantBasisChanges
    refine ⟨fun h hh => by simp [hb h hh], ((hS.hReduce R g C' hC').2.2.2.2.2.1 R' ρ).1, hS', Φ', hEquivariantBasisChanges, ?_⟩
    rw [subst_computed_inputs_map, hcomm, hΦ]
    ext n
    simp [HahnSeries.coeff_single]
  · intro C' Φ hC' hiso hf
    have hmem : C'.f (2 * g) ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := by
      rw [hiso.2]
      exact f_mem_ring3 C' _
    obtain ⟨x, hx, hAevalZero15⟩ := Subalgebra.mem_map.1 hmem
    rw [hf] at hAevalZero15
    replace hAevalZero15 : Φ x = single (-(2 * g : ℕ) : ℤ) 1 := hAevalZero15
    have hxs : x = Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) := by rw [AlgEquiv.eq_symm_apply]; exact hAevalZero15
    have hsymm : IsLeadingScaledAuto 1⁻¹ Φ.symm := (((hS.base2 R).2 1).2 Φ hiso.1).1
    obtain ⟨hLow4, htop⟩ := hsymm (-(2 * g : ℕ) : ℤ) (single (-(2 * g : ℕ) : ℤ) 1) fun m hm => by
      rw [HahnSeries.coeff_single_of_ne hm.ne]
    rw [← hxs] at hLow4 htop
    simp only [inv_one, one_zpow, Units.val_one, HahnSeries.coeff_single_same, mul_one] at htop
    let b : Fin (2 * g) → R := fun h => if h.1 ∈ C.order_nonpos_and_gap_encard_eq then 0 else x.coeff (-(h.1 : ℤ))
    have hermitian_pairing_neg_left : C.subst_computed_inputs b = x := by
      have hsum := (hS.hReduce R g C hWitness).1 x |>.1 hx
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (2 * g + 1)) _ (fun l hl => by
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hl'
        exact hl (by
          show x.coeff _ • C.f l = 0
          rw [hLow4 _ (by omega), zero_smul]))] at hsum
      rw [Finset.sum_range_succ, htop, one_smul, add_comm, ← Fin.sum_univ_eq_sum_range] at hsum
      rw [hsum, SaturatedFiltration.subst_computed_inputs]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : h.1 ∈ C.order_nonpos_and_gap_encard_eq
      · simp [b, hh, hWitness.zero _ hh]
      · simp [b, hh]
    refine ⟨b, ⟨fun h hh => by simp [b, hh], hC', rfl, Φ, hiso, ?_⟩, ?_⟩ <;> rw [hermitian_pairing_neg_left, hAevalZero15]

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
