/- Reading edition
Characterizes ring membership by Laurent coefficient expansions, proves uniqueness from
the ring and gaps, and bounds generator indices by 4g + 1.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.Expansion2.BasisReduction.scaledRootExpansionStatement
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

theorem finite_nonzero_nonpos_coeffs (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic ((-y.order).toNat)).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem finite_support_coeff_smul (y : R⸨X⸩) (f : ℕ → R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • f l).Finite :=
  (finite_nonzero_nonpos_coeffs y).subset fun l hl h => hl (by simp [h])

theorem finsum_smul_mem_span (a : ℕ → R) (f : ℕ → R⸨X⸩) :
    ∑ᶠ l, a l • f l ∈ Submodule.span R (Set.range f) := by
  by_cases h : (Function.support fun l => a l • f l).Finite
  · rw [finsum_eq_sum _ h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [finsum_of_infinite_support h]
    exact Submodule.zero_mem _

theorem is_monic_pole_mul2 {a b : ℕ} {x y : R⸨X⸩} (hx : IsMonicPole a x) (hy : IsMonicPole b y) : IsMonicPole (a + b) (x * y) := by
  have hPointwise : ∀ i k : ℤ, i + k ≤ -((a + b : ℕ) : ℤ) → (i, k) ≠ (-(a : ℤ), -(b : ℤ)) → x.coeff i * y.coeff k = 0 := by
    intro i k hik hNonzero
    by_cases hi : i < -(a : ℤ)
    · rw [hx.2 i hi, zero_mul]
    by_cases hk : k < -(b : ℤ)
    · rw [hy.2 k hk, mul_zero]
    exact absurd (Prod.ext (by push_cast at hik; omega) (by push_cast at hik; omega)) hNonzero
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_mul, Finset.sum_eq_single (-(a : ℤ), -(b : ℤ))]
    · rw [hx.1, hy.1, one_mul]
    · rintro ⟨i, k⟩ hik hNonzero
      rw [Finset.mem_antidiagonal] at hik
      exact hPointwise i k hik.2.2.le hNonzero
    · intro hnot
      by_cases hAux2 : (1 : R) = 0
      · rw [hx.1, hy.1, hAux2, mul_zero]
      · refine absurd ?_ hnot
        rw [Finset.mem_antidiagonal]
        refine ⟨?_, ?_, by push_cast; ring⟩
        · rw [HahnSeries.mem_support, hx.1]; exact hAux2
        · rw [HahnSeries.mem_support, hy.1]; exact hAux2
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    exact hPointwise p.1 p.2 (hp.2.2 ▸ hn.le) fun h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := hp.2.2
      push_cast at this hn
      omega

variable (C : SaturatedFiltration R g)

theorem mem_ring_iff_mem_span (hC : C.IsStandard) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (Set.range C.f) := by
  have hmul : ∀ x z, x ∈ Submodule.span R (Set.range C.f) → z ∈ Submodule.span R (Set.range C.f) →
      x * z ∈ Submodule.span R (Set.range C.f) := by
    intro x z hx hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact hC.mul i j
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add u v _ _ hu hWitness => rw [mul_add]; exact Submodule.add_mem _ hu hWitness
      | smul r u _ hu =>
        rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul]
        exact Submodule.smul_mem _ r hu
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add u v _ _ hu hWitness => rw [add_mul]; exact Submodule.add_mem _ hu hWitness
    | smul r u _ hu =>
      rw [smul_eq_algebraMap_mul, mul_assoc, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ r hu
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R R⸨X⸩ r), ← smul_eq_algebraMap_mul, ← hC.one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
    | add u v _ _ hu hWitness => exact Submodule.add_mem _ hu hWitness
    | mul u v _ _ hu hWitness => exact hmul u v hu hWitness
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add u v _ _ hu hWitness => exact C.ring.add_mem hu hWitness
    | smul r u _ hu => exact smul_mem_laurent_subalgebra _ r hu

theorem eq_finsum_coeff_smul_of_mem_span (hC : C.IsStandard) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have hcoeff : ∀ l ∉ C.order_nonpos_and_gap_encard_eq, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.coeffSingle l hl l hl]; simp
    · intro i _ hIL
      by_cases hi : i ∈ C.order_nonpos_and_gap_encard_eq
      · rw [hC.zero i hi, HahnSeries.coeff_zero, mul_zero]
      · rw [hC.coeffSingle i hi l hl]; simp [Ne.symm hIL]
    · intro hl'
      rw [Finsupp.notMem_support_iff.1 hl', zero_mul]
  have hPointwise : ∀ l : ℕ, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.order_nonpos_and_gap_encard_eq
    · rw [hC.zero l hl, smul_zero, smul_zero]
    · rw [hcoeff l hl]
  simp_rw [hPointwise]
  rw [finsum_eq_sum_of_support_subset _ (s := c.support)]
  · rfl
  · intro l hl
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hl (by simp [h])

theorem mem_ring_iff_eq_finsum_coeff_smul (hC : C.IsStandard) (y : R⸨X⸩) : y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  rw [mem_ring_iff_mem_span C hC]
  refine ⟨eq_finsum_coeff_smul_of_mem_span C hC, fun h => ?_⟩
  rw [h]
  exact finsum_smul_mem_span _ _

theorem is_monic_pole_f_of_two_mul_genus_le (hC : C.IsStandard) {j : ℕ} (hj : 2 * g ≤ j) : IsMonicPole j (C.f j) := by
  have hj' : j ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range j h).2; omega
  refine ⟨by rw [hC.coeffSingle j hj' j hj']; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range i h).2; omega
  rw [hC.coeffSingle j hj' i hi]; simp only [show i ≠ j by omega, ↓reduceIte]

theorem standard_eq_of_gaps_and_ring_eq (hC : C.IsStandard) {C' : SaturatedFiltration R g} (hC' : C'.IsStandard) (hg : C'.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq)
    (hr : C'.ring = C.ring) : C' = C := by
  have hf : ∀ l, C'.f l = C.f l := by
    intro l
    by_cases hl : l ∈ C.order_nonpos_and_gap_encard_eq
    · rw [hC.zero l hl, hC'.zero l (by rw [hg]; exact hl)]
    · have hl' : l ∉ C'.order_nonpos_and_gap_encard_eq := by rw [hg]; exact hl
      have hm : C'.f l ∈ C.ring := by  rw [← hr]; exact Algebra.subset_adjoin ⟨l, rfl⟩
      rw [(mem_ring_iff_eq_finsum_coeff_smul C hC _).1 hm,       finsum_eq_single _ l]
      · rw [hC'.coeffSingle l hl' l hl'];  simp
      · intro m hm'
        by_cases hProductBound3 : m ∈ C.order_nonpos_and_gap_encard_eq
        · rw [hC.zero m hProductBound3, smul_zero]
        · rw [hC'.coeffSingle l hl' m (by  rw [hg]; exact hProductBound3)]; simp [hm']
  cases C
  cases C'
  simp only [SaturatedFiltration.mk.injEq] at hg hf ⊢
  exact ⟨hg, funext hf⟩

theorem ring_eq_adjoin_generators_le (hC : C.IsStandard) : C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.image_subset_range _ _))
  rintro _ ⟨j, rfl⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact Algebra.subset_adjoin ⟨j, hj, rfl⟩
  rw [not_le] at hj
  set p := C.f (2 * g + 1) * C.f (j - (2 * g + 1)) with hp
  have hMon : IsMonicPole j p := by
    have := is_monic_pole_mul2 (is_monic_pole_f_of_two_mul_genus_le C hC (le_of_lt (Nat.lt_succ_self (2 * g))))
      (is_monic_pole_f_of_two_mul_genus_le C hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at this
  have hpAux2 : p ∈ Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) :=
    Subalgebra.mul_mem _ (ih _ (by omega)) (ih _ (by omega))
  have hpRing : p ∈ C.ring := Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hExp := (mem_ring_iff_eq_finsum_coeff_smul C hC p).1 hpRing
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)), Finset.sum_range_succ, hMon.1, one_smul]
    at hExp
  · have : C.f j = p - ∑ l ∈ Finset.range j, p.coeff (-(l : ℤ)) • C.f l := by
      nth_rw 1 [hExp]; ring
    rw [this]
    refine Subalgebra.sub_mem _ hpAux2 (Subalgebra.sum_mem _ fun l hl => smul_mem_laurent_subalgebra _ _ (ih l ?_))
    exact Finset.mem_range.1 hl
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hl (by dsimp only; rw [hMon.2 _ (by omega), zero_smul])

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.Expansion2.BasisReduction.scaledRootExpansionStatement
