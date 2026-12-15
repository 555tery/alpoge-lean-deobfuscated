/- Reading edition
Combines finite generator expansions and linear independence to characterize standard
filtration rings over fields by nonpositive orders and exactly g missing pole orders.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.S.StandardFiltrationsFromPoleSemigroups
import P.GeometricBounds.M.ModuleRankFromMonicPoleOrder

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open ArithmeticCore.MilnorWood2.Genus2 ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.FieldStructure.PoleSemigroupReduction ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.FieldStructure.PoleOrderRank

variable {K : Type} [Field K]

private theorem mem_span_of_mem_filtration_ring {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {v : K⸨X⸩}
    (hWitness : v ∈ C.ring) : v ∈ Submodule.span K (Set.range C.f) := by
  have hleft : ∀ i y, y ∈ Submodule.span K (Set.range C.f) →
      C.f i * y ∈ Submodule.span K (Set.range C.f) := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hC.mul i j
    | zero => simp
    | add z w _ _ hz hw =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ a hz
  have hmul : ∀ x y, x ∈ Submodule.span K (Set.range C.f) → y ∈ Submodule.span K (Set.range C.f) →
      x * y ∈ Submodule.span K (Set.range C.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hleft i y hy
    | zero => simp
    | add z w _ _ hz hw =>
      rw [add_mul]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [smul_eq_algebraMap_mul, mul_assoc, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ a hz
  have hBase4 : (1 : K⸨X⸩) ∈ Submodule.span K (Set.range C.f) :=
    Submodule.subset_span ⟨0, hC.one⟩
  induction hWitness using Algebra.adjoin_induction with
  | mem z hz => exact Submodule.subset_span hz
  | algebraMap r =>
    rw [← mul_one (algebraMap K K⸨X⸩ r), ← smul_eq_algebraMap_mul]
    exact Submodule.smul_mem _ r hBase4
  | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
  | mul z w _ _ hz hw => exact hmul z w hz hw

private theorem exists_finite_coeff_expansion {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {v : K⸨X⸩}
    (hWitness : v ∈ Submodule.span K (Set.range C.f)) :
    ∃ F : Finset ℕ, v = ∑ l ∈ F, v.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hWitness
  have hcoeff : ∀ l ∉ C.order_nonpos_and_gap_encard_eq, v.coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.coeffSingle l hl l hl]
      simp
    · intro i _ hIL
      by_cases hi : i ∈ C.order_nonpos_and_gap_encard_eq
      · rw [hC.zero i hi]
        simp
      · rw [hC.coeffSingle i hi l hl]
        simp [Ne.symm hIL]
    · intro hl'
      rw [Finsupp.notMem_support_iff.mp hl', zero_mul]
  refine ⟨c.support, ?_⟩
  conv_lhs => rw [← hc]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hC.zero i hi, smul_zero, smul_zero]
  · rw [hcoeff i hi]

private theorem order_nonpos_of_mem_ring {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {v : K⸨X⸩}
    (hWitness : v ∈ C.ring) : v.order ≤ 0 := by
  obtain ⟨F, hF⟩ := exists_finite_coeff_expansion hC (mem_span_of_mem_filtration_ring hC hWitness)
  by_contra hPos4
  have hpos := not_le.mp hPos4
  have hz : ∀ l : ℕ, v.coeff (-(l : ℤ)) = 0 := fun l =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hNz2 : v = 0 := by
    rw [hF]
    simp [hz]
  rw [hNz2, HahnSeries.order_zero] at hpos
  exact lt_irrefl _ hpos

private theorem generator_coeff_zero_below_bound {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {l N : ℕ}
    (hl : l ≤ N) (hN : 2 * g ≤ N) : ∀ n < -(N : ℤ), (C.f l).coeff n = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  by_cases hlg : l ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hC.zero l hlg]
    simp
  · have hm : m ∉ C.order_nonpos_and_gap_encard_eq := fun hm => by
      have := (hC.range m hm).2
      omega
    rw [hC.coeffSingle l hlg m hm]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega

private theorem mem_nongap_span_of_pole_bound {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {v : K⸨X⸩}
    (hWitness : v ∈ C.ring) {N : ℕ} (hLow4 : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v ∈ Submodule.span K
      (↑(((Finset.range (N + 1)).filter (· ∉ C.order_nonpos_and_gap_encard_eq)).image C.f) : Set K⸨X⸩) := by
  obtain ⟨F, hF⟩ := exists_finite_coeff_expansion hC (mem_span_of_mem_filtration_ring hC hWitness)
  rw [hF]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hC.zero l hl, smul_zero]
    exact Submodule.zero_mem _
  by_cases hLevelParam : l ≤ N
  · refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩))))
  · rw [hLow4 _ (by omega), zero_smul]
    exact Submodule.zero_mem _

private theorem linear_independent_of_delta_coeffs (s : Finset ℕ) (v : ℕ → K⸨X⸩)
    (hWitness : ∀ i ∈ s, ∀ j ∈ s, (v j).coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    LinearIndependent K (fun i : s => v i) := by
  rw [linearIndependent_iff']
  intro t c hsum i hi
  have h := congrArg (fun z : K⸨X⸩ => z.coeff (-(i.1 : ℤ))) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at h
  rw [Finset.sum_eq_single i] at h
  · rw [hWitness i.1 i.2 i.1 i.2] at h
    simpa using h
  · intro j _ hji
    have hNonzero : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [hWitness i.1 i.2 j.1 j.2]
    simp [hNonzero]
  · intro h'
    exact absurd hi h'

private theorem card_le_of_independent_mem_span (s t : Finset ℕ) (v w : ℕ → K⸨X⸩)
    (hli : LinearIndependent K (fun i : s => v i))
    (homogeneous_eq_span_variable_pow : ∀ i ∈ s, v i ∈ Submodule.span K (↑(t.image w) : Set K⸨X⸩)) : s.card ≤ t.card := by
  have h := linearIndependent_le_span_aux' (fun i : s => v i) hli (↑(t.image w) : Set K⸨X⸩)
    (by rintro _ ⟨i, rfl⟩; exact homogeneous_eq_span_variable_pow i.1 i.2)
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (↑(t.image w) : Set K⸨X⸩) := h
    _ = (t.image w).card := by simp
    _ ≤ t.card := Finset.card_image_le

private theorem card_gaps_up_to_eq_genus {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {N : ℕ} (hN : 2 * g ≤ N) :
    ((Finset.range (N + 1)).filter (· ∉ poleOrders A)).card = g := by
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => order_nonpos_of_mem_ring hC (hCA ▸ hf)
  choose! E hE using fun j (hj : j ∈ poleOrders A) => exists_reduced_pole_generator A j hj
  set P := (Finset.range (N + 1)).filter (· ∈ poleOrders A) with hP
  set Q := (Finset.range (N + 1)).filter (· ∉ C.order_nonpos_and_gap_encard_eq) with hQ
  have hPQ : P.card ≤ Q.card := by
    refine card_le_of_independent_mem_span P Q E C.f ?_ ?_
    · refine linear_independent_of_delta_coeffs P E fun i hi j hj => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hij : i = j
      · subst hij
        simpa using (hE i hi').2.2.1
      · simpa [hij] using (hE j hj').2.2.2 i hi' hij
    · intro i hi
      have upperScaleNN : i < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hi' := (Finset.mem_filter.mp hi).2
      refine mem_nongap_span_of_pole_bound hC (hCA ▸ (hE i hi').1) fun n hn => ?_
      exact (hE i hi').2.1 n (by omega)
  have hQP : Q.card ≤ P.card := by
    refine card_le_of_independent_mem_span Q P C.f E ?_ ?_
    · exact linear_independent_of_delta_coeffs Q C.f fun i hi j hj =>
        hC.coeffSingle j (Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).2
    · intro l hl
      have hLevelParam : l < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have hmem : C.f l ∈ A := hCA ▸ Algebra.subset_adjoin ⟨l, rfl⟩
      rw [eq_sum_reduced_pole_generators hA hE hmem N (generator_coeff_zero_below_bound hC (by omega) hN)]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem E hj)
  have hData3 : (Finset.range (N + 1)).filter (· ∈ C.order_nonpos_and_gap_encard_eq) = C.order_nonpos_and_gap_encard_eq := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    have := (hC.range i hi).2
    omega
  have hCardSplit2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ C.order_nonpos_and_gap_encard_eq)
  have hCardPart := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ poleOrders A)
  rw [hData3, hC.card] at hCardSplit2
  simp only [Finset.card_range] at hCardSplit2 hCardPart
  have hQ' : Q.card = N + 1 - g := by rw [hQ]; omega
  have hP' : P.card = N + 1 - g := by omega
  rw [hP] at hP'
  omega

private theorem gap_le_twice_genus {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {k : ℕ} (hk : k ∉ poleOrders A) : k ≤ 2 * g := by
  by_contra hle
  have hlt : 2 * g < k := Nat.lt_of_not_le hle
  have hUpper := card_gaps_up_to_eq_genus hC hCA (le_refl (2 * g))
  have hEstimate4 := card_gaps_up_to_eq_genus hC hCA hlt.le
  have hsub : (Finset.range (2 * g + 1)).filter (· ∉ poleOrders A) ⊂
      (Finset.range (k + 1)).filter (· ∉ poleOrders A) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hk⟩
      · simp only [Finset.mem_filter, Finset.mem_range, not_and]
        intro h
        exact absurd h (by omega)
    · refine Finset.filter_subset_filter _ fun x hx => ?_
      simp only [Finset.mem_range] at hx ⊢
      omega
  have := Finset.card_lt_card hsub
  omega

private theorem encard_missing_orders_eq_genus {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {A : Subalgebra K K⸨X⸩}
    (hCA : C.ring = A) : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g := by
  have hLevelSet : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} =
      ↑((Finset.range (2 * g + 1)).filter (· ∉ poleOrders A)) := by
    ext k
    simp only [Finset.coe_filter, Finset.mem_range]
    show (∀ f ∈ A, f.order ≠ -(k : ℤ)) ↔ _
    constructor
    · intro h
      have hk : k ∉ poleOrders A := fun ⟨f, hf, hfNeZero⟩ => h f hf hfNeZero
      exact ⟨Nat.lt_succ_of_le (gap_le_twice_genus hC hCA hk), hk⟩
    · rintro ⟨_, hk⟩ f hf hfNeZero
      exact hk ⟨f, hf, hfNeZero⟩
  rw [hLevelSet, Set.encard_coe_eq_coe_finsetCard, card_gaps_up_to_eq_genus hC hCA (le_refl _)]

theorem field_structure_from_basis_reduction : FieldStructureFromBasisReduction := by
  intro _ K _ g A
  refine ⟨fun hA hData3 => exists_standard_admissible_of_gap_count hA hData3, fun C hC hCA => ?_⟩
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => order_nonpos_of_mem_ring hC (hCA ▸ hf)
  refine ⟨hA, encard_missing_orders_eq_genus hC hCA, fun a y hy ha => ?_⟩
  exact finite_rank_eq_pole_order hA (fun k hk => gap_le_twice_genus hC hCA hk) y hy ha

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
