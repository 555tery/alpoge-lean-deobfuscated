/- Reading edition
Constructs normalized generators at attainable pole orders and recovers a standard genus g
filtration from a subalgebra with nonpositive orders and exactly g gaps.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.FieldStructure.PoleSemigroupReduction
open ArithmeticCore.MilnorWood2.Genus2

variable {K : Type} [Field K]

def poleOrders (A : Subalgebra K K⸨X⸩) : Set ℕ := {k | ∃ f ∈ A, f.order = -(k : ℤ)}

def IsReducedPoleGenerator (A : Subalgebra K K⸨X⸩) (j : ℕ) (e : K⸨X⸩) : Prop :=
  e ∈ A ∧ (∀ n < -(j : ℤ), e.coeff n = 0) ∧ e.coeff (-(j : ℤ)) = 1 ∧
    ∀ i ∈ poleOrders A, i ≠ j → e.coeff (-(i : ℤ)) = 0

theorem order_eq_of_first_nonzero_coeff {x : K⸨X⸩} {m : ℤ} (hLow4 : ∀ n < m, x.coeff n = 0)
    (hm : x.coeff m ≠ 0) : x.order = m := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hm rfl
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  push Not at h
  exact (mt HahnSeries.coeff_order_eq_zero.mp hx) (hLow4 _ h)

theorem zero_mem_pole_orders (A : Subalgebra K K⸨X⸩) : 0 ∈ poleOrders A := by
  exact ⟨1, A.one_mem, by simp⟩

theorem exists_nonzero_of_mem_pole_orders {A : Subalgebra K K⸨X⸩} {k : ℕ}
    (hk : k ∈ poleOrders A) : ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) := by
  obtain ⟨f, hf, hfo⟩ := hk
  by_cases h0 : f = 0
  · subst h0
    have hkReal : (k : ℤ) = 0 := by simpa using hfo.symm
    exact ⟨1, A.one_mem, one_ne_zero, by simp [hkReal]⟩
  · exact ⟨f, hf, h0, hfo⟩

theorem add_mem_pole_orders {A : Subalgebra K K⸨X⸩} {i j : ℕ} (hi : i ∈ poleOrders A)
    (hj : j ∈ poleOrders A) : i + j ∈ poleOrders A := by
  obtain ⟨f, hf, hfNeZero2, hfo⟩ := exists_nonzero_of_mem_pole_orders hi
  obtain ⟨h, hh, hhNonneg2, hLocalBound23⟩ := exists_nonzero_of_mem_pole_orders hj
  refine ⟨f * h, A.mul_mem hf hh, ?_⟩
  rw [HahnSeries.order_mul hfNeZero2 hhNonneg2, hfo, hLocalBound23]
  push_cast
  ring

theorem eq_zero_of_pole_coeffs_zero {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {z : K⸨X⸩} (hz : z ∈ A) (N : ℕ) (hLow4 : ∀ n < -(N : ℤ), z.coeff n = 0)
    (hmid : ∀ i ≤ N, i ∈ poleOrders A → z.coeff (-(i : ℤ)) = 0) : z = 0 := by
  by_contra h0
  have hValEq := hA z hz
  have hNonzero : z.coeff z.order ≠ 0 := (mt HahnSeries.coeff_order_eq_zero.mp h0)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z.order = -(k : ℤ) := ⟨(-z.order).toNat, by omega⟩
  have hkLe : k ≤ N := by
    by_contra hlt
    exact hNonzero (hLow4 _ (by omega))
  exact hNonzero (by rw [hk]; exact hmid k hkLe ⟨z, hz, hk⟩)

theorem exists_reduced_pole_generator (A : Subalgebra K K⸨X⸩) (j : ℕ) (hj : j ∈ poleOrders A) :
    ∃ e, IsReducedPoleGenerator A j e := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  choose! E hE using ih
  obtain ⟨h, hhMem, hhNonneg2, hLocalBound23⟩ := exists_nonzero_of_mem_pole_orders hj
  have hc : h.coeff (-(j : ℤ)) ≠ 0 := by rw [← hLocalBound23]; exact (mt HahnSeries.coeff_order_eq_zero.mp hhNonneg2)
  set c := h.coeff (-(j : ℤ))
  have hCoeffVanish4 : ∀ n < -(j : ℤ), h.coeff n = 0 := fun n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (hLocalBound23 ▸ hn)
  set T := (Finset.range j).filter (· ∈ poleOrders A)
  have hT : ∀ i ∈ T, i < j ∧ i ∈ poleOrders A := fun i hi => by
    simp only [T, Finset.mem_filter, Finset.mem_range] at hi
    exact hi
  set e := c⁻¹ • h - ∑ i ∈ T, (c⁻¹ * h.coeff (-(i : ℤ))) • E i
  have hcoeff : ∀ n, e.coeff n = c⁻¹ * h.coeff n - ∑ i ∈ T, c⁻¹ * h.coeff (-(i : ℤ)) * (E i).coeff n := by
    intro n
    simp [e, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  have hLow4 : ∀ n < -(j : ℤ), e.coeff n = 0 := by
    intro n hn
    rw [hcoeff, hCoeffVanish4 n hn, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(hE i (hT i hi).1 (hT i hi).2).2.1 n (by have := (hT i hi).1; omega), mul_zero]
  refine ⟨e, ?_, hLow4, ?_, ?_⟩
  · refine A.sub_mem (smul_mem_laurent_subalgebra A _ hhMem) (A.sum_mem fun i hi => ?_)
    exact smul_mem_laurent_subalgebra A _ (hE i (hT i hi).1 (hT i hi).2).1
  · rw [hcoeff, inv_mul_cancel₀ hc]
    rw [Finset.sum_eq_zero fun i hi => by
      rw [(hE i (hT i hi).1 (hT i hi).2).2.2.2 j hj (by have := (hT i hi).1; omega), mul_zero]]
    simp
  · intro i' hi' hNonzero
    rcases lt_or_gt_of_ne hNonzero with hlt | hgt
    · have hiPrimeMem : i' ∈ T := by simp [T, hlt, hi']
      rw [hcoeff, Finset.sum_eq_single i']
      · rw [(hE i' hlt hi').2.2.1]; ring
      · intro b hb hb'
        rw [(hE b (hT b hb).1 (hT  b hb).2).2.2.2 i' hi' (Ne.symm hb'), mul_zero]
      · intro h; exact absurd hiPrimeMem h
    · exact hLow4 _ (by omega)

theorem eq_sum_reduced_pole_generators {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {E : ℕ → K⸨X⸩} (hE : ∀ j ∈ poleOrders A, IsReducedPoleGenerator A j (E j)) {v : K⸨X⸩} (hWitness : v ∈ A)
    (N : ℕ) (hLow4 : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v = ∑ j ∈ (Finset.range (N + 1)).filter (· ∈ poleOrders A), v.coeff (-(j : ℤ)) • E j := by
  set F := (Finset.range (N + 1)).filter (· ∈ poleOrders A)
  have hF : ∀ j ∈ F, j ≤ N ∧ j ∈ poleOrders A := fun j hj => by
    simp only [F, Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨by omega, hj.2⟩
  have hcoeff : ∀ n, (v - ∑ j ∈ F, v.coeff (-(j : ℤ)) • E j).coeff n =
      v.coeff n - ∑ j ∈ F, v.coeff (-(j : ℤ)) * (E j).coeff n := by
    intro n
    simp [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  refine (sub_eq_zero.mp (eq_zero_of_pole_coeffs_zero hA ?_ N ?_ ?_))
  · exact A.sub_mem hWitness (A.sum_mem fun j hj => smul_mem_laurent_subalgebra A _ (hE j (hF j hj).2).1)
  · intro n hn
    rw [hcoeff, hLow4 n hn, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [(hE j (hF j hj).2).2.1 n (by have := (hF j hj).1; omega), mul_zero]
  · intro i hi hiAux
    have haiAux : i ∈ F := by simp [F, hiAux]; omega
    rw [hcoeff, Finset.sum_eq_single i]
    · rw [(hE i hiAux).2.2.1]; ring
    · intro b hb hb'
      rw [(hE b (hF b hb).2).2.2.2 i hiAux (Ne.symm hb'), mul_zero]
    · intro h; exact absurd haiAux h

theorem exists_pole_bound {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {v : K⸨X⸩} (hWitness : v ∈ A) : ∃ N : ℕ, ∀ n < -(N : ℤ), v.coeff n = 0 := by
  refine ⟨(-v.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  have := hA v hWitness
  omega

theorem mem_pole_orders_of_twice_genus_le {A : Subalgebra K K⸨X⸩} {g : ℕ}
    (hData3 : {k : ℕ | k ∉ poleOrders A}.encard = g) {k : ℕ} (hk : 2 * g ≤ k) :
    k ∈ poleOrders A := by
  by_contra hkA
  let φ : ℕ → ℕ := fun i => if i ∈ poleOrders A then k - i else i
  have hmaps : ∀ i ∈ Finset.range (g + 1), φ i ∈ {k : ℕ | k ∉ poleOrders A} := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases h : i ∈ poleOrders A
    · have hφ : φ i = k - i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      intro hki
      apply hkA
      have := add_mem_pole_orders h            hki
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · have hφ : φ i = i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      exact h
  have hinj : Set.InjOn φ ↑(Finset.range (g + 1)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_cases h1 : i ∈ poleOrders A <;> by_cases h2 : j ∈ poleOrders A <;>
      simp only [φ, h1, h2, ↓reduceIte] at hij
    · omega
    · have : i = j := by omega
      subst this
      exact absurd h1 h2
    · have : i = j := by omega
      subst this
      exact absurd h2 h1
    · exact hij
  have hcard : ((Finset.range (g + 1)).image φ).card = g + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : (↑((Finset.range (g + 1)).image φ) : Set ℕ) ⊆ {k : ℕ | k ∉ poleOrders A} := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hmaps i hi
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, hcard, hData3] at this
  norm_cast at this
  omega

theorem exists_standard_admissible_of_gap_count {A : Subalgebra K K⸨X⸩} {g : ℕ} (hA : ∀ f ∈ A, f.order ≤ 0)
    (hData3 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g) :
    ∃ C : SaturatedFiltration K g, C.IsStandard ∧ C.IsAdmissibleZeta ∧ C.ring = A := by
  have hLevelSet : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} = {k : ℕ | k ∉ poleOrders A} := by
    ext k
    simp [poleOrders]
  rw [hLevelSet] at hData3
  have hPowLe : ∀ k, 2 * g ≤ k → k ∈ poleOrders A := fun k hk =>
    mem_pole_orders_of_twice_genus_le hData3 hk
  choose! E hE using exists_reduced_pole_generator A
  let S : Finset ℕ := (Finset.range (2 * g)).filter (· ∉ poleOrders A)
  have hS : ∀ j, j ∈ S ↔ j ∉ poleOrders A := by
    intro j
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra h'
      exact h (hPowLe j (by omega))
  have hSetEq4 : (↑S : Set ℕ) = {k : ℕ | k ∉ poleOrders A} := by
    ext j
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, hS]
  let C : SaturatedFiltration K g := ⟨S, fun j => if j ∈ poleOrders A then E j else 0⟩
  have hfA : ∀ j, C.f j ∈ A := by
    intro j
    simp only [C]
    split_ifs with h
    exacts [(hE j h).1, A.zero_mem]
  have hENonneg : E 0 = 1 := by
    have h0 := hE 0 (zero_mem_pole_orders A)
    refine sub_eq_zero.mp (eq_zero_of_pole_coeffs_zero hA (sub_mem h0.1 A.one_mem) 0 ?_ ?_)
    · intro n hn
      have hnNonneg : n ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, h0.2.1 n hn, HahnSeries.coeff_one]
      simp [hnNonneg]
    · intro i hi _
      have : i = 0 := by omega
      subst this
      rw [HahnSeries.coeff_sub, h0.2.2.1, HahnSeries.coeff_one]
      simp
  have hSpan : ∀ v ∈ A, v ∈ Submodule.span K (Set.range C.f) := by
    intro v hWitness
    obtain ⟨N, hN⟩ := exists_pole_bound hA hWitness
    rw [eq_sum_reduced_pole_generators hA hE hWitness N hN]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
    have : j ∈ poleOrders A := (Finset.mem_filter.mp hj).2
    simp [C, this]
  have hMulEq : C.ring = A := by
    apply le_antisymm
    · exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hfA j)
    · intro v hWitness
      refine Submodule.span_induction (p := fun x _ => x ∈ C.ring) (fun x hx => ?_) ?_
        (fun x y _ _ hx hy => C.ring.add_mem hx hy)
        (fun c x _ hx => smul_mem_laurent_subalgebra C.ring c hx) (hSpan v hWitness)
      · exact Algebra.subset_adjoin hx
      · exact C.ring.zero_mem
  refine ⟨C, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hMulEq⟩
  · have := hData3
    rw [← hSetEq4, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  · intro i hi
    rw [hS] at hi
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact absurd (zero_mem_pole_orders A) hi
      · exact h
    · by_contra h
      exact hi (hPowLe i (by omega))
  · show (if 0 ∈ poleOrders A then E 0 else 0) = 1
    simp only [zero_mem_pole_orders A, ↓reduceIte, hENonneg]
  · intro j hj
    rw [hS] at hj
    show (if j ∈ poleOrders A then E j else 0) = 0
    simp only [hj, ↓reduceIte]
  · intro j hj i hi
    rw [hS, not_not] at hj hi
    show (if j ∈ poleOrders A then E j else 0).coeff _ = _
    simp only [hj, ↓reduceIte]
    split_ifs with hij
    · subst hij
      exact (hE i hj).2.2.1
    · exact (hE j hj).2.2.2 i hi hij
  · intro i j
    exact hSpan _ (A.mul_mem (hfA i) (hfA j))
  · intro j w hw
    show (if j ∈ poleOrders A then E j else 0).coeff (w - j) = 0
    split_ifs with h
    · exact (hE j h).2.1 _ (by omega)
    · simp

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.FieldStructure.PoleSemigroupReduction
