/- Reading edition
Shows that monic pole elements of orders 2g and 2g+1 give an integral and birational plane
model of a standard filtered algebra, using leading coefficients and a coprime order
counting argument.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton

noncomputable section

open scoped LaurentSeries
open Polynomial

namespace ArithmeticCore.MilnorWood2.Approximation3.AuxiliaryBounds3.Birational2
open Genus2 Genus2.LaurentFiltrations

variable {E : Type} [Field E]

private theorem order_eq_of_first_nonzero {x : E⸨X⸩} {N : ℤ} (hN : x.coeff N ≠ 0) (hlt : ∀ n < N, x.coeff n = 0) :
    x.order = N := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hN) (not_lt.mp fun h => ?_)
  have hx : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hN
  have := hlt _ h
  rw [← HahnSeries.leadingCoeff_eq] at this
  exact HahnSeries.leadingCoeff_ne_zero.mpr hx this

private theorem coeff_mul_leading {x w : E⸨X⸩} {M N : ℤ} (hx : x.coeff M ≠ 0) (hx' : ∀ n < M, x.coeff n = 0)
    (hw : w.coeff N ≠ 0) (hw' : ∀ n < N, w.coeff n = 0) :
    (x * w).coeff (M + N) = x.coeff M * w.coeff N ∧ ∀ n < M + N, (x * w).coeff n = 0 := by
  have hxo := order_eq_of_first_nonzero hx hx'
  have hwo := order_eq_of_first_nonzero hw hw'
  have hx0 : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hx
  have hw0 : w ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hw
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  · have hmul := HahnSeries.coeff_mul_order_add_order x w
    rw [hxo, hwo, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hxo, hwo] at hmul
    exact hmul
  · rw [HahnSeries.order_mul hx0 hw0, hxo, hwo]
    exact hn

private theorem isMonicPole_pow2 {k : ℕ} {y : E⸨X⸩} (hy : IsMonicPole k y) (m : ℕ) : IsMonicPole (k * m) (y ^ m) := by
  induction m with
  | zero =>
    refine ⟨by simp [HahnSeries.coeff_one], fun n hn => ?_⟩
    simp only [mul_zero, Nat.cast_zero, neg_zero] at hn
    simp [HahnSeries.coeff_one, hn.ne]
  | succ m ih =>
    have h := coeff_mul_leading (by rw [ih.1]; exact one_ne_zero) ih.2 (by rw [hy.1]; exact one_ne_zero) hy.2
    have he : -((k * m : ℕ) : ℤ) + -(k : ℤ) = -((k * (m + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [he, ih.1, hy.1, mul_one, ← pow_succ] at h
    exact h

private theorem aeval_isMonicPole_leading {k : ℕ} (hk : 0 < k) {y : E⸨X⸩} (hy : IsMonicPole k y) {p : E[X]} :
    (aeval y p).coeff (-((k * p.natDegree : ℕ) : ℤ)) = p.leadingCoeff ∧
      ∀ n < -((k * p.natDegree : ℕ) : ℤ), (aeval y p).coeff n = 0 := by
  have hsum : ∀ n ≤ -((k * p.natDegree : ℕ) : ℤ),
      (aeval y p).coeff n = p.leadingCoeff * (y ^ p.natDegree).coeff n := by
    intro n hn
    rw [aeval_eq_sum_range, HahnSeries.coeff_sum, Finset.sum_eq_single p.natDegree]
    · rw [Algebra.smul_def, algebraMap_eq_single_zero, HahnSeries.coeff_single_zero_mul, Polynomial.leadingCoeff]
    · intro i hi hNonzero
      have hi' : i < p.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hNonzero
      rw [Algebra.smul_def, algebraMap_eq_single_zero, HahnSeries.coeff_single_zero_mul, (isMonicPole_pow2 hy i).2 n ?_,
        mul_zero]
      have : k * i < k * p.natDegree := Nat.mul_lt_mul_of_pos_left hi' hk
      omega
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  refine ⟨?_, fun n hn => ?_⟩
  · rw [hsum _ le_rfl, (isMonicPole_pow2 hy _).1, mul_one]
  · rw [hsum _ hn.le, (isMonicPole_pow2 hy _).2 n hn, mul_zero]

private theorem eq_of_mul_add_mul_eq_of_lt {g a b i j : ℕ} (hi : i < 2 * g) (hj : j < 2 * g)
    (h : 2 * g * a + (2 * g + 1) * i = 2 * g * b + (2 * g + 1) * j) : i = j := by
  have h' : 2 * g * (a + i) + i = 2 * g * (b + j) + j := by linarith
  have := congrArg (· % (2 * g)) h'
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact this

theorem eq_zero_of_sum_aeval_mul_pow_eq_zero2 {g : ℕ} (hg : 0 < g) {y z : E⸨X⸩} (hy : IsMonicPole (2 * g) y)
    (hz : IsMonicPole (2 * g + 1) z) (p : Fin (2 * g) → E[X]) (h : ∑ i, aeval y (p i) * z ^ (i : ℕ) = 0) :
    ∀ i, p i = 0 := by
  classical
  by_contra hNonzero
  push Not at hNonzero
  obtain ⟨i₁, hi₁⟩ := hNonzero
  set S := Finset.univ.filter fun i => p i ≠ 0 with hS4
  have hS : S.Nonempty := ⟨i₁, by simp [S, hi₁]⟩
  let w : Fin (2 * g) → ℕ := fun i => 2 * g * (p i).natDegree + (2 * g + 1) * i
  have hPointwise : ∀ i, p i ≠ 0 → (aeval y (p i) * z ^ (i : ℕ)).coeff (-(w i : ℤ)) = (p i).leadingCoeff ∧
      ∀ n < -(w i : ℤ), (aeval y (p i) * z ^ (i : ℕ)).coeff n = 0 := by
    intro i hi
    have ha := aeval_isMonicPole_leading (by omega) hy (p := p i)
    have hFAux6 := isMonicPole_pow2 hz i
    have hm := coeff_mul_leading (by rw [ha.1]; exact leadingCoeff_ne_zero.mpr hi) ha.2
      (by rw [hFAux6.1]; exact one_ne_zero) hFAux6.2
    have he : -((2 * g * (p i).natDegree : ℕ) : ℤ) + -(((2 * g + 1) * (i : ℕ) : ℕ) : ℤ) = -(w i : ℤ) := by
      simp only [w]; push_cast; ring
    rw [he, ha.1, hFAux6.1, mul_one] at hm
    exact hm
  obtain ⟨i₀, hI0Mem2, hMin2⟩ := S.exists_max_image w hS
  have hi₀ : p i₀ ≠ 0 := (Finset.mem_filter.mp hI0Mem2).2
  have key : (∑ i, aeval y (p i) * z ^ (i : ℕ)).coeff (-(w i₀ : ℤ)) ≠ 0 := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single i₀]
    · rw [(hPointwise i₀ hi₀).1]
      exact leadingCoeff_ne_zero.mpr hi₀
    · intro i _ hNonzero
      by_cases hpi : p i = 0
      · simp [hpi]
      · have hle : w i ≤ w i₀ := hMin2 i (by simp [S, hpi])
        have hne' : w i ≠ w i₀ := fun heq => hNonzero (Fin.ext (eq_of_mul_add_mul_eq_of_lt i.2 i₀.2 heq))
        exact (hPointwise i hpi).2 _ (by omega)
    · simp
  rw [h] at key
  exact key (by simp)

theorem adjoin_integral_and_birational (hMinimalVectors : FieldStructure) {E : Type} [Field E] {g : ℕ}
    (hg : 0 < g) {A : Subalgebra E E⸨X⸩} (C : SaturatedFiltration E g) (hC : C.IsStandard) (hCA : C.ring = A) {y z : E⸨X⸩}
    (hy : y ∈ A) (hz : z ∈ A) (hyPole : IsMonicPole (2 * g) y) (hzPole2 : IsMonicPole (2 * g + 1) z) : ∀ a ∈ A,
      IsIntegral (Algebra.adjoin E {y}) a ∧ ∃ c ∈ Algebra.adjoin E {y}, c ≠ 0 ∧ c * a ∈ Algebra.adjoin E {y, z} := by
  classical
  intro a ha
  set Y : A := ⟨y, hy⟩
  set Z : A := ⟨z, hz⟩
  obtain ⟨-, -, hfin⟩ := (hMinimalVectors E g A).2 C hC hCA
  obtain ⟨hF, hrank⟩ := hfin (2 * g) Y hyPole (by omega)
  have hMapEq12 : ∀ r : A, r ∈ Algebra.adjoin E {Y} → (r : E⸨X⸩) ∈ Algebra.adjoin E {y} := by
    intro r hr
    have hle : Algebra.adjoin E {Y} ≤ (Algebra.adjoin E {y}).comap A.val :=
      Algebra.adjoin_le (by
        rintro _ rfl
        exact Algebra.subset_adjoin rfl)
    exact hle hr
  refine ⟨?_, ?_⟩
  · let φ : Algebra.adjoin E {Y} →ₐ[E] Algebra.adjoin E {y} :=
      (A.val.comp (Algebra.adjoin E {Y}).val).codRestrict _ (fun r => hMapEq12 r.1 r.2)
    have hint : IsIntegral (Algebra.adjoin E {Y}) (⟨a, ha⟩ : A) := Algebra.IsIntegral.isIntegral _
    exact IsIntegral.map_of_comp_eq (φ : Algebra.adjoin E {Y} →+* Algebra.adjoin E {y})
      (A.val : A →+* E⸨X⸩) (by ext r; rfl) hint
  · let v : Option (Fin (2 * g)) → A := fun o => o.elim ⟨a, ha⟩ fun i => Z ^ (i : ℕ)
    have hOneLe : ¬ LinearIndependent (Algebra.adjoin E {Y}) v := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [hrank] at this
      simp at this
    rw [Fintype.linearIndependent_iff] at hOneLe
    push Not at hOneLe
    obtain ⟨c, hsum, i, hi⟩ := hOneLe
    rw [Fintype.sum_option] at hsum
    have hVal2 : ((c none : A) : E⸨X⸩) * a + ∑ j, ((c (some j) : A) : E⸨X⸩) * z ^ (j : ℕ) = 0 := by
      have h' := congrArg (fun w : A => (w : E⸨X⸩)) hsum
      simp only [v, Option.elim, Subalgebra.coe_add, Subalgebra.coe_zero, AddSubmonoidClass.coe_finsetSum,
        Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow] at h'
      exact h'
    have hCoeffBound : ∀ j, ∃ q : E[X], aeval y q = ((c (some j) : A) : E⸨X⸩) := by
      intro j
      have hm := hMapEq12 _ (c (some j)).2
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
      obtain ⟨q, hq⟩ := hm
      exact ⟨q, hq⟩
    choose q hq using hCoeffBound
    have hc0 : ((c none : A) : E⸨X⸩) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hVal2
      have hZero := eq_zero_of_sum_aeval_mul_pow_eq_zero2 hg hyPole hzPole2 q (by simpa only [hq] using hVal2)
      apply hi
      cases i with
      | none => exact Subtype.ext (Subtype.ext h0)
      | some j => exact Subtype.ext (Subtype.ext (by rw [← hq j, hZero j, map_zero]; rfl))
    refine ⟨_, hMapEq12 _ (c none).2, hc0, ?_⟩
    have heq : ((c none : A) : E⸨X⸩) * a = -∑ j, ((c (some j) : A) : E⸨X⸩) * z ^ (j : ℕ) :=
      eq_neg_of_add_eq_zero_left hVal2
    rw [heq]
    refine neg_mem (Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _))
    · exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert y {z})) (hMapEq12 _ (c (some j)).2)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem y rfl)

end ArithmeticCore.MilnorWood2.Approximation3.AuxiliaryBounds3.Birational2
