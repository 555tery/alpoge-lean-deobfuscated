/- Reading edition
Proves identities for real suprema over finite index types, including attainment,
products, sums, sigma and pi types, dependent propositions, absolute value positivity, and
infimum as product over supremum.
-/

import P.Vojta.H.HeightGapIntegralityCertificates
noncomputable section
namespace ArithmeticCore.Vojta
open scoped Classical

namespace SupRatioClosure

theorem le_ciSup_finite {ι : Type} [Finite ι] (g : ι → ℝ) (i : ι) : g i ≤ ⨆ j, g j :=
  le_ciSup (Set.finite_range g).bddAbove i

theorem ciSup_attained_or_zero {ι : Type} [Finite ι] (g : ι → ℝ) : (∃ i, g i = ⨆ j, g j) ∨ (⨆ j, g j) = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact .inr (Real.iSup_of_isEmpty g)
  · exact .inl exists_eq_ciSup_of_finite

theorem iSup_eq_of_le_of_attained_or_zero {ι : Type} [Finite ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) {c : ℝ} (h₁ : ∀ i, g i ≤ c)
    (h₂ : (∃ i, g i = c) ∨ c = 0) : ⨆ i, g i = c := by
  rcases h₂ with ⟨i, e⟩ | e
  · exact le_antisymm (Real.iSup_le h₁ (e ▸ hg i)) (e ▸ le_ciSup_finite g i)
  · exact le_antisymm (Real.iSup_le h₁ e.ge) (e ▸ Real.iSup_nonneg hg)

theorem ciSup_prod_mul {K L : Type} [Finite K] [Finite L] (a : K → ℝ) (b : L → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ l, 0 ≤ b l) : ⨆ q : K × L, a q.1 * b q.2 = (⨆ k, a k) * ⨆ l, b l := by
  refine iSup_eq_of_le_of_attained_or_zero _ (fun q => mul_nonneg (ha _) (hb _))
    (fun q => mul_le_mul (le_ciSup_finite a _) (le_ciSup_finite b _) (hb _) (Real.iSup_nonneg ha)) ?_
  rcases ciSup_attained_or_zero a with ⟨k, hRewrite7⟩ | hRewrite7
  · rcases ciSup_attained_or_zero b with ⟨l, el⟩ | el
    · exact .inl ⟨(k, l), by rw [hRewrite7, el]⟩
    · exact .inr (by rw [el, mul_zero])
  · exact .inr (by rw [hRewrite7, zero_mul])

theorem ciSup_sum_elim {K L : Type} [Finite K] [Finite L] (a : K → ℝ) (b : L → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ l, 0 ≤ b l) : ⨆ q : K ⊕ L, Sum.elim a b q = max (⨆ k, a k) (⨆ l, b l) := by
  refine iSup_eq_of_le_of_attained_or_zero _ (fun q => by cases q <;> simp [ha, hb]) (fun q => ?_) ?_
  · cases q with
    | inl k => exact (le_ciSup_finite a k).trans (le_max_left _ _)
    | inr l => exact (le_ciSup_finite b l).trans (le_max_right _ _)
  · rcases le_total (⨆ k, a k) (⨆ l, b l) with h | h
    · rw [max_eq_right h]
      rcases ciSup_attained_or_zero b with ⟨l, e⟩ | e
      · exact .inl ⟨.inr l, e⟩
      · exact .inr e
    · rw [max_eq_left h]
      rcases ciSup_attained_or_zero a with ⟨k, e⟩ | e
      · exact .inl ⟨.inl k, e⟩
      · exact .inr e

theorem ciSup_sigma {ι : Type} [Finite ι] {K : ι → Type} [∀ i, Finite (K i)] (g : ∀ i, K i → ℝ)
    (hg : ∀ i k, 0 ≤ g i k) : ⨆ q : Σ i, K i, g q.1 q.2 = ⨆ i, ⨆ k, g i k := by
  refine iSup_eq_of_le_of_attained_or_zero _ (fun q => hg _ _) (fun q => (le_ciSup_finite (g q.1) q.2).trans (le_ciSup_finite (fun i => ⨆ k, g i k) q.1)) ?_
  rcases ciSup_attained_or_zero (fun i => ⨆ k, g i k) with ⟨i, e⟩ | e
  · rcases ciSup_attained_or_zero (g i) with ⟨k, e'⟩ | e'
    · exact .inl ⟨⟨i, k⟩, e'.trans e⟩
    · exact .inr (e.symm.trans e')
  · exact .inr e

theorem ciSup_pi_prod {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Finite (K i)] (g : ∀ i, K i → ℝ)
    (hg : ∀ i k, 0 ≤ g i k) : ⨆ h : (∀ i, K i), ∏ i, g i (h i) = ∏ i, ⨆ k, g i k := by
  refine iSup_eq_of_le_of_attained_or_zero _ (fun h => Finset.prod_nonneg fun i _ => hg _ _)
    (fun h => Finset.prod_le_prod₀ (fun i _ => hg _ _) fun i _ => le_ciSup_finite (g i) (h i)) ?_
  by_cases imported_bound_spec : ∀ i, ∃ k, g i k = ⨆ k, g i k
  · choose h hh using imported_bound_spec
    exact .inl ⟨h, Finset.prod_congr rfl fun i _ => hh i⟩
  · obtain ⟨i, hi⟩ := not_forall.1 imported_bound_spec
    simp only [not_exists] at hi
    rcases ciSup_attained_or_zero (g i) with ⟨k, e⟩ | e
    · exact absurd e (hi k)
    · exact .inr (Finset.prod_eq_zero (Finset.mem_univ i) e)

theorem ciSup_psigma_pos {p : Prop} {A : p → Type} [∀ h, Finite (A h)] (g : ∀ h, A h → ℝ) (hg : ∀ h k, 0 ≤ g h k)
    (h : p) : ⨆ x : (Σ' h, A h), g x.1 x.2 = ⨆ k, g h k := by
  refine iSup_eq_of_le_of_attained_or_zero _ (fun x => hg _ _) (fun x => le_ciSup_finite (g h) x.2) ?_
  rcases ciSup_attained_or_zero (g h) with ⟨k, e⟩ | e
  · exact .inl ⟨⟨h, k⟩, e⟩
  · exact .inr e

theorem ciSup_psigma_neg {p : Prop} {A : p → Type} (g : ∀ h, A h → ℝ) (h : ¬p) :
    ⨆ x : (Σ' h, A h), g x.1 x.2 = 0 := by
  have : IsEmpty (Σ' h, A h) := ⟨fun x => h x.1⟩
  exact Real.iSup_of_isEmpty _

theorem iSup_abs_pos_of_ne_zero2 {K k : Type} [Finite K] [Field k] (v : AbsoluteValue k ℝ) (T : K → k) (h : T ≠ 0) :
    0 < ⨆ j, v (T j) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact lt_of_lt_of_le (v.pos_iff.2 hj) (le_ciSup_finite (fun j => v (T j)) j)

theorem ciSup_absValue_zero {K k : Type} [Field k] (v : AbsoluteValue k ℝ) : ⨆ _j : K, v (0 : k) = 0 := by
  simp

theorem ciInf_eq_prod_mul_inv_ciSup {ι : Type} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ⨅ i, g i = (∏ i, g i) * (⨆ i, ∏ j ∈ Finset.univ.erase i, g j)⁻¹ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iInf_of_isEmpty, Real.iSup_of_isEmpty, inv_zero, mul_zero]
  by_cases hz : ∃ i, g i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
    exact le_antisymm (hi ▸ ciInf_le (Set.finite_range g).bddBelow i) (Real.iInf_nonneg hg)
  simp only [not_exists] at hz
  have hp : ∀ i, 0 < g i := fun i => lt_of_le_of_ne (hg i) (Ne.symm (hz i))
  obtain ⟨i₀, e₀⟩ := exists_eq_ciInf_of_finite (f := g)
  have hP : 0 < ∏ i, g i := Finset.prod_pos fun i _ => hp i
  have he : ∀ i, ∏ j ∈ Finset.univ.erase i, g j = (∏ j, g j) / g i := fun i => by
    rw [eq_div_iff (hz i), Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hs : ⨆ i, ∏ j ∈ Finset.univ.erase i, g j = (∏ j, g j) / g i₀ := by
    simp only [he]
    refine iSup_eq_of_le_of_attained_or_zero _ (fun i => (div_pos hP (hp i)).le) (fun i => ?_) (.inl ⟨i₀, rfl⟩)
    refine div_le_div_of_nonneg_left hP.le (hp i₀) ?_
    rw [e₀]
    exact ciInf_le (Set.finite_range g).bddBelow i
  rw [hs, ← e₀]
  field_simp

end SupRatioClosure
end ArithmeticCore.Vojta
