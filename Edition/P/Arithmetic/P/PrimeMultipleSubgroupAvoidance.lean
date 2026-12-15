/- Reading edition
Shows that fewer than q proper additive subgroups containing every q-fold multiple cannot
cover an additive commutative group when q is prime.
-/

module
public import P.Arithmetic.G.GaloisOrbitInterpolationStatements

@[expose] public section

namespace ArithmeticCore.UniformSelection.Loc

theorem mem_of_prime_nsmul_and_lt_nsmul {G : Type} [AddCommGroup G] {h : AddSubgroup G} {q m : ℕ}
    (hq : q.Prime) (hm0 : 0 < m) (hRatioBound5 : m < q) {x : G} (hEvalQ2 : q • x ∈ h) (hMaxBound : m • x ∈ h) :
    x ∈ h := by
  obtain ⟨a, b, hab⟩ : IsCoprime (m : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm0 hRatioBound5)).symm
  have hx : x = a • ((m : ℤ) • x) + b • ((q : ℤ) • x) := by
    rw [← mul_smul, ← mul_smul, ← add_smul, hab, one_smul]
  rw [hx]
  exact h.add_mem (h.zsmul_mem (by rwa [natCast_zsmul]) a) (h.zsmul_mem (by rwa [natCast_zsmul]) b)

theorem exists_outside_prime_subgroups {G : Type} [AddCommGroup G] {q : ℕ} (hq : q.Prime)
    (H : Finset (AddSubgroup G)) (hcard : H.card < q) (hH : ∀ h ∈ H, h ≠ ⊤ ∧ ∀ g : G, q • g ∈ h) :
    ∃ g : G, ∀ h ∈ H, g ∉ h := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert h₁ s hnot ih =>
    have hs : s.card < q := lt_of_le_of_lt (Finset.card_le_card (Finset.subset_insert _ _)) hcard
    obtain ⟨x, hx⟩ := ih hs fun h hh => hH h (Finset.mem_insert_of_mem hh)
    obtain ⟨hNonzero, -⟩ := hH h₁ (Finset.mem_insert_self _ _)
    by_cases hx1 : x ∈ h₁
    · obtain ⟨y, hy⟩ : ∃ y, y ∉ h₁ := by
        by_contra hc
        exact hNonzero (eq_top_iff.mpr fun y _ => by_contra fun hy => hc ⟨y, hy⟩)
      have hdiff : ∀ h : AddSubgroup G, ∀ k k' : ℕ, k < k' → y + k • x ∈ h → y + k' • x ∈ h →
          (k' - k) • x ∈ h := by
        intro h k k' hlt h1 h2
        have e : y + k' • x = (y + k • x) + (k' - k) • x := by
          rw [add_assoc, ← add_nsmul, Nat.add_sub_of_le hlt.le]
        have e2 : (k' - k) • x = (y + k' • x) - (y + k • x) := by rw [e]; simp
        rw [e2]
        exact h.sub_mem h2 h1
      have hBadCard : (s.biUnion fun h => (Finset.range q).filter fun k => y + k • x ∈ h).card <
          (Finset.range q).card := by
        rw [Finset.card_range]
        refine lt_of_le_of_lt Finset.card_biUnion_le (lt_of_le_of_lt
          (Finset.sum_le_card_nsmul s _ 1 fun h hh => ?_) (by simpa using hs))
        rw [Finset.card_le_one]
        intro k hk k' hk'
        simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
        have hEvalQ2 := (hH h (Finset.mem_insert_of_mem hh)).2 x
        by_contra hKLe
        apply hx h hh
        rcases lt_or_gt_of_ne hKLe with hlt | hlt
        · exact mem_of_prime_nsmul_and_lt_nsmul hq (by omega) (by omega) hEvalQ2 (hdiff h k k' hlt hk.2 hk'.2)
        · exact mem_of_prime_nsmul_and_lt_nsmul hq (by omega) (by omega) hEvalQ2 (hdiff h k' k hlt hk'.2 hk.2)
      obtain ⟨k, hk, hNotMem24⟩ := Finset.exists_mem_notMem_of_card_lt_card hBadCard
      refine ⟨y + k • x, fun h hh => ?_⟩
      rcases Finset.mem_insert.mp hh with rfl | hh
      · intro hmem
        apply hy
        simpa using h.sub_mem hmem (h.nsmul_mem hx1 k)
      · intro hmem
        exact hNotMem24 (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨hk, hmem⟩⟩)
    · refine ⟨x, fun h hh => ?_⟩
      rcases Finset.mem_insert.mp hh with rfl | hh
      · exact hx1
      · exact hx h hh

theorem prime_index_subgroup_avoidance : PrimeIndexSubgroupAvoidance := fun _ _ _ H hq hcard hH =>
    exists_outside_prime_subgroups hq H hcard hH

end ArithmeticCore.UniformSelection.Loc
