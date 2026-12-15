/- Reading edition
Classifies finite actions where each nonidentity element fixes exactly two points into
trivial groups, actions preserving a distinguished pair, or exceptional groups of orders
12, 24 or 60.
-/

module

public import P.Consequences.O.OrbitDefectCounting
public import P.Consequences.B.BranchDivisorClassification

@[expose] public section

namespace ArithmeticResults

private theorem card_orbit_mul_card_stabilizer {H X : Type*} [Group H] [MulAction H X] (x : X) :
    Nat.card (MulAction.orbit H x) * Nat.card (MulAction.stabilizer H x) = Nat.card H := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H x)

private theorem card_quotient_orbit_dvd_card_group {H X : Type*} [Group H] [MulAction H X]
    (ω : MulAction.orbitRel.Quotient H X) : Nat.card ω.orbit ∣ Nat.card H := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
  rw [MulAction.orbitRel.Quotient.orbit_mk]
  exact Dvd.intro _ (card_orbit_mul_card_stabilizer x)

private theorem smul_eq_of_card_orbit_one {H X : Type*} [Group H] [MulAction H X] {x : X}
    (hx : Nat.card (MulAction.orbit H x) = 1) (h : H) : h • x = x := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one] at hx
  obtain ⟨z, hz⟩ := hx
  have h1 : h • x ∈ MulAction.orbit H x := MulAction.mem_orbit x h
  have h2 : x ∈ MulAction.orbit H x := MulAction.mem_orbit_self x
  rw [hz, Set.mem_singleton_iff] at h1 h2
  exact h1.trans h2.symm

private theorem fix_or_swap_of_orbit_pair {H X : Type*} [Group H] [MulAction H X] {a b : X} (hab : a ≠ b)
    (hO : MulAction.orbit H a = {a, b}) (h : H) :
    h • a = a ∧ h • b = b ∨ h • a = b ∧ h • b = a := by
  have ha : h • a ∈ MulAction.orbit H a := MulAction.mem_orbit a h
  have hb : h • b ∈ MulAction.orbit H a :=
    MulAction.mem_orbit_of_mem_orbit h (by rw [hO]; exact Or.inr rfl)
  have hNonzero : h • a ≠ h • b := fun e => hab (smul_left_cancel h e)
  rw [hO] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hNonzero
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd (ha.trans hb.symm) hNonzero

private theorem exists_ne_one_of_one_lt_card {H : Type*} [Group H] [Finite H] {K : Subgroup H}
    (hK : 1 < Nat.card K) : ∃ h ∈ K, h ≠ 1 := by
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp hK
  obtain ⟨k, hk⟩ := exists_ne (1 : K)
  exact ⟨k, k.2, fun e => hk (Subtype.ext e)⟩

theorem trichotomy_of_two_fixed_points {H X : Type*} [Group H] [Finite H] [MulAction H X]
    [Finite X] (h2 : ∀ h : H, h ≠ 1 → {x : X | h • x = x}.ncard = 2) :
    Nat.card H = 1 ∨
    (∃ x y : X, x ≠ y ∧ (∀ h : H, h • x = x ∧ h • y = y ∨ h • x = y ∧ h • y = x) ∧
      ∃ h : H, h ≠ 1 ∧ h • x = x ∧ h • y = y) ∨
    (Nat.card H ∈ ({12, 24, 60} : Finset ℕ) ∧ ∀ h : H, ∃ e ∈ Finset.Icc 1 5, h ^ e = 1) := by
  classical
  have hn : 0 < Nat.card H := Nat.card_pos
  have : Finite (MulAction.orbitRel.Quotient H X) := Quotient.finite _
  let _ : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  let f : MulAction.orbitRel.Quotient H X → ℕ := fun ω => Nat.card ω.orbit
  have hf : ∀ x : X, f (Quotient.mk'' x) = Nat.card (MulAction.orbit H x) := fun x => by
    simp only [f, MulAction.orbitRel.Quotient.orbit_mk]
  let T := Finset.univ.filter (fun ω => f ω < Nat.card H)
  have hs : ∀ d ∈ T.val.map f, d ∣ Nat.card H ∧ d < Nat.card H := by
    intro d hd
    obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hd
    exact ⟨card_quotient_orbit_dvd_card_group ω, (Finset.mem_filter.mp hω).2⟩
  have hsum : ((T.val.map f).map (Nat.card H - ·)).sum = 2 * (Nat.card H - 1) := by
    rw [← orbit_defect_sum_of_two_fixed_points h2, finsum_eq_sum_of_fintype, Multiset.map_map]
    change ∑ ω ∈ T, (Nat.card H - f ω) = _
    exact Finset.sum_filter_of_ne (fun ω _ h => by omega)
  rcases branch_divisor_classification hn hs hsum with h1 | hEleven | h2s | ⟨hmem, h5⟩
  · exact Or.inl h1
  · by_cases hn1 : Nat.card H = 1
    · exact Or.inl hn1
    have hT : T.card = 2 := by simpa using congrArg Multiset.card hEleven
    obtain ⟨a, b, hab, hLocal11⟩ := Finset.card_eq_two.mp hT
    have hBase4 : ∀ ω ∈ T, f ω = 1 := fun ω hω => by
      have hm : f ω ∈ T.val.map f := Multiset.mem_map_of_mem f hω
      rw [hEleven] at hm
      simpa using hm
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective a
    obtain ⟨y, rfl⟩ := Quotient.mk''_surjective b
    have fx := smul_eq_of_card_orbit_one (H := H)
      ((hf x).symm.trans (hBase4 _ (by rw [hLocal11]; simp)))
    have hFixE := smul_eq_of_card_orbit_one (H := H)
      ((hf y).symm.trans (hBase4 _ (by rw [hLocal11]; simp)))
    have hxy : x ≠ y := fun e => hab (e ▸ rfl)
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    exact Or.inr (Or.inl ⟨x, y, hxy, fun g => Or.inl ⟨fx g, hFixE g⟩, h, hh, fx h, hFixE h⟩)
  · obtain ⟨ω, hω, hWitnessEq2⟩ := Multiset.mem_map.mp h2s
    have hlt := (Finset.mem_filter.mp hω).2
    obtain ⟨x0, rfl⟩ := Quotient.mk''_surjective ω
    rw [hf] at hWitnessEq2 hlt
    obtain ⟨a, b, hab, hO⟩ := Set.ncard_eq_two.mp ((Nat.card_coe_set_eq _).symm.trans hWitnessEq2)
    have ha : a ∈ MulAction.orbit H x0 := by rw [hO]; exact Or.inl rfl
    have hOrbit4 : MulAction.orbit H a = {a, b} := (MulAction.orbit_eq_iff.mpr ha).trans hO
    have hcard := card_orbit_mul_card_stabilizer (H := H) a
    rw [MulAction.orbit_eq_iff.mpr ha, hWitnessEq2] at hcard
    obtain ⟨h, hst, hh⟩ := exists_ne_one_of_one_lt_card (K := MulAction.stabilizer H a)
      (by omega)
    have hfa2 : h • a = a := hst
    have hfb : h • b = b := by
      rcases fix_or_swap_of_orbit_pair hab hOrbit4 h with hFrameEstimate | hFrameEstimate
      · exact hFrameEstimate.2
      · exact absurd (hfa2.symm.trans hFrameEstimate.1) hab
    exact Or.inr (Or.inl ⟨a, b, hab, fix_or_swap_of_orbit_pair hab hOrbit4, h, hh, hfa2, hfb⟩)
  · refine Or.inr (Or.inr ⟨hmem, fun h => ?_⟩)
    by_cases hh : h = 1
    · exact ⟨1, by simp, by simp [hh]⟩
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := {x : X | h • x = x})
      (by rw [h2 h hh]; norm_num)
    have hst : h ∈ MulAction.stabilizer H x := hx
    have hcard := card_orbit_mul_card_stabilizer (H := H) x
    have hNontrivial : 1 < Nat.card (MulAction.stabilizer H x) := by
      rw [Finite.one_lt_card_iff_nontrivial]
      exact ⟨⟨⟨h, hst⟩, 1, fun e => hh (congrArg Subtype.val e)⟩⟩
    have hSelection : 0 < Nat.card (MulAction.orbit H x) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨x, MulAction.mem_orbit_self x⟩⟩, inferInstance⟩
    have hlt : Nat.card (MulAction.orbit H x) < Nat.card H := by nlinarith
    have hMemRange : Nat.card (MulAction.orbit H x) ∈ T.val.map f := by
      rw [← hf]
      exact Multiset.mem_map_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hf]⟩)
    have hle := h5 _ hMemRange
    have hStabCardLeFive : Nat.card (MulAction.stabilizer H x) ≤ 5 := by nlinarith
    refine ⟨Nat.card (MulAction.stabilizer H x), Finset.mem_Icc.mpr ⟨by omega, hStabCardLeFive⟩, ?_⟩
    have hPowBound8 := pow_card_eq_one' (G := MulAction.stabilizer H x) (x := ⟨h, hst⟩)
    exact congrArg Subtype.val hPowBound8

end ArithmeticResults
