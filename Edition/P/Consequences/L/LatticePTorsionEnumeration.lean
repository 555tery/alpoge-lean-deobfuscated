/- Reading edition
Enumerates the nonzero p-division points (mω1 + nω2)/p of a period lattice, proves they
are distinct modulo the lattice and exhaust it, then derives p-torsion structure.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

private lemma div_mem_lattice_iff (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private noncomputable def torsionPoint2 (L : PeriodPair) (p : ℕ) (x : ℤ × ℤ) : ℂ :=
  ((x.1 : ℂ) * L.ω₁ + x.2 * L.ω₂) / p

private def nonzeroResidues (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 (p : ℤ) ×ˢ Finset.Ico 0 (p : ℤ)).erase (0, 0)

private lemma eq_of_dvd_sub_Ico {p : ℕ} {a b : ℤ} (ha : a ∈ Finset.Ico 0 (p : ℤ))
    (hb : b ∈ Finset.Ico 0 (p : ℤ)) (h : (p : ℤ) ∣ a - b) : a = b := by
  simp only [Finset.mem_Ico] at ha hb
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  omega

private lemma torsionPoint_injOn {L : PeriodPair} {p : ℕ} (hp : p ≠ 0)
    {x y : ℤ × ℤ} (hx : x ∈ nonzeroResidues p) (hy : y ∈ nonzeroResidues p)
    (h : torsionPoint2 L p x - torsionPoint2 L p y ∈ L.lattice) : x = y := by
  simp only [nonzeroResidues, Finset.mem_erase, Finset.mem_product] at hx hy
  have e : torsionPoint2 L p x - torsionPoint2 L p y =
      (((x.1 - y.1 : ℤ) : ℂ) * L.ω₁ + ((x.2 - y.2 : ℤ) : ℂ) * L.ω₂) / p := by
    simp only [torsionPoint2]; push_cast; ring
  rw [e, div_mem_lattice_iff L hp] at h
  exact Prod.ext (eq_of_dvd_sub_Ico hx.2.1 hy.2.1 h.1) (eq_of_dvd_sub_Ico hx.2.2 hy.2.2 h.2)

private lemma mem_lattice_or_torsion (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) {z : ℂ}
    (hz : (p : ℂ) * z ∈ L.lattice) : z ∈ L.lattice ∨
      ∃ t ∈ (nonzeroResidues p).image (torsionPoint2 L p), z - t ∈ L.lattice := by
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.mp hz
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hpz : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  set x : ℤ × ℤ := (m % p, n % p) with hx
  have hmem : z - torsionPoint2 L p x ∈ L.lattice := by
    have hSplit5 : z - torsionPoint2 L p x =
        (((m - m % p : ℤ) : ℂ) * L.ω₁ + ((n - n % p : ℤ) : ℂ) * L.ω₂) / p := by
      rw [eq_div_iff hp', sub_mul, mul_comm z, ← e]
      simp only [torsionPoint2, hx]; push_cast; field_simp; ring
    rw [hSplit5, div_mem_lattice_iff L hp]
    exact ⟨⟨m / p, by rw [Int.emod_def]; ring⟩, ⟨n / p, by rw [Int.emod_def]; ring⟩⟩
  by_cases h0 : x = (0, 0)
  · left
    simpa [h0, torsionPoint2] using hmem
  · refine Or.inr ⟨_, Finset.mem_image_of_mem _ ?_, hmem⟩
    simp only [nonzeroResidues, Finset.mem_erase, Finset.mem_product, Finset.mem_Ico, hx]
    exact ⟨h0, ⟨Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩,
      Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩

theorem torsion_structure_of_uniformization : UniformizationToFullTorsionProduct := by
  classical
  intro hU hG hN hS W p hΔ hp hp3
  have := Fact.mk hp
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨φ, hPhiSpec, hPhiNonneg, hPhi3⟩ := hG W L hL
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨L', hL', hdisc⟩ := hS L p hp0
  have hDeltaEq11 : latticeDiscriminant2 L = W.Δ := by
    rw [latticeDiscriminant2, hL.1, hL.2]
    linear_combination (-1 / 1728 : ℂ) * W.c_relation
  set s₀ := (nonzeroResidues p).image (torsionPoint2 L p)
  have hZeroTerm : (0 : ℤ) ∈ Finset.Ico 0 (p : ℤ) := by simp [hp.pos]
  have hBlockEstimate2 : (nonzeroResidues p).card = p ^ 2 - 1 := by
    rw [nonzeroResidues, Finset.card_erase_of_mem (Finset.mem_product.mpr ⟨hZeroTerm, hZeroTerm⟩),
      Finset.card_product, Int.card_Ico, sq]
    simp
  have hcard : s₀.card = p ^ 2 - 1 := by
    rw [Finset.card_image_of_injOn fun x hx y hy h ↦
      torsionPoint_injOn (L := L) hp.ne_zero hx hy (by simp [h]), hBlockEstimate2]
  have hsub : L.lattice ≤ L'.lattice := fun z hz ↦
    (hL' z).mpr (by simpa using L.lattice.smul_mem (p : ℤ) hz)
  have hmem : ∀ t ∈ s₀, t ∈ L'.lattice ∧ t ∉ L.lattice := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨(hL' _).mpr (PeriodPair.mem_lattice.mpr ⟨x.1, x.2, ?_⟩), fun h ↦ ?_⟩
    · simp only [torsionPoint2]; field_simp
    · simp only [nonzeroResidues, Finset.mem_erase, Finset.mem_product] at hx
      rw [torsionPoint2, div_mem_lattice_iff L hp.ne_zero] at h
      exact hx.1 (Prod.ext (eq_of_dvd_sub_Ico hx.2.1 hZeroTerm (by simpa using h.1))
        (eq_of_dvd_sub_Ico hx.2.2 hZeroTerm (by simpa using h.2)))
  have hinj : ∀ t ∈ s₀, ∀ t' ∈ s₀, t - t' ∈ L.lattice → t = t' := by
    intro t ht t' ht' h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht'
    rw [torsionPoint_injOn hp.ne_zero hx hy h]
  have hcover : ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s₀, z - t ∈ L.lattice :=
    fun z hz ↦ mem_lattice_or_torsion L hp.ne_zero ((hL' z).mp hz)
  have heven : Even s₀.card :=
    hcard ▸ Nat.Odd.sub_odd ((hp.odd_of_ne_two (by omega)).pow) odd_one
  have hnorm := hN L L' s₀ hsub heven hmem hinj hcover
  change latticeDiscriminant2 L' * _ = latticeDiscriminant2 L ^ _ at hnorm
  rw [hdisc, hDeltaEq11, hcard, pow_succ] at hnorm
  have hAux : (p : ℂ) ^ 12 * (∏ t ∈ s₀, L.derivWeierstrassP t) ^ 4 = W.Δ ^ (p ^ 2 - 1) :=
    mul_right_cancel₀ hΔ (by linear_combination hnorm)
  have hPhiInj : Set.InjOn φ s₀ := fun t ht t' ht' h ↦
    hinj t ht t' ht' ((hPhiNonneg _).mp (by rw [map_sub, h, sub_self]))
  have hTwoCubicEq : ∀ t ∈ s₀, importedTwoCubic W ((φ t).xRep 0) = L.derivWeierstrassP t ^ 2 := by
    intro t ht
    rw [hPhi3 t (hmem t ht).2, L.derivWeierstrassP_sq t (hmem t ht).2, importedTwoCubic, hL.1, hL.2]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring
  refine ⟨s₀.image φ, fun T ↦ ?_, by rw [Finset.card_image_of_injOn hPhiInj, hcard], ?_⟩
  · rw [addOrderOf_eq_prime_iff, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, fun h ↦ (hmem t ht).2 ((hPhiNonneg t).mp h)⟩
      rw [← map_nsmul, hPhiNonneg, nsmul_eq_mul]
      exact (hL' t).mp (hmem t ht).1
    · rintro ⟨hT, hT0⟩
      obtain ⟨z, rfl⟩ := hPhiSpec T
      rw [← map_nsmul, hPhiNonneg, nsmul_eq_mul] at hT
      obtain hz | ⟨t, ht, hzt⟩ := hcover z ((hL' z).mpr hT)
      · exact absurd ((hPhiNonneg z).mpr hz) hT0
      · refine ⟨t, ht, ?_⟩
        rw [← sub_eq_zero, ← map_sub, hPhiNonneg]
        simpa using neg_mem hzt
  · rw [Finset.prod_image hPhiInj, Finset.prod_congr rfl fun t ht ↦ by rw [hTwoCubicEq t ht]]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow]
    exact hAux

end ArithmeticResults
