/- Reading edition
Uses odd lattice index to control half-period membership and combines lattice product
identities to derive a discriminant identity.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

private lemma two_mul_mem_lattice {L : PeriodPair} {x : ℂ} (hx : x ∈ L.lattice) :
    2 * x ∈ L.lattice := by
  simpa [two_mul] using add_mem hx hx

private lemma mem_of_double_mem_of_odd_index (hErrorCard : LatticeIndexAnnihilation) {L L' : PeriodPair} {s : Finset ℂ}
    (hComponents : NonzeroLatticeCosetRepresentatives L L' s) (heven : Even s.card) {x : ℂ} (hx : x ∈ L'.lattice)
    (hXSqBound : 2 * x ∈ L.lattice) : x ∈ L.lattice := by
  obtain ⟨k, hk⟩ := heven
  have hmul := hErrorCard L L' s hComponents x hx
  have hsub := sub_mem hmul (Submodule.smul_mem L.lattice (k : ℤ) hXSqBound)
  convert hsub using 1
  rw [hk, zsmul_eq_mul]
  push_cast
  ring

private lemma half_period_sum_not_mem_lattice (L : PeriodPair) :
    L.ω₁ / 2 + L.ω₂ / 2 ∉ L.lattice := by
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)
  rwa [show ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ = L.ω₁ / 2 + L.ω₂ / 2 by
    push_cast; ring] at h

theorem discriminant_identity_of_products : ProductsToDiscriminantIdentity := by
  intro hErrorCard hEvenEstimate hFiltration4 L L' s hle heven hs hinj hcov
  have hComponents : NonzeroLatticeCosetRepresentatives L L' s := ⟨hle, hs, hinj, hcov⟩
  set a := L.ω₁ / 2
  set b := L.ω₂ / 2
  have hArith2 : 2 * a ∈ L.lattice := by simpa [a, mul_div_cancel₀] using L.ω₁_mem_lattice
  have h2b : 2 * b ∈ L.lattice := by simpa [b, mul_div_cancel₀] using L.ω₂_mem_lattice
  have ha : a ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hb : b ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hab : a + b ∉ L.lattice := half_period_sum_not_mem_lattice L
  have hDoubleAux : 2 * (a + b) ∈ L.lattice := by rw [mul_add]; exact add_mem hArith2 h2b
  have hnot : ∀ c, 2 * c ∈ L.lattice → c ∉ L.lattice → c ∉ L'.lattice := fun c hTwoPow3 hc hc' ↦
    hc (mem_of_double_mem_of_odd_index hErrorCard hComponents heven hc' hTwoPow3)
  set z := L'.ω₁ / 4
  have hz : 2 * z ∉ L'.lattice := by
    rw [show 2 * z = L'.ω₁ / 2 by ring]
    exact L'.ω₁_div_two_notMem_lattice
  have hInput5 : ∀ c, 2 * c ∈ L'.lattice → z + c ∉ L'.lattice := fun c hc h ↦ hz (by
    convert sub_mem (two_mul_mem_lattice h) hc using 1
    ring)
  have hzt : ∀ t ∈ s, 2 * (z + t) ∉ L.lattice := fun t ht h ↦ hz (by
    convert sub_mem (hle h) (two_mul_mem_lattice (hs t ht).1) using 1
    ring)
  have hT := fun c hc ↦ hEvenEstimate L L' s hComponents heven (z + c) (hInput5 c hc)
  have h0 := hEvenEstimate L L' s hComponents heven z (by simpa using hInput5 0 (by simp))
  have hProdBound := congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 (hT a (hle hArith2)))
    (hT b (hle h2b))) (hT (a + b) (hle hDoubleAux))
  have hPointwise : ∀ t ∈ s, L.derivWeierstrassP (z + t) * L.derivWeierstrassP (z + a + t) *
      L.derivWeierstrassP (z + b + t) * L.derivWeierstrassP (z + (a + b) + t) =
        latticeDiscriminant2 L := fun t ht ↦ by
    rw [add_right_comm z a, add_right_comm z b, add_right_comm z (a + b)]
    exact hFiltration4 L a b hArith2 h2b ha hb hab (z + t) (hzt t ht)
  have hL := hFiltration4 L a b hArith2 h2b ha hb hab z (fun h ↦ hz (hle h))
  have hL' := hFiltration4 L' a b (hle hArith2) (hle h2b) (hnot a hArith2 ha) (hnot b h2b hb)
    (hnot (a + b) hDoubleAux hab) z hz
  change latticeDiscriminant2 L' * _ = latticeDiscriminant2 L ^ _
  rw [← hL', pow_succ (latticeDiscriminant2 L) s.card,
    ← Finset.prod_const (b := latticeDiscriminant2 L), ← Finset.prod_congr rfl hPointwise, ← hL]
  simp only [Finset.prod_mul_distrib]
  linear_combination -hProdBound

end ArithmeticResults
