/- Reading edition
Defines ratios of admissible indices, excludes witnesses below their infimum and derives a
contradiction from competing polynomial counting bounds.
-/

import P.Hyperbolicity.H.HyperbolicProofDependencyChain
import P.Hyperbolicity.S.SectionRatioInfimumAndLocalDiscBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 Filter Topology

namespace ArithmeticCore.Hyperbolic2.Log2

namespace AdmissibleRatios

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def admissibleRatios {N : ℕ} (W : ℕ) (x : Fin N → K) (ξ : Fin n → K) : Set ℝ :=
  {q | ∃ (m j : ℕ) (s : K), 0 < m ∧ s ≠ 0 ∧ CoordinateDomination k x ξ (W * m) j s ∧ q = j / m}

theorem one_le_admissible_ratio {N W : ℕ} {x : Fin N → K} {ξ : Fin n → K}
    (hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ CoordinateDomination k x ξ (W * m) j s) {q : ℝ}
    (hq : q ∈ admissibleRatios k W x ξ) : 1 ≤ q := by
  obtain ⟨m, j, s, hm, hs, hSpec66, rfl⟩ := hq
  have hMLeJ : m ≤ j := not_lt.1 fun h => hno m j s h hs hSpec66
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm', one_mul]
  exact_mod_cast hMLeJ

theorem no_witness_below_ratio_infimum {N W : ℕ} {x : Fin N → K} {ξ : Fin n → K} {m j : ℕ} {s : K} (hm : 0 < m)
    (hj : (j : ℝ) < m * sInf (admissibleRatios k W x ξ)) (hs : s ≠ 0) :
    ¬ CoordinateDomination k x ξ (W * m) j s := by
  intro hSpec66
  have hbdd : BddBelow (admissibleRatios k W x ξ) := ⟨0, fun q hq => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    positivity⟩
  have hle := csInf_le hbdd (⟨m, j, s, hm, hs, hSpec66, rfl⟩ : (j : ℝ) / m ∈ admissibleRatios k W x ξ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  linarith [mul_comm (sInf (admissibleRatios k W x ξ)) (m : ℝ)]

theorem incompatible_counting_bounds {a τ : ℝ} {n m E r C' : ℕ} (hn : 0 < n) (ha : 1 ≤ a) (hTauPos2 : 0 < τ) (hτ1 : τ ≤ 1)
    (hTauAux6 : (E + 2 : ℝ) ≤ m * τ) (hr : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤ r)
    (hRLe24 : r ≤ C' * (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) *
      (⌈(m : ℝ) * (a + τ)⌉₊ + E + 1) ^ (n - 1)) :
    False := by
  obtain ⟨-, hi, hj1, -⟩ := SectionRatios.ceil_window_bounds (E := E) ha hTauPos2 hτ1 hTauAux6
  have hm0 : (0 : ℝ) < m := by
    by_contra h0
    have : (m : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg m)
    rw [this, zero_mul] at hTauAux6
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  have h1 : (r : ℝ) ≤ (C' : ℝ) * ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) *
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast hRLe24
  have h2 : (r : ℝ) ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) :=
    h1.trans (by gcongr)
  have hmn : (m : ℝ) ^ n = m * m ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hTauPos : 0 < τ * (m : ℝ) ^ n := by positivity
  have key : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤
      2 * C' * (a + 2) ^ (n - 1) * τ * (m : ℝ) ^ n :=
    calc _ ≤ (r : ℝ) := hr
      _ ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) := h2
      _ = _ := by rw [mul_pow, hmn]; ring
  nlinarith

end AdmissibleRatios

open AdmissibleRatios SectionRatios in
theorem ratio_infimum_counting_step : TerminalCompanion := by
  intro hSC hMLe hPBound hKSpec hAAux hScoreEq k K _ _ _ _ n Y C ω ε ξ D l ζ h hn hNondeg hN hh hbound
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, Δ, Z, u, hTSpec, hTBound⟩ := hKSpec k K n Y C ω ε ξ D l ζ h hNondeg hN hh
  obtain ⟨W, hW⟩ : ∃ W : ℕ, (n + 1) * (C.k + 1) + 1 = W := ⟨_, rfl⟩
  rw [hW]
  by_contra hnot
  have hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ CoordinateDomination k Y.x ξ (W * m) j s :=
    fun m j s hjm hs hSpec66 => hnot ⟨m, j, s, hjm, hs, hSpec66⟩
  obtain ⟨hex, C', hC'⟩ := hSC k K n Y ξ hn hN.1
  have hNonempty : (admissibleRatios k W Y.x ξ).Nonempty := by
    obtain ⟨j, s, hs, hSpec66⟩ := hex (W * 1)
    exact ⟨_, 1, j, s, one_pos, hs, hSpec66, rfl⟩
  set a := sInf (admissibleRatios k W Y.x ξ)
  have hOneLeA : 1 ≤ a := le_csInf hNonempty fun q hq => one_le_admissible_ratio hno hq
  have hExistsPoly : ∀ δ' > a - 1, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ p ∈ Z.periodPoints2, MvPolynomial.eval p.1 g ≠ 0 → C.LowerBoundCondition δ' (Z.ratio_const_of_sq_eq u.num 1 p) := by
    intro δ' hDelta
    obtain ⟨q, ⟨m, j, s, hm, hs, hSpec66, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt hNonempty (show a < 1 + δ' by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hj : (j : ℝ) ≤ (1 + δ') * m := by
      rw [div_lt_iff₀ hm'] at hq
      exact hq.le
    exact hAAux k K n Y C ξ t Δ Z u m j s δ' hNondeg.1 hTSpec hm hj hs (hW ▸ hSpec66)
  have hderiv : ∀ p ∈ Z.periodPoints2, ∃ D, ∀ᶠ x in 𝓝 (Z.ratio_const_of_sq_eq u.num 1 p), C.hasTangentGrowthBound x D :=
    fun p hp => hbound _ (u.basis p hp).1 (hTBound p hp)
  obtain ⟨w, A, hw, hwBound⟩ := hPBound Y.M n C Z u (a - 1) hn (by linarith) hderiv hExistsPoly
  have hWeightBound : ∀ p ∈ Z.periodPoints2, w p ≤ A + a * Real.log (1 + normSq2 p.1) -
      (W : ℝ) * Real.log (normSq2 (Z.ratio_const_of_sq_eq u.num 1 p)) := fun p hp => by
    have hp' := hwBound p hp
    rwa [show 1 + (a - 1) = a by ring, hW] at hp'
  have hCoeffNonneg : (0 : ℝ) ≤ 2 * C' * (a + 2) ^ (n - 1) + 1 := by positivity
  obtain ⟨τ, ⟨hTauPos2, hτ1⟩, E, hEBound⟩ := hMLe n Y.M 1 W Z u.num w a A hn (by linarith)
    u.num_zero hw hWeightBound (2 * C' * (a + 2) ^ (n - 1) + 1).toNNReal
  obtain ⟨m, ⟨r, S, hr, hS, hmProp⟩, hmN⟩ :=
    (hEBound.and (eventually_ge_atTop ⌈((E : ℝ) + 2) / τ⌉₊)).exists
  have hTauAux6 : ((E : ℝ) + 2) ≤ m * τ := by
    have hCeil := Nat.ceil_le.1 hmN
    rwa [div_le_iff₀ hTauPos2] at hCeil
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at hTauAux6
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  obtain ⟨s, hsSpec, hsBound⟩ := hScoreEq k K n Y.M Y.x C ξ t Δ Z u (W * m)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E) r S hTSpec hS hmProp
  obtain ⟨hle, -, -, hj0⟩ := ceil_window_bounds hOneLeA hTauPos2 hτ1 hTauAux6
  have hTZero : ∀ t', CoordinateDomination k Y.x ξ (W * m) (⌈(m : ℝ) * a⌉₊ - 1) t' → t' = 0 := by
    intro t' ht'
    by_contra hPos12
    exact no_witness_below_ratio_infimum (k := k) (W := W) (x := Y.x) (ξ := ξ) hm0 hj0 hPos12 ht'
  have hRLe24 := hC' (W * m) (⌈(m : ℝ) * a⌉₊ - 1)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) r s hTZero hsSpec
    (by rw [Nat.add_sub_of_le hle]; exact hsBound)
  rw [Nat.add_sub_of_le hle] at hRLe24
  rw [Real.coe_toNNReal _ hCoeffNonneg] at hr
  exact incompatible_counting_bounds hn hOneLeA hTauPos2 hτ1 hTauAux6 hr hRLe24

end ArithmeticCore.Hyperbolic2.Log2
