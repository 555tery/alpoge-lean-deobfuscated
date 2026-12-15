/- Reading edition
Uses the infimum of admissible section ratios and ceiling estimates to combine period
weights, section bounds, and matrix descent into a valuative consequence of local disc
bounds.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 Filter Topology

namespace ArithmeticCore.Hyperbolic2

namespace SectionRatios

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def admissibleRatios {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) : Set ℝ :=
  {q | ∃ (m j : ℕ) (s : K), 0 < m ∧ s ≠ 0 ∧ CoordinateDomination k x ξ ((n + 2) * m) j s ∧ q = j / m}

theorem one_le_admissible_ratio {N : ℕ} {x : Fin N → K} {ξ : Fin n → K}
    (hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ CoordinateDomination k x ξ ((n + 2) * m) j s) {q : ℝ}
    (hq : q ∈ admissibleRatios k x ξ) : 1 ≤ q := by
  obtain ⟨m, j, s, hm, hs, hSpec66, rfl⟩ := hq
  have hMLeJ : m ≤ j := not_lt.1 fun h => hno m j s h hs hSpec66
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm', one_mul]
  exact_mod_cast hMLeJ

theorem no_witness_below_ratio_infimum {N : ℕ} {x : Fin N → K} {ξ : Fin n → K} {m j : ℕ} {s : K} (hm : 0 < m)
    (hj : (j : ℝ) < m * sInf (admissibleRatios k x ξ)) (hs : s ≠ 0) :
    ¬ CoordinateDomination k x ξ ((n + 2) * m) j s := by
  intro hSpec66
  have hbdd : BddBelow (admissibleRatios k x ξ) := ⟨0, fun q hq => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    positivity⟩
  have hle := csInf_le hbdd (⟨m, j, s, hm, hs, hSpec66, rfl⟩ : (j : ℝ) / m ∈ admissibleRatios k x ξ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  linarith [mul_comm (sInf (admissibleRatios k x ξ)) (m : ℝ)]

theorem ceil_window_bounds {a τ : ℝ} {m E : ℕ} (ha : 1 ≤ a) (hTauPos2 : 0 < τ) (hτ1 : τ ≤ 1)
    (hm : (E + 2 : ℝ) ≤ m * τ) :
    ⌈(m : ℝ) * a⌉₊ - 1 ≤ ⌈(m : ℝ) * (a + τ)⌉₊ + E ∧
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) ≤ 2 * m * τ ∧
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ≤ m * (a + 2) ∧
      ((⌈(m : ℝ) * a⌉₊ - 1 : ℕ) : ℝ) < m * a := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hTauAux6 : (m : ℝ) * τ ≤ m := mul_le_of_le_one_right hm0 hτ1
  have hpos : 0 < (m : ℝ) * a := by nlinarith
  have hc1 : 1 ≤ ⌈(m : ℝ) * a⌉₊ := Nat.ceil_pos.2 hpos
  have hmono : ⌈(m : ℝ) * a⌉₊ ≤ ⌈(m : ℝ) * (a + τ)⌉₊ := Nat.ceil_mono (by nlinarith)
  have hle : ⌈(m : ℝ) * a⌉₊ - 1 ≤ ⌈(m : ℝ) * (a + τ)⌉₊ + E := by omega
  have h1 : (m : ℝ) * a ≤ ⌈(m : ℝ) * a⌉₊ := Nat.le_ceil _
  have h2 : (⌈(m : ℝ) * (a + τ)⌉₊ : ℝ) < m * (a + τ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (⌈(m : ℝ) * a⌉₊ : ℝ) < m * a + 1 := Nat.ceil_lt_add_one hpos.le
  have hExp : (m : ℝ) * (a + τ) = m * a + m * τ := by ring
  refine ⟨hle, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hle, Nat.cast_sub hc1]
    push_cast
    linarith
  · push_cast
    linarith
  · rw [Nat.cast_sub hc1]
    push_cast
    linarith

end SectionRatios

open SectionRatios in
theorem valuative_forms_of_local_disc_bounds : ValuativeFormsOfLocalDiscBoundsStep := by
  intro hNoCurve hG4 hSC hKSpec3 hAAux6 hScoreEq hPBound2 hMLe4 k K _ _ _ _ n Y C h hn hStepError hcone hh hbound
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨ξ, D, l, ζ, hN⟩ := hNoCurve k K n Y hStepError
  obtain ⟨t, Δ, Z, u, hExistsX, hPoint4⟩ := hKSpec3 k K n Y C ξ D l ζ h hcone hN hh
  by_contra hnot
  have hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ CoordinateDomination k Y.x ξ ((n + 2) * m) j s :=
    fun m j s hjm hs hSpec66 => hnot (hG4 k K n Y ξ D l ζ hN m j s hjm hs hSpec66)
  obtain ⟨hex, C', hC'⟩ := hSC k K n Y ξ hn hN.1
  have hNonzero : (admissibleRatios k Y.x ξ).Nonempty := by
    obtain ⟨j, s, hs, hSpec66⟩ := hex ((n + 2) * 1)
    exact ⟨_, 1, j, s, one_pos, hs, hSpec66, rfl⟩
  set a := sInf (admissibleRatios k Y.x ξ)
  have hOneLeA : 1 ≤ a := le_csInf hNonzero fun q hq => one_le_admissible_ratio hno hq
  have hExistsPoly : ∀ δ' > a - 1, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ p ∈ Z.periodPoints2, MvPolynomial.eval p.1 g ≠ 0 → C.LowerBoundCondition δ' (u.trivialAbelianVariety p) := by
    intro δ' hDelta
    obtain ⟨q, ⟨m, j, s, hm, hs, hSpec66, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt hNonzero (show a < 1 + δ' by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hj : (j : ℝ) ≤ (1 + δ') * m := by
      rw [div_lt_iff₀ hm'] at hq
      exact hq.le
    exact hAAux6 k K n Y C ξ t Δ Z u m j s δ' hcone hExistsX hm hj hs hSpec66
  have hderiv : ∀ p ∈ Z.periodPoints2, ∃ D, ∀ᶠ x in 𝓝 (u.trivialAbelianVariety p), C.hasTangentGrowthBound x D :=
    fun p hp => hbound _ (u.frame p hp).1 (hPoint4 p hp)
  obtain ⟨w, A, hw, hwBound⟩ := hPBound2 Y.M n C Z u (a - 1) hn (by linarith) hderiv hExistsPoly
  have hWeightBound : ∀ p ∈ Z.periodPoints2, w p ≤ A + a * Real.log (1 + normSq2 p.1) -
      ((n + 2 : ℕ) : ℝ) * Real.log (normSq2 (Z.ratio_const_of_sq_eq (u.num 0) u.e p)) := fun p hp => by
    have hp' := hwBound p hp
    rwa [show 1 + (a - 1) = a by ring] at hp'
  have hCoeffNonneg : (0 : ℝ) ≤ 2 * C' * (a + 2) ^ (n - 1) + 1 := by positivity
  obtain ⟨τ, ⟨hTauPos2, hτ1⟩, E, hRealization⟩ := hMLe4 n Y.M u.e (n + 2) Z (u.num 0) w a A hn (by linarith)
    u.num_zero hw hWeightBound (2 * C' * (a + 2) ^ (n - 1) + 1).toNNReal
  obtain ⟨m, ⟨r, S, hr, hS, hmProp⟩, hmN⟩ :=
    (hRealization.and (eventually_ge_atTop ⌈((E : ℝ) + 2) / τ⌉₊)).exists
  have hTauAux6 : ((E : ℝ) + 2) ≤ m * τ := by
    have hCeil := Nat.ceil_le.1 hmN
    rwa [div_le_iff₀ hTauPos2] at hCeil
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at hTauAux6
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  obtain ⟨s, hBasisIndep, hBasisSpec3⟩ := hScoreEq k K n Y.M Y.x C ξ t Δ Z u ((n + 2) * m)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E) r S hExistsX hS hmProp
  obtain ⟨hle, hi, hj1, hj0⟩ := ceil_window_bounds hOneLeA hTauPos2 hτ1 hTauAux6
  have hZeroTerm : ∀ t', CoordinateDomination k Y.x ξ ((n + 2) * m) (⌈(m : ℝ) * a⌉₊ - 1) t' → t' = 0 := by
    intro t' ht'
    by_contra hPos12
    exact no_witness_below_ratio_infimum hm0 hj0 hPos12 ht'
  have hCount := hC' ((n + 2) * m) (⌈(m : ℝ) * a⌉₊ - 1)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) r s hZeroTerm hBasisIndep
    (by rw [Nat.add_sub_of_le hle]; exact hBasisSpec3)
  rw [Nat.add_sub_of_le hle] at hCount
  have h1 : (r : ℝ) ≤ (C' : ℝ) * ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) *
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast hCount
  have h2 : (r : ℝ) ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) :=
    h1.trans (by gcongr)
  have hmn : (m : ℝ) ^ n = m * m ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [Real.coe_toNNReal _ hCoeffNonneg] at hr
  have hTauPos : 0 < τ * (m : ℝ) ^ n := by positivity
  have key : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤
      2 * C' * (a + 2) ^ (n - 1) * τ * (m : ℝ) ^ n :=
    calc _ ≤ (r : ℝ) := hr
      _ ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) := h2
      _ = _ := by rw [mul_pow, hmn]; ring
  nlinarith

end ArithmeticCore.Hyperbolic2
