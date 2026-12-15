/- Reading edition
Shows that ℘ takes equal values at nonzero p-torsion points only for labels a=±b. Along
continuous lattice families, a value near ℘ at a0 eventually matches only the labels ±a0.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions
public import P.Consequences.W.WeierstrassPLatticeScaling
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults

open StatementData Filter Topology Complex
open scoped Classical

theorem div_mem_lattice_iff (L : PeriodPair) {p : ℕ} (hp : 0 < p) (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · intro h
    obtain ⟨M, N, hMN⟩ := PeriodPair.mem_lattice.1 h
    have h0 : ((M * p - m : ℤ) : ℝ) • L.ω₁ + ((N * p - n : ℤ) : ℝ) • L.ω₂ = 0 := by
      simp only [Complex.real_smul]
      push_cast
      rw [eq_div_iff hp'] at hMN
      linear_combination hMN
    have := LinearIndependent.pair_iff.1 L.indep _ _ h0
    have h1 : M * p - m = 0 := by exact_mod_cast this.1
    have h2 : N * p - n = 0 := by exact_mod_cast this.2
    exact ⟨⟨M, by linarith⟩, ⟨N, by linarith⟩⟩
  · rintro ⟨⟨m', rfl⟩, ⟨n', rfl⟩⟩
    refine PeriodPair.mem_lattice.2 ⟨m', n', ?_⟩
    push_cast
    field_simp

private lemma int_dvd_val_sub_iff {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) - y.val) ↔ x = y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, sub_eq_zero]

private lemma int_dvd_val_add_iff {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) + y.val) ↔ x = -y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg]

theorem torsionPoint_not_mem_lattice2 {p : ℕ} [Fact p.Prime] (L : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : torsionPeriodRepresentative L p a ∉ L.lattice := by
  intro h
  have hp := (Fact.out : p.Prime).pos
  have h' : (((a 0).val : ℤ) * L.ω₁ + ((a 1).val : ℤ) * L.ω₂) / p ∈ L.lattice := by
    simpa [torsionPeriodRepresentative] using h
  obtain ⟨h0, h1⟩ := (div_mem_lattice_iff L hp _ _).1 h'
  apply ha
  funext i
  fin_cases i
  · simpa using (int_dvd_val_sub_iff (a 0) 0).1 (by simpa using h0)
  · simpa using (int_dvd_val_sub_iff (a 1) 0).1 (by simpa using h1)

theorem weierstrassP_torsion_eq_iff_pm {p : ℕ} [Fact p.Prime] (L : PeriodPair)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : L.weierstrassP (torsionPeriodRepresentative L p a) = L.weierstrassP (torsionPeriodRepresentative L p b)) :
    a = b ∨ a = -b := by
  have hp := (Fact.out : p.Prime).pos
  rcases (weierstrassP_surjective_and_fibers L).2 _ (torsionPoint_not_mem_lattice2 L ha) _ (torsionPoint_not_mem_lattice2 L hb) h
    with h' | h'
  · have e : torsionPeriodRepresentative L p a - torsionPeriodRepresentative L p b =
        ((((a 0).val : ℤ) - (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) - (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [torsionPeriodRepresentative]; push_cast; ring
    rw [e, div_mem_lattice_iff L hp] at h'
    left
    funext i
    fin_cases i
    · exact (int_dvd_val_sub_iff _ _).1 h'.1
    · exact (int_dvd_val_sub_iff _ _).1 h'.2
  · have e : torsionPeriodRepresentative L p a + torsionPeriodRepresentative L p b =
        ((((a 0).val : ℤ) + (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) + (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [torsionPeriodRepresentative]; push_cast; ring
    rw [e, div_mem_lattice_iff L hp] at h'
    right
    funext i
    fin_cases i
    · exact (int_dvd_val_add_iff _ _).1 h'.1
    · exact (int_dvd_val_add_iff _ _).1 h'.2

private lemma exists_periodPair_tau_one {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : PeriodPair, L.ω₁ = τ ∧ L.ω₂ = 1 := by
  refine ⟨⟨τ, 1, LinearIndependent.pair_iff.2 fun s t hst ↦ ?_⟩, rfl, rfl⟩
  simp only [Complex.real_smul, mul_one] at hst
  have hMapAux4 := congrArg Complex.im hst
  have hTailBound := congrArg Complex.re hst
  simp at hMapAux4 hTailBound
  rcases hMapAux4 with hs | hs
  · subst hs; simp at hTailBound; exact ⟨rfl, hTailBound⟩
  · linarith

private lemma continuousAt_weierstrassP_torsion (hDVAux : WeierstrassPTorsionContinuity) {p : ℕ} [Fact p.Prime]
    {τ μ : ℂ → ℂ} (HasCompatibleGaloisLift : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (hMapAux4 : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (HasCompatibleGaloisLift t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (HasCompatibleGaloisLift t).ω₂ =
        2 * Real.pi / μ t)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ContinuousAt (fun t ↦ (HasCompatibleGaloisLift t).weierstrassP (torsionPeriodRepresentative (HasCompatibleGaloisLift t) p a)) 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hN : ∀ w : ℂ, ∃ N : PeriodPair, 0 < w.im → N.ω₁ = w ∧ N.ω₂ = 1 := by
    intro w
    by_cases hw : 0 < w.im
    · obtain ⟨N, h1, h2⟩ := exists_periodPair_tau_one hw
      exact ⟨N, fun _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨N, -, -⟩ := exists_periodPair_tau_one (τ := Complex.I) (by simp)
      exact ⟨N, fun h ↦ absurd h hw⟩
  choose N hN using hN
  set b₀ : ℤ := ((a 0).val : ℤ)
  set b₁ : ℤ := ((a 1).val : ℤ)
  have hNBound : ∀ᶠ w in 𝓝 (τ 0), (N w).ω₁ = w ∧ (N w).ω₂ = 1 :=
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hMapAux4)).mono fun w hw ↦ hN w hw
  have hnot : ((b₀ : ℂ) * τ 0 + b₁) / p ∉ (N (τ 0)).lattice := by
    have := torsionPoint_not_mem_lattice2 (N (τ 0)) ha
    rw [torsionPeriodRepresentative, (hN _ hMapAux4).1, (hN _ hMapAux4).2, mul_one] at this
    simpa [b₀, b₁] using this
  have hc := hDVAux b₀ b₁ p (τ 0) N hMapAux4 hp hNBound hnot
  have hcomp : ContinuousAt (fun t ↦ (N (τ t)).weierstrassP ((b₀ * τ t + b₁) / p)) 0 :=
    ContinuousAt.comp (g := fun w ↦ (N w).weierstrassP ((b₀ * w + b₁) / p)) hc hτ
  have hfac : ContinuousAt (fun t ↦ (μ t / (2 * Real.pi)) ^ 2) 0 :=
    (hμ.div_const _).pow 2
  refine (hfac.mul hcomp).congr ?_
  have hEventuallyImPos2 : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im :=
    (Complex.continuous_im.continuousAt.comp hτ).eventually (lt_mem_nhds hMapAux4)
  filter_upwards [hL, hEventuallyImPos2, hμ.eventually_ne hμ0] with t hl ht hμt
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this)
  have hcNeZero : (2 * Real.pi / μ t : ℂ) ≠ 0 := div_ne_zero hpi hμt
  have hrel : ∀ w, w ∈ (HasCompatibleGaloisLift t).lattice ↔ ∃ v ∈ (N (τ t)).lattice, w = 2 * Real.pi / μ t * v := by
    intro w
    simp only [PeriodPair.mem_lattice, hl.1, hl.2, (hN _ ht).1, (hN _ ht).2]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨m * τ t + n * 1, ⟨m, n, rfl⟩, by ring⟩
    · rintro ⟨v, ⟨m, n, rfl⟩, rfl⟩
      exact ⟨m, n, by ring⟩
  have hd : torsionPeriodRepresentative (HasCompatibleGaloisLift t) p a = 2 * Real.pi / μ t * ((b₀ * τ t + b₁) / p) := by
    simp only [torsionPeriodRepresentative, hl.1, hl.2, b₀, b₁]
    push_cast
    ring
  show (μ t / (2 * Real.pi)) ^ 2 * _ = _
  rw [hd, weierstrassP_scale3 (N (τ t)) (HasCompatibleGaloisLift t) _ hcNeZero hrel]
  congr 1
  field_simp

theorem eventually_torsion_label_unique (hDVAux : WeierstrassPTorsionContinuity) {p : ℕ} [Fact p.Prime]
    {τ μ g : ℂ → ℂ} (HasCompatibleGaloisLift : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (hMapAux4 : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (HasCompatibleGaloisLift t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (HasCompatibleGaloisLift t).ω₂ =
        2 * Real.pi / μ t)
    (hg : ContinuousAt g 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h0 : g 0 = (HasCompatibleGaloisLift 0).weierstrassP (torsionPeriodRepresentative (HasCompatibleGaloisLift 0) p a₀)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a : Fin 2 → ZMod p, a ≠ 0 →
      g t = (HasCompatibleGaloisLift t).weierstrassP (torsionPeriodRepresentative (HasCompatibleGaloisLift t) p a) →
          a = a₀ ∨ a = -a₀ := by
  have hRealization : ∀ a : Fin 2 → ZMod p, ∀ᶠ t in 𝓝 (0 : ℂ), a ≠ 0 →
      g t = (HasCompatibleGaloisLift t).weierstrassP (torsionPeriodRepresentative (HasCompatibleGaloisLift t) p a) →
          a = a₀ ∨ a = -a₀ := by
    intro a
    by_cases hGood : a = 0 ∨ a = a₀ ∨ a = -a₀
    · refine Eventually.of_forall fun t ha _ ↦ ?_
      rcases hGood with h | h | h
      · exact absurd h ha
      · exact Or.inl h
      · exact Or.inr h
    · push_neg at hGood
      obtain ⟨ha, hA7, haAux6⟩ := hGood
      have hc : ContinuousAt (fun t ↦ g t - (HasCompatibleGaloisLift t).weierstrassP (torsionPeriodRepresentative
          (HasCompatibleGaloisLift t) p a)) 0 :=
        hg.sub (continuousAt_weierstrassP_torsion hDVAux HasCompatibleGaloisLift hτ hμ hMapAux4 hμ0 hL ha)
      have hNonzero : g 0 - (HasCompatibleGaloisLift 0).weierstrassP (torsionPeriodRepresentative
          (HasCompatibleGaloisLift 0) p a) ≠ 0 := by
        rw [h0, sub_ne_zero]
        intro h
        rcases weierstrassP_torsion_eq_iff_pm (HasCompatibleGaloisLift 0) ha ha₀ h.symm with h' | h'
        · exact hA7 h'
        · exact haAux6 h'
      filter_upwards [hc.eventually_ne hNonzero] with t ht _ hgt
      exact absurd (sub_eq_zero.2 hgt) ht
  filter_upwards [Filter.eventually_all.2 hRealization] with t ht a ha hga
  exact ht a ha hga

end ArithmeticResults
