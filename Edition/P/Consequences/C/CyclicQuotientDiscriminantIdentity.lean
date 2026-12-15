/- Reading edition
Uses complex uniformization and a lattice discriminant product to relate the discriminant
of a cyclic quotient to the original discriminant and cubic values at torsion points.
-/

module
public import P.Consequences.C.CyclicQuotientTorsionHeightInputs

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve PeriodPair Filter Topology

private lemma exists_basis_adjoin_torsion (α β t : ℂ) (hind : LinearIndependent ℝ ![α, β]) (p a b : ℤ)
    (hp : p ≠ 0) (hPoint4 : (p : ℂ) * t = a * α + b * β) (hb : IsCoprime b p) :
    ∃ γ : ℂ, LinearIndependent ℝ ![α, γ] ∧ ∀ z : ℂ,
      (∃ m n : ℤ, (m : ℂ) * α + n * γ = z) ↔
        ∃ j m n : ℤ, (m : ℂ) * α + n * β = z - j * t := by
  obtain ⟨u, v, huv⟩ := hb
  have huv' : (u : ℂ) * b + v * p = 1 := by exact_mod_cast huv
  refine ⟨u * t + v * β, ?_, fun z => ⟨?_, ?_⟩⟩
  · rw [LinearIndependent.pair_iff] at hind ⊢
    intro s r hsr
    simp only [Complex.real_smul] at hsr
    have h2 : (((p * s + r * u * a : ℝ)) : ℂ) * α + ((r : ℝ) : ℂ) * β = 0 := by
      have : (p : ℂ) * ((s : ℂ) * α + (r : ℂ) * (u * t + v * β)) = 0 := by rw [hsr, mul_zero]
      push_cast
      linear_combination this + (-(r : ℂ) * u) * hPoint4 + (-(r : ℂ) * β) * huv'
    have h3 := hind _ _ (by simpa only [Complex.real_smul] using h2)
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    obtain ⟨h4, h5⟩ := h3
    subst h5
    refine ⟨?_, rfl⟩
    simpa [hp'] using h4
  · rintro ⟨m, n, h⟩
    exact ⟨n * u, m, n * v, by push_cast; linear_combination h⟩
  · rintro ⟨j, m, n, h⟩
    refine ⟨m - n * u * a + j * a * v, n * p + j * b, ?_⟩
    push_cast
    linear_combination h + (n * u - j * v) * hPoint4 + (j * t + n * β) * huv'

private lemma exists_period_pair_adjoin_torsion (Λ : PeriodPair) (t : ℂ) (p : ℕ) (hp : p.Prime)
    (hPoint4 : (p : ℂ) * t ∈ Λ.lattice) (ht : t ∉ Λ.lattice) :
    ∃ Λ' : PeriodPair, ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp hPoint4
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have hCp : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hPoint3 : ((p : ℤ) : ℂ) * t = a * Λ.ω₁ + b * Λ.ω₂ := by push_cast; exact hab.symm
  by_cases hb : (p : ℤ) ∣ b
  · have ha : ¬ (p : ℤ) ∣ a := by
      rintro ⟨a', rfl⟩
      obtain ⟨b', rfl⟩ := hb
      apply ht
      refine mem_lattice.mpr ⟨a', b', ?_⟩
      apply mul_left_cancel₀ hCp
      push_cast at hab ⊢
      linear_combination hab
    have hcop : IsCoprime a (p : ℤ) := ((hirr.coprime_iff_not_dvd).mpr ha).symm
    obtain ⟨γ, hind, hγ⟩ := exists_basis_adjoin_torsion Λ.ω₂ Λ.ω₁ t
      (LinearIndependent.pair_symm_iff.mp Λ.indep) p b a hp0 (by rw [hPoint3]; ring) hcop
    refine ⟨⟨γ, Λ.ω₂, LinearIndependent.pair_symm_iff.mp hind⟩, fun z => ?_⟩
    rw [mem_lattice]
    simp only [mem_lattice]
    constructor
    · rintro ⟨m, n, h⟩
      obtain ⟨j, m', n', h'⟩ := (hγ z).mp ⟨n, m, by rw [← h]; ring⟩
      exact ⟨j, n', m', by rw [← h']; ring⟩
    · rintro ⟨j, m, n, h⟩
      obtain ⟨m', n', h'⟩ := (hγ z).mpr ⟨j, n, m, by rw [← h]; ring⟩
      exact ⟨n', m', by rw [← h']; ring⟩
  · have hcop : IsCoprime b (p : ℤ) := ((hirr.coprime_iff_not_dvd).mpr hb).symm
    obtain ⟨γ, hind, hγ⟩ := exists_basis_adjoin_torsion Λ.ω₁ Λ.ω₂ t Λ.indep p a b hp0 hPoint3 hcop
    refine ⟨⟨Λ.ω₁, γ, hind⟩, fun z => ?_⟩
    rw [mem_lattice]
    simp only [mem_lattice]
    exact hγ z

private lemma sumInvPow_four_six_eq (Λ : PeriodPair) (z : ℂ) (hz : z ∉ Λ.lattice)
    (hd : Λ.derivWeierstrassP z ≠ 0) :
    Λ.sumInvPow z 4 = Λ.weierstrassP z ^ 2 - Λ.g₂ / 12 ∧
      Λ.sumInvPow z 6 =
        Λ.weierstrassP z ^ 3 - 3 * Λ.g₂ / 20 * Λ.weierstrassP z - Λ.g₃ / 10 := by
  set P := Λ.weierstrassP with hPEq
  set D := Λ.derivWeierstrassP with hDDef
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hP : ∀ w ∉ Λ.lattice, HasDerivAt P (D w) w := fun w hw => by
    have := (Λ.differentiableOn_weierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    rwa [Λ.deriv_weierstrassP] at this
  have hD : ∀ w ∉ Λ.lattice, HasDerivAt D (deriv D w) w := fun w hw =>
    (Λ.differentiableOn_derivWeierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
  have hU : IsOpen ((Λ.lattice : Set ℂ)ᶜ ∩ D ⁻¹' {0}ᶜ) :=
    Λ.differentiableOn_derivWeierstrassP.continuousOn.isOpen_inter_preimage hopen
      isClosed_singleton.isOpen_compl
  have hA : ∀ w, w ∉ Λ.lattice → D w ≠ 0 → deriv D w = 6 * P w ^ 2 - Λ.g₂ / 2 := by
    intro w hw hdAux
    have h1 : HasDerivAt (fun y => D y ^ 2 - (4 * P y ^ 3 - Λ.g₂ * P y - Λ.g₃))
        (2 * D w * deriv D w - (4 * (3 * P w ^ 2 * D w) - Λ.g₂ * D w)) w := by
      refine (((hD w hw).pow 2).sub
        (((((hP w hw).pow 3).const_mul 4).sub ((hP w hw).const_mul Λ.g₂)).sub_const
          Λ.g₃)).congr_deriv ?_
      push_cast
      ring
    have h0 : HasDerivAt (fun y => D y ^ 2 - (4 * P y ^ 3 - Λ.g₂ * P y - Λ.g₃)) 0 w := by
      apply (hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hw] with y hy
      rw [Λ.derivWeierstrassP_sq y hy, sub_self]
    have h2 := h1.unique h0
    have h3 : D w * (2 * deriv D w - 12 * P w ^ 2 + Λ.g₂) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hdAux
    · linear_combination h / 2
  have hB : ∀ w, w ∉ Λ.lattice → D w ≠ 0 → deriv (deriv D) w = 12 * P w * D w := by
    intro w hw hdAux
    have hRealization : deriv D =ᶠ[𝓝 w] fun y => 6 * P y ^ 2 - Λ.g₂ / 2 := by
      filter_upwards [hU.mem_nhds ⟨hw, hdAux⟩] with y hy using hA y hy.1 hy.2
    rw [hRealization.deriv_eq]
    refine ((((hP w hw).pow 2).const_mul 6).sub_const (Λ.g₂ / 2)).deriv.trans ?_
    push_cast
    ring
  have hDerivDerivD : deriv (deriv D) =ᶠ[𝓝 z] fun y => 12 * P y * D y := by
    filter_upwards [hU.mem_nhds ⟨hz, hd⟩] with y hy using hB y hy.1 hy.2
  have hC : deriv (deriv (deriv D)) z = 12 * D z * D z + 12 * P z * deriv D z := by
    rw [hDerivDerivD.deriv_eq]
    exact (((hP z hz).const_mul 12).mul (hD z hz)).deriv
  have hE : Λ.derivWeierstrassPExcept z = D := Λ.derivWeierstrassPExcept_of_notMem z hz
  have h4 := Λ.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1)
  have h6 := Λ.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1 + 1 + 1)
  rw [hE] at h4 h6
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h4 h6
  norm_num [Nat.factorial] at h4 h6
  have hsq := Λ.derivWeierstrassP_sq z hz
  have hAProp := hA z hz hd
  constructor
  · linear_combination (hAProp - h4) / 6
  · linear_combination (hC - h6 + 12 * hsq + 12 * P z * hAProp) / 120

private lemma G_adjoin_eq_sum_sumInvPow (Λ Λ' : PeriodPair) (t : ℂ) (p : ℕ) (hp : 0 < p)
    (hmem : ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice)
    (hValEq : ∀ j : ℤ, (j : ℂ) * t ∈ Λ.lattice ↔ (p : ℤ) ∣ j) (r : ℕ) (hr : 2 < r) :
    Λ'.G r = ∑ k ∈ Finset.range p, Λ.sumInvPow (k * t) r := by
  have hMapEq12 : ∀ x : Fin p × Λ.lattice, (x.2 : ℂ) - ((x.1 : ℕ) : ℂ) * t ∈ Λ'.lattice := by
    intro x
    rw [hmem]
    exact ⟨-((x.1 : ℕ) : ℤ), by convert x.2.2 using 1; push_cast; ring⟩
  let e : Fin p × Λ.lattice → Λ'.lattice := fun x => ⟨_, hMapEq12 x⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨k, l⟩ ⟨k', l'⟩ h
      have h' : (l : ℂ) - ((k : ℕ) : ℂ) * t = l' - ((k' : ℕ) : ℂ) * t := congrArg Subtype.val h
      have hWeightEq : (p : ℤ) ∣ ((k' : ℕ) : ℤ) - ((k : ℕ) : ℤ) := by
        rw [← hValEq]
        have : (((((k' : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ)) : ℂ) * t = l' - l := by
          push_cast
          linear_combination h'
        rw [this]
        exact sub_mem l'.2 l.2
      have hk : k = k' := by
        have h0 := Int.eq_zero_of_abs_lt_dvd hWeightEq (by
          have := k.isLt
          have := k'.isLt
          rw [abs_lt]
          constructor <;> omega)
        ext
        omega
      subst hk
      have hl : l = l' := Subtype.ext (by simpa using h')
      rw [hl]
    · rintro ⟨z, hz⟩
      obtain ⟨j, hj⟩ := (hmem z).mp hz
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      have hnn : 0 ≤ (-j) % (p : ℤ) := Int.emod_nonneg _ hp0
      have hlt : (-j) % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
      have hk : ((-j) % (p : ℤ)).toNat < p := by omega
      have hl : z + ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) * t ∈ Λ.lattice := by
        have hd : (p : ℤ) ∣ j + (-j) % (p : ℤ) := by
          rw [Int.emod_def]
          exact ⟨-((-j) / p), by ring⟩
        have h2 := (hValEq _).mpr hd
        have h3 : z + ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) * t =
            (z - j * t) + (((j + (-j) % (p : ℤ) : ℤ)) : ℂ) * t := by
          rw [show ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) = (((-j) % (p : ℤ) : ℤ) : ℂ) by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]]
          push_cast
          ring
        rw [h3]
        exact add_mem hj h2
      refine ⟨(⟨_, hk⟩, ⟨_, hl⟩), Subtype.ext ?_⟩
      simp [e]
  have h1 : HasSum (fun l : Λ'.lattice => ((l : ℂ) ^ r)⁻¹) (Λ'.G r) := by
    have := Λ'.hasSum_sumInvPow 0 hr
    simpa [sumInvPow_zero] using this
  have h2 : HasSum (fun x : Fin p × Λ.lattice => (((x.2 : ℂ) - ((x.1 : ℕ) : ℂ) * t) ^ r)⁻¹)
      (Λ'.G r) :=
    (Equiv.ofBijective e he).hasSum_iff.mpr h1
  have h3 := h2.prod_fiberwise (fun k => Λ.hasSum_sumInvPow (((k : ℕ) : ℂ) * t) hr)
  rw [h3.unique (hasSum_fintype _)]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => Λ.sumInvPow ((k : ℂ) * t) r) p

open Classical in
private lemma twoCubic_xRep_ne_zero {K : Type} [Field K] (W : WeierstrassCurve K)
    (P : W.toAffine.Point) (h0 : P ≠ 0) (h2 : 2 • P ≠ 0) : importedTwoCubic W (P.xRep 0) ≠ 0 := by
  cases P with
  | zero => exact absurd rfl h0
  | some x y h =>
    intro hc
    apply h2
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, importedTwoCubic, b₂, b₄, b₆] at hc
    have heq := (Affine.equation_iff x y).mp h.1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by linear_combination hc + 4 * heq
    have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq
    have hneg : -(Affine.Point.some x y h) = Affine.Point.some x y h := by
      rw [Affine.Point.neg_some]
      congr 1
      simp only [Affine.negY]
      linear_combination -hy
    rw [two_nsmul]
    nth_rewrite 1 [← hneg]
    exact neg_add_cancel _

open Classical in
private lemma cyclic_quotient_discr_mul_prod_complex (hU : CompatiblePeriodPairExists) (hA : ComplexUniformization3)
    (hD : LatticeDiscriminantProduct)
    (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (hFifth : 5 ≤ p) (hT : addOrderOf T = p) :
    (cyclicQuotientCurve W p T).Δ * (∏ k ∈ Finset.Ico 1 p, importedTwoCubic W ((k • T).xRep 0)) ^ 2 =
      W.Δ ^ p := by
  obtain ⟨Λ, hg₂, hg₃⟩ := hU W hΔ
  obtain ⟨φ, hsurj, hKer, hx⟩ := hA W Λ ⟨hg₂, hg₃⟩
  obtain ⟨t, rfl⟩ := hsurj T
  have hValEq : ∀ j : ℤ, (j : ℂ) * t ∈ Λ.lattice ↔ (p : ℤ) ∣ j := by
    intro j
    rw [← hKer, ← zsmul_eq_mul, map_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero, hT]
  have hnd : ∀ k ∈ Finset.Ico 1 p, ¬ p ∣ k := fun k hk hWeightEq => by
    rw [Finset.mem_Ico] at hk
    exact absurd (Nat.le_of_dvd (by omega) hWeightEq) (by omega)
  have hkBound7 : ∀ k ∈ Finset.Ico 1 p, ((k : ℕ) : ℂ) * t ∉ Λ.lattice := fun k hk hm => by
    have := (hValEq k).mp (by exact_mod_cast hm)
    exact hnd k hk (by exact_mod_cast this)
  have ht : t ∉ Λ.lattice := by
    have := hkBound7 1 (by rw [Finset.mem_Ico]; omega)
    simpa using this
  have hPoint4 : (p : ℂ) * t ∈ Λ.lattice := by
    have := (hValEq p).mpr dvd_rfl
    exact_mod_cast this
  obtain ⟨Λ', hmem⟩ := exists_period_pair_adjoin_torsion Λ t p hp hPoint4 ht
  have hxk : ∀ k ∈ Finset.Ico 1 p,
      (k • φ t).xRep 0 = Λ.weierstrassP (k * t) - W.b₂ / 12 := by
    intro k hk
    rw [← map_nsmul, nsmul_eq_mul]
    exact hx _ (hkBound7 k hk)
  have hApply3 : ∀ k ∈ Finset.Ico 1 p, importedTwoCubic W ((k • φ t).xRep 0) =
      Λ.derivWeierstrassP (k * t) ^ 2 := by
    intro k hk
    rw [hxk k hk, Λ.derivWeierstrassP_sq _ (hkBound7 k hk), hg₂, hg₃]
    simp only [importedTwoCubic, c₄, c₆]
    ring
  have hDerivative : ∀ k ∈ Finset.Ico 1 p, Λ.derivWeierstrassP (k * t) ≠ 0 := by
    intro k hk h0
    have hNeZero : k • φ t ≠ 0 := by
      rw [ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT]
      exact hnd k hk
    have hne2 : 2 • k • φ t ≠ 0 := by
      rw [smul_smul, ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT]
      intro hWeightEq
      rcases (Nat.Prime.dvd_mul hp).mp hWeightEq with h | h
      · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
      · exact hnd k hk h
    exact twoCubic_xRep_ne_zero W _ hNeZero hne2 (by rw [hApply3 k hk, h0]; ring)
  have hsum := fun k (hk : k ∈ Finset.Ico 1 p) => sumInvPow_four_six_eq Λ _ (hkBound7 k hk) (hDerivative k hk)
  have hG : ∀ r, 2 < r → Λ'.G r = Λ.G r + ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) r := by
    intro r hr
    rw [G_adjoin_eq_sum_sumInvPow Λ Λ' t p hp.pos hmem hValEq r hr, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [sumInvPow_zero]
  have hτ : torsionQuadraticSum W p (φ t) = 6 * ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) 4 := by
    rw [torsionQuadraticSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxk k hk, (hsum k hk).1, hg₂]
    simp only [c₄]
    ring
  have hω : torsionCubicSum W p (φ t) + W.b₂ / 12 * torsionQuadraticSum W p (φ t) =
      10 * ∑ k ∈ Finset.Ico 1 p, Λ.sumInvPow (k * t) 6 := by
    rw [torsionCubicSum, torsionQuadraticSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxk k hk, (hsum k hk).2, hg₂, hg₃]
    simp only [c₄, c₆]
    ring
  have hc₄ : (cyclicQuotientCurve W p (φ t)).c₄ = W.c₄ + 120 * torsionQuadraticSum W p (φ t) := by
    simp only [cyclicQuotientCurve, c₄, b₂, b₄]
    ring
  have hC6 : (cyclicQuotientCurve W p (φ t)).c₆ =
      W.c₆ + 252 * W.b₂ * torsionQuadraticSum W p (φ t) + 3024 * torsionCubicSum W p (φ t) := by
    simp only [cyclicQuotientCurve, c₆, b₂, b₄, b₆]
    ring
  have hgTwo2 : Λ'.g₂ = (cyclicQuotientCurve W p (φ t)).c₄ / 12 := by
    rw [PeriodPair.g₂, hG 4 (by norm_num), hc₄, hτ]
    have : 60 * Λ.G 4 = W.c₄ / 12 := hg₂
    linear_combination this
  have hgThree : Λ'.g₃ = (cyclicQuotientCurve W p (φ t)).c₆ / 216 := by
    rw [PeriodPair.g₃, hG 6 (by norm_num), hC6]
    have : 140 * Λ.G 6 = W.c₆ / 216 := hg₃
    linear_combination this - 14 * hω
  have hLatticeDisc : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = W.Δ := by
    rw [hg₂, hg₃]
    linear_combination (-1 / 1728 : ℂ) * W.c_relation
  have hLatticeDiscPrime : Λ'.g₂ ^ 3 - 27 * Λ'.g₃ ^ 2 = (cyclicQuotientCurve W p (φ t)).Δ := by
    rw [hgTwo2, hgThree]
    linear_combination (-1 / 1728 : ℂ) * (cyclicQuotientCurve W p (φ t)).c_relation
  have hPos12 : t ≠ 0 := fun h => ht (h ▸ zero_mem _)
  have hinj : Set.InjOn (fun k : ℕ => (k : ℂ) * t) (Finset.Ico 1 p) := by
    intro k _ k' _ h
    exact_mod_cast mul_right_cancel₀ hPos12 h
  have hcard : ((Finset.Ico 1 p).image (fun k : ℕ => (k : ℂ) * t)).card = p - 1 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hCongr3 : ∀ j k : ℕ, j < p → k < p → (p : ℤ) ∣ (j : ℤ) - k → j = k := by
    intro j k hj hk hWeightEq
    have := Int.eq_zero_of_abs_lt_dvd hWeightEq (by rw [abs_lt]; constructor <;> omega)
    omega
  have key := hD Λ Λ' ((Finset.Ico 1 p).image (fun k : ℕ => (k : ℂ) * t))
    (fun z hz => (hmem z).mpr ⟨0, by simpa using hz⟩)
    (by rw [hcard]; exact Nat.Odd.sub_odd hodd odd_one)
    (by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hmem _).mpr ⟨k, by simp⟩, hkBound7 k hk⟩)
    (by
      intro x hx x' hx' hxx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hx'
      have : (((k : ℤ) - k' : ℤ) : ℂ) * t ∈ Λ.lattice := by
        push_cast
        rwa [sub_mul]
      rw [Finset.mem_Ico] at hk hk'
      rw [hCongr3 k k' hk.2 hk'.2 ((hValEq _).mp this)])
    (by
      intro z hz
      obtain ⟨j, hj⟩ := (hmem z).mp hz
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hdj : (p : ℤ) ∣ j - j % p := by
        rw [Int.emod_def]
        exact ⟨j / p, by ring⟩
      have hjBound3 : z - ((j % p : ℤ) : ℂ) * t ∈ Λ.lattice := by
        have h2 := (hValEq _).mpr hdj
        have : z - ((j % p : ℤ) : ℂ) * t = (z - j * t) + (((j - j % p : ℤ)) : ℂ) * t := by
          push_cast
          ring
        rw [this]
        exact add_mem hj h2
      by_cases hr : j % (p : ℤ) = 0
      · left
        simpa [hr] using hjBound3
      · right
        have hnn := Int.emod_nonneg j hp0.ne'
        have hlt := Int.emod_lt_of_pos j hp0
        refine ⟨((j % p).toNat : ℂ) * t, Finset.mem_image.mpr ⟨(j % p).toNat, ?_, rfl⟩, ?_⟩
        · rw [Finset.mem_Ico]
          omega
        · have : (((j % (p : ℤ)).toNat : ℕ) : ℂ) = ((j % p : ℤ) : ℂ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
          rw [this]
          exact hjBound3)
  rw [hcard, Nat.sub_add_cancel hp.one_le, hLatticeDisc, hLatticeDiscPrime, Finset.prod_image hinj] at key
  rw [← key, show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  congr 2
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl hApply3

open Classical in
theorem quotient_identity_of_lattice_product : quotientIdentityOfLatticeProduct := by
  intro hU hA hD L _ _ W p T hΔ hp hFifth hT
  obtain ⟨σ⟩ := (inferInstance : Nonempty (L →+* ℂ))
  let _ : Algebra L ℂ := σ.toAlgebra
  let μ : W.toAffine.Point →+ (W.baseChange ℂ).toAffine.Point :=
    Affine.Point.map (W' := W) (F := L) (Algebra.ofId L ℂ)
  have hCharAux3 : W.baseChange ℂ = W.map σ := rfl
  have ha₁ : (W.baseChange ℂ).a₁ = σ W.a₁ := by rw [hCharAux3, map_a₁]
  have ha₂ : (W.baseChange ℂ).a₂ = σ W.a₂ := by rw [hCharAux3, map_a₂]
  have ha₃ : (W.baseChange ℂ).a₃ = σ W.a₃ := by rw [hCharAux3, map_a₃]
  have haFour : (W.baseChange ℂ).a₄ = σ W.a₄ := by rw [hCharAux3, map_a₄]
  have haSix : (W.baseChange ℂ).a₆ = σ W.a₆ := by rw [hCharAux3, map_a₆]
  have hb₂ : (W.baseChange ℂ).b₂ = σ W.b₂ := by rw [hCharAux3, map_b₂]
  have hB4 : (W.baseChange ℂ).b₄ = σ W.b₄ := by rw [hCharAux3, map_b₄]
  have hB6_2 : (W.baseChange ℂ).b₆ = σ W.b₆ := by rw [hCharAux3, map_b₆]
  have hx : ∀ P : W.toAffine.Point, (μ P).xRep 0 = σ (P.xRep 0) := by
    rintro (_ | ⟨x, y, h⟩)
    · change (0 : (W.baseChange ℂ).toAffine.Point).xRep 0 = σ ((0 : W.toAffine.Point).xRep 0)
      simp
    · rfl
  have hxk : ∀ k : ℕ, (k • μ T).xRep 0 = σ ((k • T).xRep 0) := fun k => by
    rw [← map_nsmul, hx]
  have hτ : torsionQuadraticSum (W.baseChange ℂ) p (μ T) = σ (torsionQuadraticSum W p T) := by
    simp only [torsionQuadraticSum, map_sum, hxk, hb₂, hB4, map_add, map_mul, map_pow, map_ofNat]
  have hω : torsionCubicSum (W.baseChange ℂ) p (μ T) = σ (torsionCubicSum W p T) := by
    simp only [torsionCubicSum, map_sum, hxk, hb₂, hB4, hB6_2, map_add, map_mul, map_pow,
      map_ofNat]
  have hQ : cyclicQuotientCurve (W.baseChange ℂ) p (μ T) = (cyclicQuotientCurve W p T).map σ := by
    ext <;> simp only [cyclicQuotientCurve, hτ, hω, ha₁, ha₂, ha₃, haFour, haSix, hb₂, map_a₁, map_a₂,
      map_a₃, map_a₄, map_a₆, map_sub, map_div₀, map_mul, map_ofNat]
  have hApply3 : ∀ k : ℕ, importedTwoCubic (W.baseChange ℂ) ((k • μ T).xRep 0) =
      σ (importedTwoCubic W ((k • T).xRep 0)) := by
    intro k
    simp only [importedTwoCubic, hxk, hb₂, hB4, hB6_2, map_add, map_mul, map_pow, map_ofNat]
  have hComplexDiscNe : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [hCharAux3, map_Δ]
    exact (map_ne_zero σ).mpr hΔ
  have hTAux3 : addOrderOf (μ T) = p := by
    rw [addOrderOf_injective μ (Affine.Point.map_injective _) T, hT]
  have key := cyclic_quotient_discr_mul_prod_complex hU hA hD (W.baseChange ℂ) p (μ T) hComplexDiscNe hp hFifth hTAux3
  rw [hQ, map_Δ, Finset.prod_congr rfl (fun k _ => hApply3 k), ← map_prod, ← map_pow, ← map_mul,
    hCharAux3, map_Δ, ← map_pow] at key
  exact σ.injective key

end ArithmeticResults
