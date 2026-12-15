/- Reading edition
Combines complex uniformization of prime-order torsion with modular transformation
identities and special j-family calculations to establish a conditional reduction for
prime norm data.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions
public import P.Consequences.J.JInvariantCuspBehaviour
public import P.Consequences.F.FrickeInvariantOfCyclicIsogenies
public import P.Consequences.W.WeierstrassPTorsionValueSeparation
public import P.Consequences.S.SpecialJTorsionAndModularEquivalence

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve Filter Topology Complex

private lemma exists_torsion_vector_for_multiples (hA : ComplexUniformization3) (W : WeierstrassCurve ℂ)
    (L : PeriodPair) (hW : IsCompatiblePeriodPair W L) (p : ℕ) [Fact p.Prime] (P : W.toAffine.Point)
    (hP : addOrderOf P = p) : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • P).xRep 0 = L.weierstrassP (torsionPeriodRepresentative L p (k • a)) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨φ, hsurj, hKer, hx⟩ := hA W L hW
  obtain ⟨z, rfl⟩ := hsurj P
  have hpz : (p : ℂ) * z ∈ L.lattice := by
    refine (hKer _).1 ?_
    rw [← nsmul_eq_mul, map_nsmul, ← hP]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hpz
  have hz : z = ((m : ℂ) * L.ω₁ + n * L.ω₂) / p := by
    rw [hmn]; field_simp
  set a : Fin 2 → ZMod p := ![(m : ZMod p), (n : ZMod p)] with haDef
  have hdiff : ∀ k : ℕ, (k : ℂ) * z - torsionPeriodRepresentative L p (k • a) ∈ L.lattice := by
    intro k
    refine PeriodPair.mem_lattice.2 ⟨(k * m) / p, (k * n) / p, ?_⟩
    have h0 : (((k • a) 0).val : ℤ) = (k * m) % p := by
      have : (k • a) 0 = (((k * m : ℤ)) : ZMod p) := by
        simp [haDef, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have h1 : (((k • a) 1).val : ℤ) = (k * n) % p := by
      have : (k • a) 1 = (((k * n : ℤ)) : ZMod p) := by
        simp [haDef, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have e0 : ((k : ℤ) * m) % (p : ℤ) + p * ((k * m) / p) = k * m := by rw [Int.emod_def]; ring
    have e1 : ((k : ℤ) * n) % (p : ℤ) + p * ((k * n) / p) = k * n := by rw [Int.emod_def]; ring
    have hAtZero : (((k • a) 0).val : ℂ) = (((k * m) % p : ℤ) : ℂ) := by exact_mod_cast h0
    have hFirst : (((k • a) 1).val : ℂ) = (((k * n) % p : ℤ) : ℂ) := by exact_mod_cast h1
    have hNormEq17 : (((k * m) % p : ℤ) : ℂ) = k * m - p * (((k * m) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e0
      push_cast at this ⊢
      linear_combination this
    have e1_2 : (((k * n) % p : ℤ) : ℂ) = k * n - p * (((k * n) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e1
      push_cast at this ⊢
      linear_combination this
    rw [torsionPeriodRepresentative, hAtZero, hFirst, hNormEq17, e1_2, hz]
    field_simp
    ring
  have hpa : a ≠ 0 := by
    intro h0
    have hm : (p : ℤ) ∣ m := by
      have : (m : ZMod p) = 0 := by simpa [haDef] using congrFun h0 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 this
    have hn : (p : ℤ) ∣ n := by
      have : (n : ZMod p) = 0 := by simpa [haDef] using congrFun h0 1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 this
    have hLevel : z ∈ L.lattice := by
      rw [hz]; exact (div_mem_lattice_iff L hp.pos m n).2 ⟨hm, hn⟩
    have hAtZero : φ z = 0 := (hKer z).2 hLevel
    rw [hAtZero, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  refine ⟨a, hpa, fun k hk ↦ ?_⟩
  have hka : k • a ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    exact smul_ne_zero hk hpa
  have hdn := torsionPoint_not_mem_lattice2 L hka
  have hkz : (k : ℂ) * z ∉ L.lattice := by
    intro h
    apply hdn
    have := L.lattice.sub_mem h (hdiff k)
    simpa using this
  rw [← map_nsmul, nsmul_eq_mul, hx _ hkz]
  congr 1
  have hper := L.weierstrassP_add_coe (torsionPeriodRepresentative L p (k • a)) ⟨_, hdiff k⟩
  simp only at hper
  rw [← hper]
  congr 1
  ring

private lemma projective_index_neg {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) :
    slopeIndex (-a) = slopeIndex a := by
  unfold slopeIndex
  simp only [Pi.neg_apply, neg_eq_zero, neg_div_neg_eq]

private lemma E4_cube_sub_E6_sq_ne_zero (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma modular_j_eq_j_inv_of_modulus {W : WeierstrassCurve ℂ} {τ μ : ℂ}
    (h : IsScaledEisensteinPair W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) : complexModularJ τ = jInv2 W := by
  obtain ⟨hμ, h4, h6⟩ := h
  have hD := E4_cube_sub_E6_sq_ne_zero τ
  have hc := W.c_relation
  rw [h4, h6] at hc
  have hΔ : W.Δ = μ ^ 12 * (ModularForm.E₄ (UpperHalfPlane.ofComplex τ) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex τ) ^ 2) / 1728 := by
    linear_combination hc / 1728
  unfold complexModularJ jInv2
  rw [hΔ, h4]
  field_simp

private lemma hecke_diagonal_mul_eq_prime (p i : ℕ) : isogenyTopLeft p i * isogenyBottomRight p i = p := by
  unfold isogenyTopLeft isogenyBottomRight
  split_ifs <;> ring

private lemma hecke_diagonal_pos {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 < isogenyTopLeft p i ∧ 0 < isogenyBottomRight p i := by
  have := hp.pos
  unfold isogenyTopLeft isogenyBottomRight
  split_ifs <;> constructor <;> omega

private lemma hecke_transform_im_pos {p : ℕ} (hp : p.Prime) (i : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < (integerMobiusTransform (isogenyTopLeft p i) (isogenyTopRight p i) 0 (isogenyBottomRight p i) z).im := by
  obtain ⟨hA, hD⟩ := hecke_diagonal_pos hp i
  have hA' : (0 : ℝ) < isogenyTopLeft p i := by exact_mod_cast hA
  have hD' : (0 : ℝ) < isogenyBottomRight p i := by exact_mod_cast hD
  have e : integerMobiusTransform (isogenyTopLeft p i) (isogenyTopRight p i) 0 (isogenyBottomRight p i) z =
      ((isogenyTopLeft p i : ℝ) / isogenyBottomRight p i : ℝ) * z +
        ((isogenyTopRight p i : ℝ) / isogenyBottomRight p i : ℝ) := by
    unfold integerMobiusTransform
    push_cast
    field_simp
    ring
  rw [e]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [Complex.im_ofReal_mul]
  positivity

private lemma linear_denom_ne_zero_of_im_pos {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    (c : ℂ) * w + d ≠ 0 := by
  intro h0
  have hMapAux4 := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at hMapAux4
  rcases mul_eq_zero.1 hMapAux4 with hc | hw'
  · have hc' : c = 0 := by exact_mod_cast hc
    subst hc'
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    rcases h with h | h
    · exact h rfl
    · exact h h0
  · linarith

private lemma mobius_comp_upper_triangular (a b c d a' b' d' : ℤ) {z : ℂ} (hd : (d' : ℂ) ≠ 0)
    (hz : (c : ℂ) * ((a' * z + b') / d') + d ≠ 0) :
    integerMobiusTransform a b c d (integerMobiusTransform a' b' 0 d' z) =
      integerMobiusTransform (a * a') (a * b' + b * d') (c * a') (c * b' + d * d') z := by
  have hz' : (c : ℂ) * a' * z + (c * b' + d * d') ≠ 0 := by
    intro h0; apply hz; field_simp; linear_combination h0
  unfold integerMobiusTransform
  push_cast
  simp only [zero_mul, zero_add]
  field_simp
  ring

private lemma special_j_family_zero_j_inv (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    jInv2 (specialJFamily j₀ (0 : ℂ)) = j₀ := by
  rcases hj with rfl | rfl <;>
    simp [jInv2, specialJFamily, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> norm_num

private lemma special_j_family_b2_eq_zero (j₀ : ℤ) (t : ℂ) : (specialJFamily j₀ t).b₂ = 0 := by
  unfold specialJFamily; split_ifs <;> simp [WeierstrassCurve.b₂]

private lemma natCast_ne_zero_of_lt {p k : ℕ} (hkReal : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ absurd (Nat.le_of_dvd hkReal h) (by omega)

private lemma special_j_norm_index_ne_zero {p : ℕ} (hp : p.Prime) {j₀ a b : ℤ} {l : ℕ} {θ : ℂ}
    (hab : SpecialJPrimeNormData p j₀ a b l θ) : (l : ZMod p) ≠ 0 := by
  intro h
  have hLabelBound : (p : ℤ) ∣ (l : ℤ) := by exact_mod_cast (ZMod.natCast_eq_zero_iff l p).1 h
  have h1 : (p : ℤ) ∣ 1 := by
    rcases hab.1 with ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩
    · exact (Int.dvd_add_right (dvd_pow hLabelBound two_ne_zero)).1 h1
    · exact (Int.dvd_add_right (dvd_add (dvd_pow hLabelBound two_ne_zero) hLabelBound)).1 h1
  exact hp.not_dvd_one (by exact_mod_cast h1)

theorem special_j_prime_norm_reduction : IsogenyUniformizationReduction := by
  intro hA hML hProdAux hDVAux j₀ p S f a b l θ hj hp h5 hab hf hS hEigen5
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ, μ, hTauZero, hIntervalBound2, hTauNonneg, hCongr3⟩ := exists_analytic_modulus_near_special_j j₀ hj
  have hTauImPos : 0 < (τ 0).im := hCongr3.self_of_nhds.1
  have hμ0 : μ 0 ≠ 0 := hCongr3.self_of_nhds.2.1
  have hPeriodInput3 : ∀ t, ∃ L : PeriodPair, (0 < (τ t).im → μ t ≠ 0 →
      L.ω₁ = 2 * Real.pi / μ t * τ t ∧ L.ω₂ = 2 * Real.pi / μ t) := by
    intro t
    by_cases h : 0 < (τ t).im ∧ μ t ≠ 0
    · obtain ⟨L, h1, h2⟩ := exists_periodPair_of_tau h.1 h.2
      exact ⟨L, fun _ _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨L, -, -⟩ := exists_periodPair_of_tau (τ := Complex.I) (μ := 1) (by simp) one_ne_zero
      exact ⟨L, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose HasCompatibleGaloisLift hLAux4 using hPeriodInput3
  have hL : ∀ᶠ t in 𝓝 (0 : ℂ), (HasCompatibleGaloisLift t).ω₁ = 2 * Real.pi / μ t * τ t ∧
      (HasCompatibleGaloisLift t).ω₂ = 2 * Real.pi / μ t := by
    filter_upwards [hCongr3] with t ht using hLAux4 t ht.1 ht.2.1
  have hPL : ∀ᶠ t in 𝓝 (0 : ℂ), IsCompatiblePeriodPair (specialJFamily j₀ t) (HasCompatibleGaloisLift t) := by
    filter_upwards [hCongr3, hL] with t ht hl
    obtain ⟨hμt, h4, h6⟩ := ht.2
    have hTauAux14 : ((UpperHalfPlane.ofComplex (τ t) : UpperHalfPlane) : ℂ) = τ t := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos ht.1]
    have := hML (UpperHalfPlane.ofComplex (τ t)) (μ t) (HasCompatibleGaloisLift t) hμt (by rw [hl.1, hTauAux14]) hl.2
    exact ⟨by rw [this.1, h4], by rw [this.2, h6]⟩
  have hDivEq2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • S t).xRep 0 = (HasCompatibleGaloisLift t).weierstrassP (torsionPeriodRepresentative
          (HasCompatibleGaloisLift t) p (k • a)) := by
    filter_upwards [hPL, hS] with t hLabelBound hs
    obtain ⟨a, ha, hx⟩ := exists_torsion_vector_for_multiples hA _ _ hLabelBound p (S t) hs.1
    exact ⟨a, ha, fun k hk ↦ by rw [hx k hk, special_j_family_b2_eq_zero]; ring⟩
  obtain ⟨a₀, ha₀, hx₀⟩ := hDivEq2.self_of_nhds
  have hpAux7 : (1 : ℕ) < p := hp.one_lt
  have hf1 : ContinuousAt (f 1) 0 := (hf 1 one_pos hpAux7).continuousAt
  have hg0 : f 1 0 = (HasCompatibleGaloisLift 0).weierstrassP (torsionPeriodRepresentative (HasCompatibleGaloisLift 0) p a₀) := by
    rw [← (hS.self_of_nhds).2 1 one_pos hpAux7]
    simpa using hx₀ 1 (by simp)
  have hconst := eventually_torsion_label_unique hDVAux HasCompatibleGaloisLift hTauZero.continuousAt
      hIntervalBound2.continuousAt hTauImPos hμ0 hL hf1
    ha₀ hg0
  have hEvalEq14 : (HasCompatibleGaloisLift 0).weierstrassP (torsionPeriodRepresentative (HasCompatibleGaloisLift 0) p (l • a₀)) =
      specialJAutomorphismX j₀ θ ((HasCompatibleGaloisLift 0).weierstrassP (torsionPeriodRepresentative
          (HasCompatibleGaloisLift 0) p a₀)) := by
    have e1 := hx₀ l (special_j_norm_index_ne_zero hp hab)
    have e2 := hx₀ 1 (by simp)
    rw [one_smul, one_smul] at e2
    rw [← e1, ← e2, hEigen5]
  obtain ⟨a', b', c', d', hDetAux4, hfix⟩ := special_j_torsion_modular_equivalence j₀ hj p a b l θ hab (HasCompatibleGaloisLift 0)
    (by rw [hL.self_of_nhds.1, hTauNonneg]) hL.self_of_nhds.2 ha₀ hEvalEq14
  set i := slopeIndex a₀ with hi
  set A := isogenyTopLeft p i
  set B := isogenyTopRight p i
  set D := isogenyBottomRight p i
  have hDNe2 : ((D : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (hecke_diagonal_pos hp i).2.ne'
  have hcd : c' ≠ 0 ∨ d' ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hDetAux4
    simp at hDetAux4
  have hden : ∀ z : ℂ, 0 < (integerMobiusTransform A B 0 D z).im →
      (c' : ℂ) * ((A * z + B) / D) + d' ≠ 0 := by
    intro z hz
    have := linear_denom_ne_zero_of_im_pos hcd hz
    simpa [integerMobiusTransform] using this
  have hAD := hecke_diagonal_mul_eq_prime p i
  have hTransformedImPos : 0 < (integerMobiusTransform A B 0 D (τ 0)).im := hecke_transform_im_pos hp i hTauImPos
  refine ⟨τ, τ 0, a' * A, a' * B + b' * D, c' * A, c' * B + d' * D, hTauImPos, ?_,
    hTauZero.continuousAt, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hTauNonneg, specialJBasePoint]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · linear_combination (A * D) * hDetAux4 + hAD
  · rw [modular_j_eq_j_inv_of_modulus hCongr3.self_of_nhds.2, special_j_family_zero_j_inv j₀ hj]
  · rw [← mobius_comp_upper_triangular _ _ _ _ _ _ _ hDNe2 (hden _ hTransformedImPos), hTauNonneg, hfix]
  · filter_upwards [hCongr3, hL, hDivEq2, hS, hconst] with t hm hl hd hs hc
    obtain ⟨hSumMem14, hat, hxt⟩ := hd
    have hg : f 1 t = (HasCompatibleGaloisLift t).weierstrassP (torsionPeriodRepresentative (HasCompatibleGaloisLift t) p hSumMem14) := by
      rw [← hs.2 1 one_pos hpAux7]
      simpa using hxt 1 (by simp)
    have hSAux : slopeIndex hSumMem14 = i := by
      rcases hc hSumMem14 hat hg with h | h
      · rw [h]
      · rw [h, projective_index_neg]
    have hq := isogeny_invariant_eq_matrix_tau hML hProdAux (specialJFamily j₀ t) p h5 (special_j_family_b2_eq_zero j₀ t) hm.1 hm.2
      (HasCompatibleGaloisLift t) hl.1 hl.2 hSumMem14 hat (S t) fun k hk ↦ by
        rw [hxt k (natCast_ne_zero_of_lt (by have := (Finset.mem_Ico.1 hk).1; omega)
          (Finset.mem_Ico.1 hk).2), special_j_family_b2_eq_zero]
        ring
    rw [hSAux] at hq
    refine ⟨modular_j_eq_j_inv_of_modulus hm.2, ?_⟩
    have hImageAux8 := hecke_transform_im_pos hp i hm.1
    rw [← mobius_comp_upper_triangular _ _ _ _ _ _ _ hDNe2 (hden _ hImageAux8), jFunction_sl2_invariant hDetAux4 hImageAux8,
      hq]

end ArithmeticResults
