/- Reading edition
Combines analytic continuation, real period generators and level estimates to bound the
numerator of a rational multiple of a real period representing L(1).
-/

module
public import P.Consequences.C.CorollaryImplicationChains

@[expose] public section

namespace ArithmeticResults

open Real UpperHalfPlane CongruenceSubgroup

private theorem exists_real_lattice_generator2 (Λ : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  let S : AddSubgroup ℝ := Λ.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hS : ∀ x : ℝ, x ∈ S ↔ (x : ℂ) ∈ Λ.lattice := fun x => Iff.rfl
  have hdisc : DiscreteTopology S := by
    let e : S → Λ.lattice := fun x => ⟨((x : ℝ) : ℂ), (hS x).1 x.2⟩
    have hc : Continuous e :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    have hi : Function.Injective e := by
      intro x y h
      exact Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))
    exact DiscreteTopology.of_continuous_injective hc hi
  have hcyc : IsAddCyclic S := AddSubgroup.discrete_iff_addCyclic.mpr hdisc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine ⟨(g : ℝ), fun x => ?_⟩
  rw [← hS]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    refine ⟨n, ?_⟩
    have h := congrArg Subtype.val hn
    simp only [AddSubgroup.coe_zsmul] at h
    rw [← h, zsmul_eq_mul]
  · rintro ⟨n, rfl⟩
    rw [← zsmul_eq_mul]
    exact S.zsmul_mem g.2 n

private theorem eq_on_half_plane_of_eq_right {L G : ℂ → ℂ} {σ : ℝ} (hσ : σ < 2)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re}) (hG : Differentiable ℂ G)
    (h : ∀ s : ℂ, 2 < s.re → L s = G s) : ∀ s : ℂ, σ < s.re → L s = G s := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have haAux2 := hL.analyticOnNhd hU
  have hAux7 : AnalyticOnNhd ℂ G {s : ℂ | σ < s.re} := fun s _ => hG.analyticAt s
  have hpre : IsPreconnected {s : ℂ | σ < s.re} := (convex_halfSpace_re_gt σ).isPreconnected
  have h3 : (3 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (3 : ℂ).re
    norm_num
    linarith
  have hRealization : L =ᶠ[nhds (3 : ℂ)] G := by
    have hmem : {s : ℂ | (2 : ℝ) < s.re} ∈ nhds (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    exact h s hs
  intro s hs
  exact haAux2.eqOn_of_preconnected_of_eventuallyEq hAux7 hpre h3 hRealization hs

open scoped Classical in
private theorem curve_weighted_radical_eq_prod (W : WeierstrassCurve ℤ) :
    curveWeightedRadical W = ∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p := by
  unfold curveWeightedRadical weightedRadical
  exact Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl

private theorem one_le_curve_weighted_radical (W : WeierstrassCurve ℤ) : 1 ≤ curveWeightedRadical W := by
  unfold curveWeightedRadical weightedRadical
  change 0 < _
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs <;> positivity

private theorem log_110592_lt_twelve : Real.log 110592 < 12 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (110592 : ℝ) < 2.7182818283 ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 12

private theorem one_add_log_bounds_of_level_le {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (h : (M : ℝ) ≤ 110592 * N) :
    0 ≤ 1 + Real.log M ∧ 1 + Real.log M ≤ 13 + Real.log N := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ Real.log M := Real.log_nonneg hM'
  refine ⟨by linarith, ?_⟩
  have h1 : Real.log M ≤ Real.log (110592 * N) := Real.log_le_log (by linarith) h
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  linarith [log_110592_lt_twelve]

private theorem quarter_pow_le_of_level_le {M N : ℕ} (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / 4 : ℝ) ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  calc (M : ℝ) ^ (1 / 4 : ℝ) ≤ (110592 * N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = (110592 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / 4 : ℝ) ≤ ((19 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 19 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num

private theorem reciprocal_pow_le_of_level_le {M N : ℕ} (n : ℕ) (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have he0 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have he1 : (1 / (n + 1) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  calc (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 * N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.rpow_le_rpow (by positivity) h he0
    _ = (110592 : ℝ) ^ (1 / (n + 1) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 110592 := Real.rpow_one _

private theorem quarter_pow_numerator_estimate {a b x y S : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hx0 : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ 19 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S ≤ 10 ^ 15 * b ^ 4 * y * S := by
  have hNonneg6 : 0 ≤ b := ha0.trans hab
  have h1 : a ^ 4 * x ≤ b ^ 4 * (19 * y) := by gcongr
  have hP : 0 ≤ b ^ 4 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S = 10 ^ 13 * (a ^ 4 * x) * S := by ring
    _ ≤ 10 ^ 13 * (b ^ 4 * (19 * y)) * S := by gcongr
    _ = 19 / 100 * (10 ^ 15 * b ^ 4 * y * S) := by ring
    _ ≤ 10 ^ 15 * b ^ 4 * y * S := by nlinarith

private theorem reciprocal_pow_numerator_estimate {C a b x y S : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hx0 : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ 110592 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 15 * C * b ^ 3 * y * S := by
  have hNonneg6 : 0 ≤ b := ha0.trans hab
  have hP : 0 ≤ C * b ^ 3 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 9 * b ^ 3 * (C * (110592 * y)) * S := by gcongr
    _ = 110592 / 10 ^ 6 * (10 ^ 15 * C * b ^ 3 * y * S) := by ring
    _ ≤ 10 ^ 15 * C * b ^ 3 * y * S := by nlinarith

private theorem imported_size_root_nonneg {ε K : ℝ} (hK : 1 ≤ K) (N : ℕ) : 0 ≤ importedSizeRoot ε K N := by
  unfold importedSizeRoot
  have : 0 ≤ K * (36 * (N : ℝ)) ^ (1 + ε) := mul_nonneg (by linarith) (by positivity)
  positivity

private theorem level_and_l_value_numerator_bound (hSumMul : CentralValueNumeratorBound) (hFApplied :
    MinimalLevelOfFrickeEigenform) (rescaledSupportFiber : MinimalLevelDividesWeightedRadicalMul)
    (hModularInput : CuspFormMellinContinuation) (hCoeffRel : WeierstrassLFunction) {ε K : ℝ} (hε : 0 < ε) (hEpsSmall : ε < 1 / 5)
    (hK : 1 ≤ K) (hParameterBounds3 : StatementData.AbcInequalityAt ε K) (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ) (σ : ℝ) (L : ℂ → ℂ) (hΔ : W.Δ ≠ 0)
    (hMin2 : ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|)
    (hg₂ : Λ.g₂ = (W.c₄ : ℂ) / 12) (hg₃ : Λ.g₃ = (W.c₆ : ℂ) / 216) (hM : 1 ≤ M)
    (hq : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
      (((W.baseChange ℚ).LFunction n : ℤ) : ℂ))
    (hw : w = 1 ∨ w = -1) (hf : ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ)
    (hσ : σ < 1) (hLocal : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (hLAux2 : ∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) (hLBound2 : L 1 ≠ 0) :
    ∃ G : ℂ → ℂ, (∀ s : ℂ, σ < s.re → L s = G s) ∧ IsFrickeEigenform f ∧
      (M : ℝ) ≤ 110592 * curveWeightedRadical W ∧ ∀ B : ℝ, CentralDerivativeBoundChoice f G 0 B →
        ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧ ∀ r : ℚ, L 1 = r * Ω →
          |(r.num : ℝ)| ≤ 10 ^ 9 * (1 + Real.log M) ^ 3 * B * importedSizeRoot ε K (curveWeightedRadical W) := by
  have hper : IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) Λ :=
    ⟨by rw [hg₂, WeierstrassCurve.map_c₄]; simp, by rw [hg₃, WeierstrassCurve.map_c₆]; simp⟩
  have hCurveData : isCompatibleModularCurveData W Λ f := ⟨hΔ, hMin2, hper, hM, hq⟩
  have hfr : IsFrickeEigenform f := by
    rcases hw with rfl | rfl
    · exact ⟨1, by simpa using hf⟩
    · exact ⟨-1, by simpa using hf⟩
  have hIdentity4 := hCoeffRel W hΔ hMin2
  have hFResult := hFApplied M f _ hM hq (by rw [hIdentity4.2.1]; norm_num) hfr
  have hdvd := rescaledSupportFiber W _ M hΔ hIdentity4 hFResult
  have hN1 := one_le_curve_weighted_radical W
  have hMN : M ≤ 110592 * curveWeightedRadical W :=
    Nat.le_of_dvd (by positivity) (by simpa using hdvd)
  obtain ⟨G, hG⟩ := (hModularInput M f _ hM hq).1
  have hGProperty2 : ∀ s : ℂ, σ < s.re → L s = G s := by
    refine eq_on_half_plane_of_eq_right (by linarith) hLocal hG.1 fun s hs => ?_
    rw [hLAux2 s (by linarith), hG.2 s hs]
    rfl
  refine ⟨G, hGProperty2, hfr, by exact_mod_cast hMN, fun B hB => ?_⟩
  obtain ⟨Ω, hOmegaPos⟩ := exists_real_lattice_generator2 Λ
  refine ⟨Ω, hOmegaPos, fun r hr => ?_⟩
  have h1 : L 1 = G 1 := hGProperty2 1 (by simpa using hσ)
  rw [h1] at hr hLBound2
  exact hSumMul ε K hε hEpsSmall hK hParameterBounds3 W Λ M f G B hCurveData hG hB Ω hOmegaPos r hr hLBound2

theorem l_value_numerator_bounds_of_inputs : CentralValueBoundChain := by
  intro hSumMul hFApplied rescaledSupportFiber hModularInput hCoeffRel ε K hε hEpsSmall hK hParameterBounds3
  refine ⟨?_, fun n => ?_⟩
  · intro W Λ M f w σ L hΔ hMin2 hg₂ hg₃ hM hq hw hf hσ hLocal hLAux2 _ hLBound2
    obtain ⟨G, -, hfr, hMN, hMainBound⟩ := level_and_l_value_numerator_bound hSumMul hFApplied rescaledSupportFiber
        hModularInput hCoeffRel hε hEpsSmall hK hParameterBounds3
      W Λ M f w σ L hΔ hMin2 hg₂ hg₃ hM hq hw hf hσ hLocal hLAux2 hLBound2
    obtain ⟨Ω, hOmegaPos, hBounded3⟩ := hMainBound _ (Or.inl ⟨hfr, rfl⟩)
    refine ⟨Ω, hOmegaPos, fun r hr => (hBounded3 r hr).trans ?_⟩
    rw [← curve_weighted_radical_eq_prod]
    obtain ⟨ha0, hab⟩ := one_add_log_bounds_of_level_le hM (one_le_curve_weighted_radical W) hMN
    have hx := quarter_pow_le_of_level_le hMN
    have hS := imported_size_root_nonneg (ε := ε) hK (curveWeightedRadical W)
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, pow_one]
    exact quarter_pow_numerator_estimate ha0 hab (by positivity) (by positivity) hx hS
  · intro W Λ M f w σ L hΔ hMin2 hg₂ hg₃ hM hq hw hf hσ hLocal hLAux2 hDataZ hLBound2
    obtain ⟨G, hGProperty2, -, hMN, hMainBound⟩ := level_and_l_value_numerator_bound hSumMul hFApplied
        rescaledSupportFiber hModularInput hCoeffRel hε hEpsSmall hK hParameterBounds3
      W Λ M f w σ L hΔ hMin2 hg₂ hg₃ hM hq hw hf hσ hLocal hLAux2 hLBound2
    have hGZero2 : ∀ s : ℂ, 1 < s.re → G s ≠ 0 := fun s hs => by
      rw [← hGProperty2 s (by linarith)]
      exact hDataZ s hs
    obtain ⟨Ω, hOmegaPos, hBounded3⟩ := hMainBound _ (Or.inr ⟨hGZero2, n, rfl⟩)
    refine ⟨Ω, hOmegaPos, fun r hr => (hBounded3 r hr).trans ?_⟩
    rw [← curve_weighted_radical_eq_prod]
    obtain ⟨ha0, hab⟩ := one_add_log_bounds_of_level_le hM (one_le_curve_weighted_radical W) hMN
    have hx := reciprocal_pow_le_of_level_le n hMN
    have hS := imported_size_root_nonneg (ε := ε) hK (curveWeightedRadical W)
    exact reciprocal_pow_numerator_estimate (Nat.cast_nonneg _) ha0 hab (by positivity) (by positivity) hx hS

end ArithmeticResults
