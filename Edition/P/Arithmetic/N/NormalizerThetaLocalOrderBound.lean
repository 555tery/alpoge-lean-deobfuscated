/- Reading edition
Combines a nonarchimedean modular value estimate with a normalizer theta hypothesis to
derive a local order bound using cyclotomic integrality.
-/

module
public import P.Arithmetic.A.AveragedThetaValueStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults IsDedekindDomain NumberField UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

section ValuationPowerRelation

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem projective_vanishing_order_mul6 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder w (x * y) = projectiveVanishingOrder w x + projectiveVanishingOrder w y := by
  simp only [projectiveVanishingOrder, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem projective_vanishing_order_pow4 (x : L) (n : ℕ) : projectiveVanishingOrder w (x ^ n) = n * projectiveVanishingOrder w x := by
  simp only [projectiveVanishingOrder, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem projective_vanishing_order_div {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder w (x / y) = projectiveVanishingOrder w x - projectiveVanishingOrder w y := by
  simp only [projectiveVanishingOrder, map_div₀]
  rw [WithZero.log_div ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem projective_vanishing_order_zero : projectiveVanishingOrder w (0 : L) = 0 := by
  simp [projectiveVanishingOrder]

private theorem projective_vanishing_order_nat_cast_nonneg2 (n : ℕ) : 0 ≤ projectiveVanishingOrder w (n : L) := by
  have h1 : w.valuation L (n : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (n : 𝓞 L)
    simpa using this
  unfold projectiveVanishingOrder
  by_cases h0 : w.valuation L (n : L) = 0
  · simp [h0]
  · have := (WithZero.log_le_iff_le_exp h0 (a := (0 : ℤ))).mpr (by simpa using h1)
    omega

private theorem neg_order_le_three_mul_max {y C D : L} (hy : y ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3) :
    -projectiveVanishingOrder w y ≤ 3 * max (-projectiveVanishingOrder w C) (-projectiveVanishingOrder w D) := by
  have hy' := (Valuation.ne_zero_iff (w.valuation L)).mpr hy
  have hC' := (Valuation.ne_zero_iff (w.valuation L)).mpr hC
  have hD' := (Valuation.ne_zero_iff (w.valuation L)).mpr hD
  have hmono : Monotone (WithZero.exp : ℤ → WithZero (Multiplicative ℤ)) := fun a b hab => WithZero.exp_le_exp.mpr hab
  simp only [projectiveVanishingOrder, neg_neg]
  rw [WithZero.log_le_iff_le_exp hy', show (3 : ℤ) * max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) = (3 : ℕ) • max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) by simp, WithZero.exp_nsmul, hmono.map_max,
    WithZero.exp_log hC', WithZero.exp_log hD']
  exact h

end ValuationPowerRelation

section Transport

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem valuation_cube_bound_of_adic_bound (hb : (1 : NNReal) < 2) {y C D : L}
    (h : w.adicAbv hb y ≤ max (w.adicAbv hb C) (w.adicAbv hb D) ^ 3) :
    w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3 := by
  have hm := WithZeroMulInt.toNNReal_strictMono hb
  rw [← hm.le_iff_le, map_pow, hm.monotone.map_max]
  have h' : ((w.adicAbvDef hb y : NNReal) : ℝ) ≤
      ((max (w.adicAbvDef hb C) (w.adicAbvDef hb D) ^ 3 : NNReal) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h'

private theorem exists_nonarchimedean_on_field_range (ι : L →+* ℂ) (A : AbsoluteValue L ℝ) (hA : IsNonarchimedean A) :
    ∃ v : AbsoluteValue ι.fieldRange ℝ, IsNonarchimedean v ∧
      ∀ t, v (ι.rangeRestrictFieldEquiv t) = A t := by
  let e := ι.rangeRestrictFieldEquiv
  refine ⟨{ toFun := fun a => A (e.symm a)
            map_mul' := fun a b => by simp
            nonneg' := fun a => A.nonneg _
            eq_zero' := fun a => by simp
            add_le' := fun a b => by simpa using A.add_le (e.symm a) (e.symm b) }, ?_, ?_⟩
  · intro a b
    simpa using hA (e.symm a) (e.symm b)
  · intro t
    simp [e]

omit [NumberField L] in
private theorem exists_integral_cyclotomic_preimage {p : ℕ} [Fact p.Prime] (ι : L →+* ℂ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {c : ℂ} (hc : c ∈ cyclotomicIntegers p) :
    ∃ r : 𝓞 L, ι (algebraMap (𝓞 L) L r) = c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hle : cyclotomicIntegers p ≤ (ι.comp (algebraMap (𝓞 L) L)).range := by
    unfold cyclotomicIntegers
    rw [Subring.closure_le, Set.singleton_subset_iff]
    have hι := hζ.map_of_injective ι.injective
    have hPowBound8 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one hPowBound8
    refine ⟨hζ.toInteger ^ i, ?_⟩
    simp only [RingHom.comp_apply, map_pow, ← hi]
    rfl
  obtain ⟨r, hr⟩ := hle hc
  exact ⟨r, hr⟩

end Transport

private theorem normalizer_sum_eta_theta {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) :
    averageOverNormalizer ρ J (etaTwist κ s τ) x = ModularForm.eta τ ^ s * averageOverNormalizer ρ J (thetaComponent κ τ) x := by
  simp only [averageOverNormalizer, Finset.sum_apply, tensorAction, etaTwist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => by ring

theorem normalizer_order_bound_of_modular : NonarchimedeanBoundAssembly := by
  intro hLocalIdeal hPAux2 F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp hT hS hW hcyc hz w x
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ι, τ, μ, hCongr3, hCoordMapEq2⟩ := hz
  obtain ⟨g, hg, hCoeffBound⟩ := hPAux2 p n s k κ ρ J x hp hT hS hW
  have hk : 2 * k = s + 3 := by rcases hT with ⟨-, -, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ <;> rfl
  have hDeltaMapNe : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).mpr hΔ
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases hzx : z x = 0
  · rw [hzx, zero_pow (by norm_num), zero_div, projective_vanishing_order_zero]
    have h1 := projective_vanishing_order_nat_cast_nonneg2 w p
    have h2 := min_le_left (0 : ℤ) (projectiveVanishingOrder w (algebraMap F L (jInv2 W)))
    omega
  have hDiscFormula : ι (algebraMap F L W.Δ) = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h1
    rw [hCongr3.2.1, hCongr3.2.2] at h1
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    linear_combination h1 / 1728
  have hy : ι ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) = μ ^ (12 * 3) * g τ := by
    have hd : ModularForm.discriminant τ = ModularForm.eta τ ^ 24 := rfl
    have hden : μ ^ 12 * ModularForm.eta τ ^ 24 ≠ 0 := by
      rw [← hd, ← hDiscFormula]
      exact (map_ne_zero ι).mpr hDeltaMapNe
    have hμ : (μ ^ k) ^ 24 = (μ ^ 12) ^ s * μ ^ 36 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, map_natCast, hCoordMapEq2, normalizer_sum_eta_theta, hDiscFormula, hd,
      hg, div_eq_iff (pow_ne_zero _ hden), mul_pow, mul_pow, hμ]
    ring
  have hb : (1 : NNReal) < 2 := by norm_num
  obtain ⟨v, hWitness, hValE⟩ := exists_nonarchimedean_on_field_range ι (w.adicAbv hb) (w.isNonarchimedean_adicAbv hb)
  have hcoe : ∀ t, ((ι.rangeRestrictFieldEquiv t : ι.fieldRange) : ℂ) = ι t := fun t => rfl
  obtain ⟨hRangeBound7, -⟩ := hLocalIdeal p 3 g ι.fieldRange v τ μ (ι.rangeRestrictFieldEquiv (algebraMap F L W.c₄ ^ 3))
    (ι.rangeRestrictFieldEquiv (algebraMap F L W.Δ)) (Fact.out : p.Prime).one_lt.le hWitness hCongr3.1
    (by rw [hcoe, map_pow, hCongr3.2.1]; ring) (by rw [hcoe, hDiscFormula]) (by
      intro γ i
      obtain ⟨r, hr⟩ := exists_integral_cyclotomic_preimage ι (IsCyclotomicExtension.zeta_spec p F L) (hCoeffBound γ i)
      refine ⟨ι.rangeRestrictFieldEquiv (algebraMap _ L r), by rw [hcoe, hr], ?_⟩
      rw [hValE, HeightOneSpectrum.adicAbv_of_algebraMap]
      exact w.intAdicAbv_le_one hb r)
  have hle := hRangeBound7 (ι.rangeRestrictFieldEquiv ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s))
    (by rw [hcoe, hy])
  rw [hValE, hValE, hValE] at hle
  have hV := valuation_cube_bound_of_adic_bound w hb hle
  have hyNeZero : (p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ hDeltaMapNe)
  have hyBound : projectiveVanishingOrder w ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) =
      144 * projectiveVanishingOrder w (p : L) + 24 * projectiveVanishingOrder w (z x) - s * projectiveVanishingOrder w (algebraMap F L W.Δ) := by
    rw [projective_vanishing_order_div w (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ hDeltaMapNe),
      projective_vanishing_order_mul6 w (pow_ne_zero _ hpL) (pow_ne_zero _ hzx), projective_vanishing_order_pow4, projective_vanishing_order_pow4, projective_vanishing_order_pow4]
    push_cast
    ring
  have hOpenEmbedding : projectiveVanishingOrder w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k)) =
      24 * projectiveVanishingOrder w (z x) - (s + 3) * projectiveVanishingOrder w (algebraMap F L W.Δ) := by
    rw [projective_vanishing_order_div w (pow_ne_zero _ hzx) (pow_ne_zero _ hDeltaMapNe), projective_vanishing_order_pow4, projective_vanishing_order_pow4, hk]
    push_cast
    ring
  rw [hOpenEmbedding]
  by_cases hcFour : W.c₄ = 0
  · have hj : projectiveVanishingOrder w (algebraMap F L (jInv2 W)) = 0 := by
      simp [jInv2, hcFour, projective_vanishing_order_zero]
    have h0 : w.valuation L (algebraMap F L W.c₄ ^ 3) = 0 := by simp [hcFour]
    rw [h0, max_eq_right zero_le, ← max_self (w.valuation L (algebraMap F L W.Δ))] at hV
    have h := neg_order_le_three_mul_max w hyNeZero hDeltaMapNe hDeltaMapNe hV
    rw [hyBound, max_self] at h
    rw [hj, min_self]
    linarith
  · have hC4Map : algebraMap F L W.c₄ ≠ 0 := (map_ne_zero _).mpr hcFour
    have hj : projectiveVanishingOrder w (algebraMap F L (jInv2 W)) =
        3 * projectiveVanishingOrder w (algebraMap F L W.c₄) - projectiveVanishingOrder w (algebraMap F L W.Δ) := by
      rw [jInv2, map_div₀, map_pow, projective_vanishing_order_div w (pow_ne_zero _ hC4Map) hDeltaMapNe, projective_vanishing_order_pow4]
      push_cast
      ring
    have h := neg_order_le_three_mul_max w hyNeZero (pow_ne_zero _ hC4Map) hDeltaMapNe hV
    rw [hyBound, projective_vanishing_order_pow4, max_neg_neg] at h
    rw [hj]
    push_cast at h
    rcases min_cases (3 * projectiveVanishingOrder w (algebraMap F L W.c₄)) (projectiveVanishingOrder w (algebraMap F L W.Δ)) with h1 | h1 <;>
      rcases min_cases (0 : ℤ) (3 * projectiveVanishingOrder w (algebraMap F L W.c₄) - projectiveVanishingOrder w (algebraMap F L W.Δ))
        with h2 | h2 <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end ArithmeticCore.ExtendedVars.RationalPlaces
