/- Reading edition
Combines wedge identities over finite fields, constraints on torsion maps and local
estimates for truncated x-coordinates to derive a conditional j-pole bound.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates
public import P.Consequences.C.CyclotomicInversionRamificationBound
public import P.Consequences.T.TorsionDuplicationDiscriminantBound
public import P.Consequences.L.LargeJInvariantModelTransformation

@[expose] public section

namespace ArithmeticResults
namespace JPoleBoundOfTorsionData
open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def alternatingDet {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem add_hom_map_zmod_smul {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem eq_wedge_basis_expansion {p : ℕ} [Fact p.Prime] {a b : Fin 2 → ZMod p} (h : alternatingDet a b ≠ 0)
    (x : Fin 2 → ZMod p) :
    x = (alternatingDet x b / alternatingDet a b) • a + (alternatingDet a x / alternatingDet a b) • b := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  fin_cases i <;> simp [alternatingDet] <;> ring

private theorem exists_smul_of_wedge_eq_zero {p : ℕ} [Fact p.Prime] {a y : Fin 2 → ZMod p} (ha : a ≠ 0)
    (h : alternatingDet a y = 0) : ∃ μ : ZMod p, y = μ • a := by
  unfold alternatingDet at h
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := by
      intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
    refine ⟨y 1 / a 1, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
  · refine ⟨y 0 / a 0, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination h

private theorem vec_mul_twice_of_trace_zero {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hStepError : J.trace = 0) (x : Fin 2 → ZMod p) : (x ᵥ* J) ᵥ* J = (-J.det) • x := by
  rw [Matrix.trace_fin_two] at hStepError
  funext i; fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 1 * J 1 0 + x 0 * J 0 0) * hStepError
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 0 * J 0 1 + x 1 * J 1 1) * hStepError

private theorem wedge_vec_mul_anisotropic_ne_zero {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hIndexJ : IsAnisotropicTraceless J) {x : Fin 2 → ZMod p} (hx : x ≠ 0) : alternatingDet x (x ᵥ* J) ≠ 0 := by
  intro h
  obtain ⟨μ, hμ⟩ := exists_smul_of_wedge_eq_zero hx h
  have h2 := vec_mul_twice_of_trace_zero J hIndexJ.1 x
  rw [hμ, Matrix.smul_vecMul, hμ, smul_smul] at h2
  have h3 : (μ * μ + J.det) • x = 0 := by
    rw [add_smul, h2]; simp
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact hIndexJ.2 μ (by linear_combination h4)
  · exact hx h4

private theorem wedge_vec_mul_eq_mul_det {p : ℕ} (x y : Fin 2 → ZMod p) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    alternatingDet (x ᵥ* M) (y ᵥ* M) = alternatingDet x y * M.det := by
  simp [alternatingDet, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem exists_wedge_scale_of_injective {p : ℕ} [Fact p.Prime] (h : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hinj : Function.Injective h) : ∃ δ : ZMod p, δ ≠ 0 ∧ ∀ x y, alternatingDet (h x) (h y) = δ * alternatingDet x y := by
  set e₀ : Fin 2 → ZMod p := ![1, 0]
  set e₁ : Fin 2 → ZMod p := ![0, 1]
  have hx : ∀ x : Fin 2 → ZMod p, h x = x 0 • h e₀ + x 1 • h e₁ := by
    intro x
    have : x = x 0 • e₀ + x 1 • e₁ := by funext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [this]
    rw [map_add, add_hom_map_zmod_smul, add_hom_map_zmod_smul]
  refine ⟨alternatingDet (h e₀) (h e₁), ?_, ?_⟩
  · intro h0
    have hNonzero : h e₀ ≠ 0 := by
      intro h1
      have := hinj (h1.trans (map_zero h).symm)
      have := congrFun this 0
      simp [e₀] at this
    obtain ⟨μ, hμ⟩ := exists_smul_of_wedge_eq_zero hNonzero h0
    rw [← add_hom_map_zmod_smul] at hμ
    have := congrFun (hinj hμ) 1
    simp [e₀, e₁] at this
  · intro x y
    rw [hx x, hx y]
    simp only [alternatingDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem wedge_scale_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hIndexJ : IsAnisotropicTraceless J) (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (s : ℤˣ)
    (hFRel : ∀ a, f (a ᵥ* J) = (s : ℤ) • (f a ᵥ* J)) (S : AddSubgroup (Fin 2 → ZMod p)) (hS : S ≠ ⊤)
    (hMapLe2 : ∀ a ∈ S, f a ∈ S) (hpPow : ∀ a, f a - a ∈ S ∨ f a + a ∈ S) (t : ZMod p)
    (ht : ∀ a b, alternatingDet (f a) (f b) = t * alternatingDet a b) : t = 1 ∨ t = -1 := by
  have hOff2 : ∀ (k : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → k • a ∈ S := by
    intro k a ha
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha n
  have htop : ∀ a b, a ∈ S → b ∈ S → alternatingDet a b = 0 := by
    intro a b ha hb
    by_contra h
    apply hS
    rw [eq_top_iff]
    intro x _
    rw [eq_wedge_basis_expansion h x]
    exact S.add_mem (hOff2 _ _ ha) (hOff2 _ _ hb)
  obtain ⟨c, hc, μ, hμ, hVanish2⟩ : ∃ c : Fin 2 → ZMod p, c ≠ 0 ∧ ∃ μ : ZMod p, f c = μ • c ∧
      ∀ k : ZMod p, k • (c ᵥ* J) ∈ S → k = 0 := by
    by_cases hS0 : ∃ c ∈ S, c ≠ 0
    · obtain ⟨c, hSRel, hc⟩ := hS0
      obtain ⟨μ, hμ⟩ := exists_smul_of_wedge_eq_zero hc (htop c (f c) hSRel (hMapLe2 c hSRel))
      refine ⟨c, hc, μ, hμ, fun k hk => ?_⟩
      by_contra hkReal
      have : c ᵥ* J ∈ S := by
        have := hOff2 k⁻¹ _ hk
        rwa [smul_smul, inv_mul_cancel₀ hkReal, one_smul] at this
      exact wedge_vec_mul_anisotropic_ne_zero hIndexJ hc (htop c _ hSRel this)
    · push Not at hS0
      have hc : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      have hd : (![1, 0] : Fin 2 → ZMod p) ᵥ* J ≠ 0 := by
        intro h; apply wedge_vec_mul_anisotropic_ne_zero hIndexJ hc; rw [h]; simp [alternatingDet]
      refine ⟨![1, 0], hc, ?_⟩
      rcases hpPow ![1, 0] with h | h
      · refine ⟨1, ?_, ?_⟩
        · have := hS0 _ h; rw [one_smul]; exact sub_eq_zero.mp this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
      · refine ⟨-1, ?_, ?_⟩
        · have := hS0 _ h; rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
  set d := c ᵥ* J with hd
  set σ : ZMod p := ((s : ℤ) : ZMod p) * μ
  have hfd : f d = σ • d := by
    rw [hd, hFRel, hμ, Matrix.smul_vecMul, ← Int.cast_smul_eq_zsmul (ZMod p), smul_smul]
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hpPow d with h | h
    · left
      have : (σ - 1) • d ∈ S := by rwa [sub_smul, one_smul, ← hfd]
      exact sub_eq_zero.mp (hVanish2 _ this)
    · right
      have : (σ + 1) • d ∈ S := by rwa [add_smul, one_smul, ← hfd]
      exact eq_neg_of_add_eq_zero_left (hVanish2 _ this)
  have hcd := wedge_vec_mul_anisotropic_ne_zero hIndexJ hc
  have htμ : t = μ * σ := by
    have := ht c d
    rw [hμ, hfd] at this
    unfold alternatingDet at this hcd
    simp only [Pi.smul_apply, smul_eq_mul] at this
    apply mul_right_cancel₀ hcd
    linear_combination -this
  have hSqrtLe4 : ((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p) = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have hMuUpper : μ * μ = 1 := by
    have : σ * σ = (((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p)) * (μ * μ) := by simp only [σ]; ring
    rw [hSqrtLe4, one_mul, hσ2] at this; exact this.symm
  have : t = (s : ℤ) := by
    rw [htμ]; simp only [σ]; linear_combination ((s : ℤ) : ZMod p) * hMuUpper
  rcases Int.units_eq_one_or s with h | h <;> simp [h] at this <;> simp [this]


private theorem alternating_det_scaled_vec_mul {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    alternatingDet (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * alternatingDet x y * M.det := by
  simp [alternatingDet, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem exists_additive_lift_through_torsion_basis {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem exists_admissible_params2 (p : ℕ) (hp : p.Prime) (hPow20 : 20 ≤ p) :
    ∃ n s k, admissibleParams p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold admissibleParams
  have hAuxBound : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hTLe : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hTLe with hTLe | hTLe
  · rcases hAuxBound with hAuxBound | hAuxBound | hAuxBound | hAuxBound
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases hAuxBound with hAuxBound | hAuxBound | hAuxBound | hAuxBound
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (mappedPoly : WeierstrassCurve K)

private theorem truncated_x_size_zero (h : LocalBInvariantConditions v mappedPoly) : truncatedXSize v mappedPoly 0 = 1 := by
  have : √(v mappedPoly.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [truncatedXSize, this]

private theorem truncated_x_size_bounds (h : LocalBInvariantConditions v mappedPoly) (P : mappedPoly.toAffine.Point) :
    √(v mappedPoly.b₈) ≤ truncatedXSize v mappedPoly P ∧ truncatedXSize v mappedPoly P ≤ 1 ∧ 0 < truncatedXSize v mappedPoly P := by
  have hAuxBound : 0 < v mappedPoly.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v mappedPoly.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr hAuxBound).trans_le (le_max_right _ _)

variable (hL : TruncatedXAdditionLaw) (hWitness : IsNonarchimedean v) (h : LocalBInvariantConditions v mappedPoly)
include hL hWitness h

private theorem truncated_x_size_add_of_right_eq_one (P Q : mappedPoly.toAffine.Point) (hQ : truncatedXSize v mappedPoly Q = 1) :
    truncatedXSize v mappedPoly (P + Q) = truncatedXSize v mappedPoly P := by
  obtain ⟨hs, hs1, hs0⟩ := truncated_x_size_bounds v mappedPoly h P
  have hDistEq := hL K v mappedPoly hWitness h P Q _ 1 rfl hQ.symm
  have hAuxBound : v mappedPoly.b₈ / (truncatedXSize v mappedPoly P * 1) ≤ truncatedXSize v mappedPoly P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left hAuxBound, mul_one] at hDistEq
  have hm : truncatedXSize v mappedPoly (P + Q) ∈
      ({truncatedXSize v mappedPoly (P + Q), truncatedXSize v mappedPoly (P - Q)} : Multiset ℝ) := by simp
  rw [hDistEq] at hm
  simpa using hm

private theorem truncated_x_size_neg2 (Q : mappedPoly.toAffine.Point) :
    truncatedXSize v mappedPoly (-Q) = truncatedXSize v mappedPoly Q := by
  obtain ⟨hs, hs1, hs0⟩ := truncated_x_size_bounds v mappedPoly h Q
  have hDistEq := hL K v mappedPoly hWitness h 0 Q 1 _ (truncated_x_size_zero v mappedPoly h).symm rfl
  have hAuxBound : v mappedPoly.b₈ / (1 * truncatedXSize v mappedPoly Q) ≤ 1 * truncatedXSize v mappedPoly Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left hAuxBound, one_mul] at hDistEq
  have hm : truncatedXSize v mappedPoly (0 - Q) ∈
      ({truncatedXSize v mappedPoly (0 + Q), truncatedXSize v mappedPoly (0 - Q)} : Multiset ℝ) := by simp
  rw [hDistEq] at hm
  simpa using hm

private theorem truncated_x_size_add_or_sub_eq_one (P Q : mappedPoly.toAffine.Point) (hPQ :
    truncatedXSize v mappedPoly P = truncatedXSize v mappedPoly Q) :
    truncatedXSize v mappedPoly (P + Q) = 1 ∨ truncatedXSize v mappedPoly (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := truncated_x_size_bounds v mappedPoly h P
  have hDistEq := hL K v mappedPoly hWitness h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at hDistEq
  have hm : (1 : ℝ) ∈ ({1, max (truncatedXSize v mappedPoly P * truncatedXSize v mappedPoly P)
      (v mappedPoly.b₈ / (truncatedXSize v mappedPoly P * truncatedXSize v mappedPoly P))} : Multiset ℝ) := by simp
  rw [← hDistEq] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem galois_action_x_rep_zero (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    (galoisAction W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : GeometricPoints W) = 0 from rfl, map_zero]
    simp
  | some h => simp [galoisAction, WeierstrassCurve.Affine.Point.map_some]

end JPoleBoundOfTorsionData

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

open JPoleBoundOfTorsionData in
theorem j_pole_bound_of_torsion_data : JPoleBoundOfTorsionData := by
  intro hL hCoverSupport hTB hGalois hTheta18 hWeil hMod F _ _ W p w hΔ hp hp20 hd hN hw
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hOrdPPos : 0 < projectiveVanishingOrder w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold projectiveVanishingOrder; omega
  have hp1 : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith [hp.one_lt]
  by_cases hj : 0 ≤ projectiveVanishingOrder w (jInv2 W)
  · nlinarith
  push Not at hj
  obtain ⟨v, hWitness, hFamily6, hRam⟩ := CyclotomicInversionBounds.exists_abs_with_cyclotomic_ramification_bound w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with hNSpec
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [hNSpec]; exact_mod_cast this
  have hj0 : jInv2 W ≠ 0 := by
    intro h; rw [h] at hj; simp [projectiveVanishingOrder] at hj
  have hvAux4 : v (algebraMap F _ (jInv2 W)) = N ^ (-projectiveVanishingOrder w (jInv2 W)) := hFamily6 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-projectiveVanishingOrder w (p : F)) := by
    rw [← hFamily6 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have hValJGt : 1 < v (algebraMap F _ (jInv2 W)) := by rw [hvAux4]; exact one_lt_zpow₀ hN1 (by omega)
  by_contra hcon
  push Not at hcon
  obtain ⟨hExponentPos, hLeMul3, r, hDiscNeZero, hu2, growthLabelNode, hEvalNeZero4, e, he⟩ :=
      LargeJModel.exists_variable_change_of_one_lt_j_inv hCoverSupport v hWitness W hΔ hValJGt
  have hoff : ∃ T : GeometricPoints hExponentPos, p • T = 0 ∧
      truncatedXSize v (hExponentPos.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    have h := TorsionDuplicationBound.prime_pow_le_discr_pow_of_torsion hTB v hWitness hExponentPos hDiscNeZero
        growthLabelNode p (by omega) imported_bound_spec
    have hValDelta : v (algebraMap F (AlgebraicClosure F) hExponentPos.Δ) = N ^ (projectiveVanishingOrder w (jInv2 W)) := by
      rw [eq_inv_of_mul_eq_one_left hEvalNeZero4, hvAux4, _root_.zpow_neg, inv_inv]
    rw [hvp, hValDelta, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    nlinarith
  obtain ⟨ten_pow_eight_le_T, hNsmulZero, hT0⟩ := hoff
  set mappedPoly := hExponentPos.baseChange (AlgebraicClosure F) with hWAux
  have hx : ∀ X : GeometricPoints W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ hLeMul3 := by
    intro X hX
    have h := he (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) hLeMul3 ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, truncatedXSize v mappedPoly (e.symm (galoisAction W σ P)) = truncatedXSize v mappedPoly (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have hSigmaP : galoisAction W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [galoisAction, WeierstrassCurve.Affine.Point.map_some] at h
    have hSigmaX : (e.symm (galoisAction W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ hSigmaP, hx _ hP, galois_action_x_rep_zero, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold truncatedXSize
    rw [hSigmaX, hσ]
  obtain ⟨hCancel3, J, hbAux, hIndexJ, hcomm⟩ := hN
  obtain ⟨n, s, k, hIter⟩ := exists_admissible_params2 p hp hp20
  obtain ⟨κ, hκ⟩ := hTheta18 n hIter.1
  obtain ⟨ρ, hρ⟩ := hWeil p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, hCongr3, -⟩ := hMod _ _ hc
  obtain ⟨eg, hAtZero3, ζ, hbg, -, hζ, hact⟩ := hGalois F W p n s k κ ρ ι τ μ hΔ (by omega) hIter hκ hρ hCongr3
  have hCharPow : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  have hpm1 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      σ ζ = ζ ∨ σ ζ * ζ = 1 := by
    intro σ hσ
    obtain ⟨t, g, hSigmaZeta, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := exists_additive_lift_through_torsion_basis hCancel3 hbAux.1 hbAux.2 hCancel3 (galoisAction W σ)
    obtain ⟨h, hh⟩ := exists_additive_lift_through_torsion_basis eg hbg.1 hbg.2 hCancel3 (AddMonoidHom.id _)
    have hInjective24 : Function.Injective h := fun a b hab => hbAux.1 (by
      have h1 := hh a; have h2 := hh b; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [← h1, ← h2, hab])
    obtain ⟨δ, hδ, hDeltaStep⟩ := exists_wedge_scale_of_injective h hInjective24
    have hhf : ∀ a, h (f a) = ![h a 0, t * h a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      have h1 := hh (f a); have h2 := hh a; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [h1, hf, ← h2, hg]
    have ht : ∀ a b, alternatingDet (f a) (f b) = t * alternatingDet a b := by
      intro a b
      have h1 := hDeltaStep (f a) (f b)
      rw [hhf, hhf, alternating_det_scaled_vec_mul, hDeltaStep a b, Matrix.SpecialLinearGroup.det_coe, mul_one] at h1
      apply mul_left_cancel₀ hδ
      linear_combination -h1
    obtain ⟨sg, hsg⟩ := hcomm σ
    have hFRel : ∀ a, f (a ᵥ* J) = (sg : ℤ) • (f a ᵥ* J) := by
      intro a
      apply hbAux.1
      rw [hf, map_zsmul]
      exact hsg a (f a) (hf a).symm
    let S : AddSubgroup (Fin 2 → ZMod p) :=
      { carrier := {a | truncatedXSize v mappedPoly (e.symm (hCancel3 a)) = 1}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add] at *
          rw [truncated_x_size_add_of_right_eq_one v mappedPoly hL hWitness growthLabelNode _ _ hb, ha]
        zero_mem' := by simp [truncated_x_size_zero v mappedPoly growthLabelNode]
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq, map_neg] at *
          rw [truncated_x_size_neg2 v mappedPoly hL hWitness growthLabelNode, ha] }
    have hMemS : ∀ a, a ∈ S ↔ truncatedXSize v mappedPoly (e.symm (hCancel3 a)) = 1 := fun a => Iff.rfl
    have hS : S ≠ ⊤ := by
      obtain ⟨a, ha⟩ := hbAux.2 (e ten_pow_eight_le_T) (by rw [← map_nsmul, hNsmulZero, map_zero])
      intro htop
      have : a ∈ S := htop ▸ AddSubgroup.mem_top a
      rw [hMemS, ha, e.symm_apply_apply] at this
      exact hT0 this
    have hMapLe2 : ∀ a ∈ S, f a ∈ S := by
      intro a ha
      rw [hMemS] at ha ⊢
      rw [hf, hinv σ hσ, ha]
    have hpPow : ∀ a, f a - a ∈ S ∨ f a + a ∈ S := by
      intro a
      have heq : truncatedXSize v mappedPoly (e.symm (hCancel3 (f a))) = truncatedXSize v mappedPoly (e.symm (hCancel3 a)) := by
        rw [hf, hinv σ hσ]
      rcases truncated_x_size_add_or_sub_eq_one v mappedPoly hL hWitness growthLabelNode _ _ heq with h1 | h1
      · right; rw [hMemS, map_add, map_add]; exact h1
      · left; rw [hMemS, map_sub, map_sub]; exact h1
    rcases wedge_scale_eq_one_or_neg_one hIndexJ f sg hFRel S hS hMapLe2 hpPow t ht with rfl | rfl
    · left; rw [hSigmaZeta, ZMod.val_one, pow_one]
    · right
      rw [hSigmaZeta, ← pow_succ]
      have hdvd : p ∣ (-1 : ZMod p).val + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [ZMod.natCast_val, ZMod.cast_id', id]
        ring
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, hCharPow, one_pow]
  have h1 := hRam ζ hCharPow hζ1 hpm1
  have h2 := CyclotomicInversionBounds.vanishing_order_prime_le_finrank w p hp
  omega

end ArithmeticResults
