/- Reading edition
Uses Fricke differences and modular stabilizers to show that inertia fixing an embedding
has scalar sixth power away from 6p whenever j is integral.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient
public import P.Consequences.C.CMFrobeniusConjugacyModP
public import P.Consequences.F.FrameDeterminantIndependence
import P.Consequences.L.LatticeInvariantsAsEisenstein
import P.Consequences.C.ConstantOrbitProductsOfWpRatios
import P.Consequences.O.OrbitPolynomialQExpansionIntegrality
import P.Consequences.S.SmallFamilyMatrixAgreementRigidity
import P.Consequences.M.ModularInvariantPolynomialWrappers
import P.Consequences.J.JInvariantCorePropertiesBundle
import P.Consequences.M.ModularJSurjectivityAndOrbits

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section ChartDerivations

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
  {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {isAction_right : L} {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

private lemma stabilizer_sixth_pow_eq_sign {c : ℕ} {U : SL(2, ℤ)}
    (hU : U ∈ ellipticStabilizer c) : U ^ 6 = 1 ∨ U ^ 6 = -1 := by
  unfold ellipticStabilizer at hU
  split_ifs at hU <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hU <;>
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit [Fact p.Prime] in
private lemma map_fricke_difference_ratio (hTauIdent : ι isAction_right = modularJ τ) (hξ : ∀ k b, ι (ξ k b) = frickeFunction k p b τ)
    (hj : modularJ τ ≠ 0) (hj1 : modularJ τ - 1728 ≠ 0) (a b : Fin 2 → ZMod p) :
    ι ((ξ 0 a - ξ 0 b) ^ 12 / (isAction_right ^ 4 * (isAction_right - 1728) ^ 6)) = wpDifferenceRatio p a b τ := by
  have hD := latticeDisc_ne_zero τ
  have hIndexJ : modularJ τ = latticeC4 τ ^ 3 / latticeDiscriminant τ := (j_invariant_core_properties.2.2.2 τ).symm
  have hJ1 : modularJ τ - 1728 = latticeC6 τ ^ 2 / latticeDiscriminant τ := by
    rw [hIndexJ, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [latticeDiscriminant]
    ring
  have h4 : latticeC4 τ ≠ 0 := by
    intro h
    apply hj
    rw [hIndexJ, h]
    simp
  have h6 : latticeC6 τ ≠ 0 := by
    intro h
    apply hj1
    rw [hJ1, h]
    simp
  rw [map_div₀, map_pow, map_sub, hξ, hξ, map_mul, map_pow, map_pow, map_sub, hTauIdent, map_ofNat, hJ1,
    hIndexJ]
  simp only [frickeFunction, wpDifferenceRatio]
  field_simp

private lemma inertia_mul_vec_eq_self_or_neg (hζ : IsPrimitiveRoot ζ p) (hOrderWSixP : projectiveVanishingOrder w (6 * p : L) = 0)
    (hTauIdent : ι isAction_right = modularJ τ) (hj0 : w.valuation L isAction_right = 1) (hj1 : w.valuation L (isAction_right - 1728) = 1)
    (hξ : ∀ k b, ι (ξ k b) = frickeFunction k p b τ) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hSigma13 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) (a : Fin 2 → ZMod p) : M *ᵥ a = a ∨ M *ᵥ a = -a := by
  rcases eq_or_ne a 0 with rfl | ha
  · left
    simp
  by_contra hNonzero
  push Not at hNonzero
  set b := M *ᵥ a with hb
  have hNonneg6 : b ≠ 0 := hM a ha
  have hvAux6 := (valuations_eq_one_of_order_six_mul_eq_zero w (Fact.out : p.Prime).ne_zero hOrderWSixP).2.2
  have hjSpec : isAction_right ≠ 0 := by
    rintro rfl
    simp at hj0
  have hjSub1728NeZero : isAction_right - 1728 ≠ 0 := by
    intro h
    rw [h] at hj1
    simp at hj1
  have hj : modularJ τ ≠ 0 := by
    rw [← hTauIdent]
    exact (map_ne_zero ι).2 hjSpec
  have hOneAux2 : modularJ τ - 1728 ≠ 0 := by
    rw [← hTauIdent, ← map_ofNat ι 1728, ← map_sub]
    exact (map_ne_zero ι).2 hjSub1728NeZero
  have hden : w.valuation L (isAction_right ^ 4 * (isAction_right - 1728) ^ 6) = 1 := by
    rw [map_mul, map_pow, map_pow, hj0, hj1]
    simp
  set u : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L :=
    fun x => (ξ 0 x.1 - ξ 0 x.2) ^ 12 / (isAction_right ^ 4 * (isAction_right - 1728) ^ 6) with hu
  have hVal2 : ∀ x, w.valuation L (u x) = w.valuation L (ξ 0 x.1 - ξ 0 x.2) ^ 12 := by
    intro x
    simp only [hu]
    rw [map_div₀, hden, div_one, map_pow]
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (u x) ≤ 1 := by
    intro x h₁ h₂
    have i₁ := frickeValue_integral hζ hOrderWSixP hTauIdent hj0.le hξ 0 h₁
    have i₂ := frickeValue_integral hζ hOrderWSixP hTauIdent hj0.le hξ 0 h₂
    rw [hVal2]
    exact pow_le_one' ((Valuation.map_sub _ _ _).trans (max_le i₁ i₂)) _
  obtain ⟨s, k, m, c, y, hbs, hk, hs, -, hy, hCoeff3, hProdBound⟩ :=
    wp_ratio_orbit_product_constant (orbit_polynomial_integral exists_polynomial_in_j)
      j_surjective_and_orbits p b a hNonneg6 ha hNonzero.1 hNonzero.2
  obtain ⟨y', hyPrimeSpec3, rfl⟩ :=
    Subring.mem_map.1 (cyclotomic_le_integer_map (ι := ι) (w := w) hζ hy)
  have hyValLeOne : w.valuation L y' ≤ 1 := hyPrimeSpec3
  set U : L := (∏ x ∈ s, (p : L) ^ 24 * u x) ^ k with hU
  have hMapU3 : ι U = c := by
    rw [← hProdBound τ, hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (map_fricke_difference_ratio hTauIdent hξ hj hOneAux2 x.1 x.2)
  have hUy : U * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, hMapU3, hCoeff3, map_pow, map_natCast])
  have hControl4 : 1 ≤ w.valuation L U := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) hUy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, hvAux6, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt hyValLeOne).ne h
  have hvU : w.valuation L U = (∏ x ∈ s, w.valuation L (u x)) ^ k := by
    rw [hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, hvAux6, one_pow, one_mul]
  have hunit : w.valuation L (u (b, a)) = 1 := by
    refine le_antisymm (hint (b, a) hNonneg6 ha) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w.valuation L (u x) < 1 := by
      rw [← Finset.mul_prod_erase s _ hbs]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvU] at h
    exact absurd hControl4 (not_le.2 h)
  have hsep : w.valuation L (ξ 0 b - ξ 0 a) = 1 := by
    rw [hVal2] at hunit
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 hunit
  have hApprox2 := hσ _ (frickeValue_integral hζ hOrderWSixP hTauIdent hj0.le hξ 0 ha)
  rw [hSigma13, hsep] at hApprox2
  exact lt_irrefl _ hApprox2

end ChartDerivations

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem frame_s_pow_six_scalar_of_inertia (f : Frame W p L) (hp : 1000 ≤ p) (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L)
    (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (hw : projectiveVanishingOrder w (6 * p : L) = 0)
    (hValAux3 : 0 ≤ projectiveVanishingOrder w (a (jInv2 W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) :
    IsScalarMatrix (f.S s a ^ 6) := by
  have hSeventh : 7 ≤ p := by omega
  set M := f.S s a with hMDef
  set isAction_right := a (jInv2 W) with hjSpec
  have hTauIdent : f.ι isAction_right = modularJ (f.τ a) := f.invariant a
  have hSigma13 : ∀ k b, (s : L →+* L) (f.ξ a k b) = f.ξ a k (M *ᵥ b) := fun k b => by
    have h := f.xi_apply_galois s a k b
    rw [hsa] at h
    exact h
  have hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0 := fun b hb h0 => by
    apply hb
    have := congrArg (M.adjugate *ᵥ ·) h0
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (frame_s_det_ne_zero f s a)
  have hValuationAux13 : w.valuation L isAction_right ≤ 1 := by
    unfold projectiveVanishingOrder at hValAux3
    by_cases h0 : w.valuation L isAction_right = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at hValAux3
      exact hValAux3
  have hMapIdentity : ∀ g U : SL(2, ℤ), U ^ 6 = 1 ∨ U ^ 6 = -1 →
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) → IsScalarMatrix (M ^ 6) := by
    intro g U hUpperBound26 hMU
    have hMapEq12 : ∀ X : SL(2, ℤ), (X.1.map ((↑) : ℤ → ZMod p)) ^ 6 = (X ^ 6).1.map (↑) := fun X => by
      rw [Matrix.SpecialLinearGroup.coe_pow]
      exact (map_pow (Int.castRingHom (ZMod p)).mapMatrix X.1 6).symm
    rw [hMU, hMapEq12, conj_pow]
    rcases hUpperBound26 with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · have e : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
        exact (map_neg (Int.castRingHom (ZMod p)).mapMatrix 1).trans (by rw [map_one])
      exact ⟨-1, by rw [h, mul_neg, mul_one, neg_mul, mul_inv_cancel, e]; simp⟩
  by_cases h0 : w.valuation L isAction_right < 1
  · obtain ⟨g, U, hU, hMU⟩ := frobenius_conj_stabilizer_at_cm hSeventh f.root hw hTauIdent (f.compat12 a)
      (c := 0) (Or.inl rfl) (by simpa using h0) hs hSigma13 hM
    exact hMapIdentity g U (stabilizer_sixth_pow_eq_sign hU) hMU
  by_cases h1 : w.valuation L (isAction_right - 1728) < 1
  · obtain ⟨g, U, hU, hMU⟩ := frobenius_conj_stabilizer_at_cm hSeventh f.root hw hTauIdent (f.compat12 a)
      (c := 1728) (Or.inr rfl) (by simpa using h1) hs hSigma13 hM
    exact hMapIdentity g U (stabilizer_sixth_pow_eq_sign hU) hMU
  have hj0 : w.valuation L isAction_right = 1 := le_antisymm hValuationAux13 (not_lt.1 h0)
  have h1728 : w.valuation L (1728 : L) ≤ 1 := by
    have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
      simpa using w.valuation_le_one (K := L) (n : 𝓞 L)
    exact_mod_cast hn 1728
  have hj1 : w.valuation L (isAction_right - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hValuationAux13 h1728)) (not_lt.1 h1)
  have hpPow := inertia_mul_vec_eq_self_or_neg f.root hw hTauIdent hj0 hj1 (f.compat12 a) hs hSigma13 hM
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := matrix_agreement_rigidity p {1, -1} M 1 hSeventh hμ fun b => by
    rcases hpPow b with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, by rw [hMU, hU]; simp⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨1, by rw [hMU]; norm_num⟩

end ArithmeticResults.DegreeTheory
