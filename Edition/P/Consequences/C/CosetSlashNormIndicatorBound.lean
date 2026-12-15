/- Reading edition
Bounds φ(M)·2M times the squared norm of a Γ0(M)-invariant weight-two function slashed by
a coset representative by a sum of indicator-weighted squared norms over matrices with
large imaginary part.
-/

module
public import P.Consequences.G.GammaZeroProductMembership
public import P.Consequences.U.UnitMultipleResidueClassCounting
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace ArithmeticResults

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem slash_norm_sq_le_tsum_indicator {M : ℕ} (hM : 1 ≤ M) (f : ℍ → ℂ)
    (hf : ∀ γ ∈ Gamma0 M, f ∣[(2 : ℤ)] γ = f) (S : Set SL(2, ℤ))
    (hS : ∀ c d : ℤ, IsCoprime c d → ∃ γ ∈ S, γ 1 0 = c ∧ γ 1 1 = d)
    (σ : SL(2, ℤ) ⧸ Gamma0 M) (τ : ℍ)
    (hτ : ∀ c d : ℤ, ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧
      v.1 ≡ c [ZMOD M] ∧ v.2 ≡ d [ZMOD M] ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im) :
    (M.totient * (2 * M) : ℝ≥0∞) * ‖(f ∣[(2 : ℤ)] (σ.out)⁻¹) τ‖ₑ ^ 2 ≤
      ∑' p : ℕ × S, {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
          ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ := by
  classical
  set x := ‖(f ∣[(2 : ℤ)] (σ.out)⁻¹) τ‖ₑ ^ 2
  have hcd : IsCoprime (((σ.out)⁻¹ : SL(2, ℤ)) 1 0) (((σ.out)⁻¹ : SL(2, ℤ)) 1 1) :=
    Matrix.SpecialLinearGroup.isCoprime_row _ 1
  obtain ⟨T, hTcard, hT⟩ := exists_large_finset_in_unit_multiple_classes (n := 2 * M) hM hcd
    (fun v => v ≠ 0 ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im)
    (fun c d => by
      obtain ⟨s, hs, hSqrtPos⟩ := hτ c d
      exact ⟨s, hs, fun v hWitness => by
        obtain ⟨h0, h1, h2, h3⟩ := hSqrtPos v hWitness
        exact ⟨⟨h0, h3⟩, h1, h2⟩⟩)
  choose hActionData hGamma13 hGamma hGamma2 using hS
  have hgPos : ∀ v ∈ T, 0 < Int.gcd v.1 v.2 := by
    intro v hWitness
    rw [Int.gcd_pos_iff]
    by_contra h
    push Not at h
    exact (hT v hWitness).1.1 (Prod.ext h.1 h.2)
  have hcop : ∀ v ∈ T, IsCoprime (v.1 / Int.gcd v.1 v.2) (v.2 / Int.gcd v.1 v.2) := fun v hWitness =>
    Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (hgPos v hWitness))
  let F : ℕ × S → ℝ≥0∞ := fun p => {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
      ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ
  let ι : T → ℕ × S := fun v =>
    (Int.gcd v.1.1 v.1.2 - 1, ⟨hActionData _ _ (hcop v.1 v.2), hGamma13 _ _ _⟩)
  have hmul : ∀ v ∈ T, ((Int.gcd v.1 v.2 : ℤ) * (v.1 / Int.gcd v.1 v.2) = v.1) ∧
      ((Int.gcd v.1 v.2 : ℤ) * (v.2 / Int.gcd v.1 v.2) = v.2) := fun v _ =>
    ⟨Int.mul_ediv_cancel' (Int.gcd_dvd_left ..), Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)⟩
  have hι : Function.Injective ι := by
    rintro ⟨v, hWitness⟩ ⟨w, hw⟩ h
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hg, hγ⟩ := h
    have hg' : Int.gcd v.1 v.2 = Int.gcd w.1 w.2 := by
      have := hgPos v hWitness; have := hgPos w hw; omega
    have e0 := hGamma _ _ (hcop v hWitness); have e1 := hGamma2 _ _ (hcop v hWitness)
    rw [hγ] at e0 e1
    rw [hGamma, hg'] at e0; rw [hGamma2, hg'] at e1
    ext
    · rw [← (hmul v hWitness).1, ← (hmul w hw).1, hg', e0]
    · rw [← (hmul v hWitness).2, ← (hmul w hw).2, hg', e1]
  have hPointwise : ∀ v : T, F (ι v) = x := by
    rintro ⟨v, hWitness⟩
    set γ := hActionData _ _ (hcop v hWitness) with hGammaDef2
    have hGammaEq8 : ((ι ⟨v, hWitness⟩).2 : SL(2, ℤ)) = γ := rfl
    have hIndexEq15 : (ι ⟨v, hWitness⟩).1 = Int.gcd v.1 v.2 - 1 := rfl
    obtain ⟨⟨hNz2, hvTauAux⟩, u, hu, hu0, hu1⟩ := hT v hWitness
    have hmem : γ * σ.out ∈ Gamma0 M := by
      refine mul_mem_gamma0_of_bottom_row_congr (g := Int.gcd v.1 v.2) hu ?_ ?_
      · rw [hGammaDef2, hGamma, (hmul v hWitness).1]; exact hu0
      · rw [hGammaDef2, hGamma2, (hmul v hWitness).2]; exact hu1
    have hCoset : (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ :=
      (QuotientGroup.eq.2 (by rw [inv_inv]; exact hmem)).trans (QuotientGroup.out_eq' σ)
    have hSlash2 : f ∣[(2 : ℤ)] γ = f ∣[(2 : ℤ)] (σ.out)⁻¹ := by
      conv_lhs => rw [show γ = γ * σ.out * (σ.out)⁻¹ by group]
      rw [SlashAction.slash_mul, hf _ hmem]
    have hPointwiseLe : ((Int.gcd v.1 v.2 : ℕ) : ℝ) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ (γ • τ).im := by
      have hd : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
      have e1 : (v.1 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.1 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v hWitness).1.symm
      have e2 : (v.2 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.2 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v hWitness).2.symm
      have hMulAux : (v.1 : ℂ) * τ + v.2 = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * UpperHalfPlane.denom γ τ := by
        rw [ModularGroup.denom_apply, hGammaDef2, hGamma, hGamma2, e1, e2]
        ring
      rw [hMulAux, norm_mul, mul_pow, Complex.norm_natCast, ← Complex.normSq_eq_norm_sq] at hvTauAux
      rw [ModularGroup.im_smul_eq_div_normSq,
        div_le_div_iff₀ (by have := hgPos v hWitness; positivity) (Complex.normSq_pos.2 hd)]
      linarith
    simp only [F]
    rw [hGammaEq8, hIndexEq15, Set.indicator_of_mem, hSlash2]
    refine ⟨hCoset, ?_⟩
    have h1 : ((Int.gcd v.1 v.2 - 1 : ℕ) : ℝ) + 1 = ((Int.gcd v.1 v.2 : ℕ) : ℝ) := by
      have := hgPos v hWitness
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [h1]; exact hPointwiseLe
  calc (M.totient * (2 * M) : ℝ≥0∞) * x ≤ (T.card : ℝ≥0∞) * x := by
        gcongr; exact_mod_cast hTcard
    _ = ∑' v : T, F (ι v) := by
        rw [tsum_fintype, Finset.sum_congr rfl fun v _ => hPointwise v]; simp
    _ ≤ ∑' p, F p := ENNReal.tsum_comp_le_tsum_of_injective hι F

end ArithmeticResults
