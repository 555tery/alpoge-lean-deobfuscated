/- Reading edition
Transfers a valuation inequality on torsion coordinates through a change of variables to a
congruence involving the special automorphism at j equal to 0 or 1728.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace TorsionInertia2

private lemma valuation_two_three_of_twelve_eq_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h12 : w.valuation L 12 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have := w.valuation_le_one (K := L) (2 : 𝓞 L)
    convert this using 2; rfl
  have h3 : w.valuation L 3 ≤ 1 := by
    have := w.valuation_le_one (K := L) (3 : 𝓞 L)
    convert this using 2; rfl
  have hProductEq6 : w.valuation L 2 * (w.valuation L 2 * w.valuation L 3) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num; exact h12
  have h23 : w.valuation L 2 * w.valuation L 3 ≤ 1 := mul_le_one' h2 h3
  have hb : w.valuation L 2 * w.valuation L 3 = 1 := by
    refine le_antisymm h23 ?_
    have := mul_le_of_le_one_left' (a := w.valuation L 2 * w.valuation L 3) h2
    rwa [hProductEq6] at this
  have ha : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    have := mul_le_of_le_one_right' (a := w.valuation L 2) h3
    rwa [hb] at this
  refine ⟨ha, ?_⟩
  rw [ha, one_mul] at hb
  exact hb

private lemma map_point_base_change {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (HasThreeStepBoxReduction : WeierstrassCurve L) (P : HasThreeStepBoxReduction.toAffine.Point) :
    (Affine.Point.map (W' := HasThreeStepBoxReduction) (Algebra.ofId L L')
      (P : (HasThreeStepBoxReduction.baseChange L).toAffine.Point)).xRep 0 =
      algebraMap L L' (P.xRep 0) := by
  cases P with
  | zero =>
    change ((0 : (HasThreeStepBoxReduction.baseChange L').toAffine.Point)).xRep 0 = algebraMap L L' 1
    rw [Affine.Point.xRep_zero, map_one]; rfl
  | some h => rfl

private lemma x_rep_eq_of_apply_zero_eq {K : Type} [Field K] {W : WeierstrassCurve K}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some hP' =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some hQ' =>
      simp only [Affine.Point.xRep_some] at h ⊢
      simpa using h

lemma special_j_x_congr_of_variable_change {L : Type} [Field L] [NumberField L] (HasThreeStepBoxReduction : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (T : HasThreeStepBoxReduction.toAffine.Point) (l : ℕ) (j₀ : ℤ) (θ ρ : L)
    (hCases : (j₀ = 1728 ∧ ρ = -1 ∧ w.valuation L HasThreeStepBoxReduction.c₄ ^ 3 = w.valuation L HasThreeStepBoxReduction.Δ) ∨
      (j₀ = 0 ∧ ρ = θ ∧ w.valuation L HasThreeStepBoxReduction.c₆ ^ 2 = w.valuation L HasThreeStepBoxReduction.Δ))
    (h12 : w.valuation L 12 = 1) (hT0 : T ≠ 0) (hT1 : T.xRep 0 ≠ 1)
    (hLogT : l • T ≠ 0)
    (hDataZ : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * HasThreeStepBoxReduction.b₂) ^ 6 <
      w.valuation L HasThreeStepBoxReduction.Δ) :
    ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
      (e : ℕ) (t₀ : L') (C : VariableChange L')
      (ε : (C • HasThreeStepBoxReduction.baseChange L').toAffine.Point ≃+ (HasThreeStepBoxReduction.baseChange L').toAffine.Point)
      (T' : (C • HasThreeStepBoxReduction.baseChange L').toAffine.Point), 0 < e →
      (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
      C • HasThreeStepBoxReduction.baseChange L' = specialJFamily j₀ t₀ →
      (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
      (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
        w'.valuation L' ((l • T').xRep 0 - specialJAutomorphismX j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1 := by
  intro L' _ _ _ w' e t₀ C ε T' he hWitness hC hε hT'
  have hf : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  obtain ⟨h2, h3⟩ := valuation_two_three_of_twelve_eq_one w h12
  have hu : (C.u : L') ≠ 0 := C.u.ne_zero
  have hb2 : (C • HasThreeStepBoxReduction.baseChange L').b₂ = 0 := by
    rw [hC]; unfold specialJFamily; split_ifs <;> simp [WeierstrassCurve.b₂]
  rw [variableChange_b₂] at hb2
  have hb2' : (HasThreeStepBoxReduction.baseChange L').b₂ = algebraMap L L' HasThreeStepBoxReduction.b₂ := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  have hr : 12 * C.r = - algebraMap L L' HasThreeStepBoxReduction.b₂ := by
    have hu' : ((C.u⁻¹ : L'ˣ) : L') ^ 2 ≠ 0 := pow_ne_zero _ (C.u⁻¹).ne_zero
    have := (mul_eq_zero.mp hb2).resolve_left hu'
    rw [hb2'] at this
    linear_combination this
  have hTPrimeAux : T' ≠ 0 := by
    rintro rfl
    apply hT1
    apply hf
    rw [← hT', map_zero, Affine.Point.xRep_zero, map_one]
    rfl
  set LiftConsistency : (HasThreeStepBoxReduction.baseChange L').toAffine.Point :=
    Affine.Point.map (W' := HasThreeStepBoxReduction) (Algebra.ofId L L') (T :
        (HasThreeStepBoxReduction.baseChange L).toAffine.Point) with hTLe4
  have hPolyMap6 : ∀ P : (HasThreeStepBoxReduction.baseChange L).toAffine.Point,
      Affine.Point.map (W' := HasThreeStepBoxReduction) (Algebra.ofId L L') P = 0 → P = 0 := by
    intro P hP
    apply Affine.Point.map_injective (W' := HasThreeStepBoxReduction) (Algebra.ofId L L')
    rw [hP, Affine.Point.map_zero]
  have hMappedTNe : LiftConsistency ≠ 0 := fun h => hT0 (hPolyMap6 _ h)
  have hEpsilonTNe : ε T' ≠ 0 := by
    intro h; apply hTPrimeAux; exact ε.injective (h.trans (map_zero ε).symm)
  have hxr : (ε T').xRep = LiftConsistency.xRep := by
    apply x_rep_eq_of_apply_zero_eq hEpsilonTNe hMappedTNe
    rw [hT', hTLe4, map_point_base_change]
  have hpPow := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  have hlTMap : l • LiftConsistency = Affine.Point.map (W' := HasThreeStepBoxReduction) (Algebra.ofId L L')
      ((l • T : HasThreeStepBoxReduction.toAffine.Point) : (HasThreeStepBoxReduction.baseChange L).toAffine.Point) := by
    rw [hTLe4]
    exact (map_nsmul (Affine.Point.map (W' := HasThreeStepBoxReduction) (Algebra.ofId L L')) l
      (T : (HasThreeStepBoxReduction.baseChange L).toAffine.Point)).symm
  have hEpsMul : ε (l • T') = l • LiftConsistency ∨ ε (l • T') = -(l • LiftConsistency) := by
    rw [map_nsmul]
    rcases hpPow with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h, smul_neg])
  have hlMappedTNe : l • LiftConsistency ≠ 0 := by
    rw [hlTMap]; intro h; exact hLogT (hPolyMap6 _ h)
  have hlTPrimeNe : l • T' ≠ 0 := by
    intro h
    rw [h, map_zero] at hEpsMul
    rcases hEpsMul with h' | h'
    · exact hlMappedTNe h'.symm
    · exact hlMappedTNe (neg_eq_zero.mp h'.symm)
  have hxl : (ε (l • T')).xRep 0 = algebraMap L L' ((l • T).xRep 0) := by
    have : (ε (l • T')).xRep = (l • LiftConsistency).xRep := by
      rcases hEpsMul with h | h
      · rw [h]
      · rw [h, Affine.Point.xRep_neg]
    rw [this, hlTMap, map_point_base_change]
  have e1 := hε _ hlTPrimeNe
  have e2 := hε _ hTPrimeAux
  rw [hxl] at e1
  rw [hT'] at e2
  have hv' : ∀ x : L, w.valuation L x = 1 → w'.valuation L' (algebraMap L L' x) = 1 := by
    intro x hx; rw [hWitness, hx, one_pow]
  have h6 : w.valuation L 6 = 1 := by
    have : (6 : L) = 2 * 3 := by norm_num
    rw [this, map_mul, h2, h3, one_mul]
  have hvSix : w'.valuation L' 6 = 1 := by
    have := hv' 6 h6; rwa [map_ofNat] at this
  have hValEq25 : w'.valuation L' 12 = 1 := by
    have := hv' 12 h12; rwa [map_ofNat] at this
  have huAux2 : w'.valuation L' (C.u : L') ^ 12 = w.valuation L HasThreeStepBoxReduction.Δ ^ e := by
    rcases hCases with ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩
    · have hcFour : (C • HasThreeStepBoxReduction.baseChange L').c₄ = 1296 := by
        rw [hC]; unfold specialJFamily; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄]; norm_num
      rw [variableChange_c₄] at hcFour
      have hCFourEq : (HasThreeStepBoxReduction.baseChange L').c₄ = algebraMap L L' HasThreeStepBoxReduction.c₄ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [hCFourEq] at hcFour
      have key : algebraMap L L' HasThreeStepBoxReduction.c₄ = 6 ^ 4 * (C.u : L') ^ 4 := by
        have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
        linear_combination (C.u : L') ^ 4 * hcFour - algebraMap L L' HasThreeStepBoxReduction.c₄ *
          (((C.u⁻¹ : L'ˣ) : L') ^ 3 * (C.u : L') ^ 3 + ((C.u⁻¹ : L'ˣ) : L') ^ 2 * (C.u : L') ^ 2 +
            ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') + 1) * hinv
      have := congrArg (w'.valuation L') key
      rw [hWitness, map_mul, map_pow, map_pow, hvSix, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 3 e, pow_mul, this, ← pow_mul]
    · have hSixAux : (C • HasThreeStepBoxReduction.baseChange L').c₆ = 46656 := by
        rw [hC]; unfold specialJFamily; simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆]; norm_num
      rw [variableChange_c₆] at hSixAux
      have hCSixEq : (HasThreeStepBoxReduction.baseChange L').c₆ = algebraMap L L' HasThreeStepBoxReduction.c₆ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      rw [hCSixEq] at hSixAux
      have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
      have key : algebraMap L L' HasThreeStepBoxReduction.c₆ = 6 ^ 6 * (C.u : L') ^ 6 := by
        have hProduct2 : (((C.u⁻¹ : L'ˣ) : L') * (C.u : L')) ^ 6 = 1 := by rw [hinv, one_pow]
        linear_combination (C.u : L') ^ 6 * hSixAux - algebraMap L L' HasThreeStepBoxReduction.c₆ * hProduct2
      have := congrArg (w'.valuation L') key
      rw [hWitness, map_mul, map_pow, map_pow, hvSix, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 2 e, pow_mul, this, ← pow_mul]
  have hMeasure : specialJAutomorphismX j₀ (algebraMap L L' θ) (T'.xRep 0) = algebraMap L L' ρ * T'.xRep 0 := by
    rcases hCases with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [specialJAutomorphismX]
  rw [hMeasure]
  set q := (l • T').xRep 0 - algebraMap L L' ρ * T'.xRep 0 with hqDef
  have hq : q * (12 * (C.u : L') ^ 2) = algebraMap L L'
      (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * HasThreeStepBoxReduction.b₂) := by
    simp only [hqDef, map_add, map_mul, map_sub, map_ofNat, map_one]
    linear_combination (-12) * e1 + 12 * algebraMap L L' ρ * e2 - (1 - algebraMap L L' ρ) * hr
  have hvAux := congrArg (w'.valuation L') hq
  rw [hWitness, map_mul, map_mul, map_pow, hValEq25, one_mul] at hvAux
  have hlt : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * HasThreeStepBoxReduction.b₂) ^ e <
      w'.valuation L' (C.u : L') ^ 2 := by
    apply lt_of_pow_lt_pow_left' 6
    rw [← pow_mul, mul_comm e 6, pow_mul, ← pow_mul _ 2 6, huAux2]
    exact pow_lt_pow_left₀ hDataZ zero_le he.ne'
  by_contra hcon
  have h1 : 1 ≤ w'.valuation L' q := not_lt.mp hcon
  have := le_mul_of_one_le_left' (a := w'.valuation L' (C.u : L') ^ 2) h1
  rw [hvAux] at this
  exact absurd hlt (not_lt.mpr this)


end TorsionInertia2

end ArithmeticResults
