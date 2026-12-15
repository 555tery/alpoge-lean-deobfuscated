/- Reading edition
Combines monotonicity of Witt representations and graded families with explicit power and
dimension estimates to control accumulated errors in the Frobenius lift construction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation)

variable {A : LocalExpansionData} {n : ℕ}

private theorem is_witt_representation_mono (hMost : ForMostGoodPrimesLawsHold) (hDistBound9 : FrameApproximationLawsHold) (S : IntervalDimensionModel A n) {𝒜 σ : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → IntegerObservable} {w : σ → 𝒜 → A.CoordPolynomial}
    {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ} (h : S.IsWittRepresentation Z w a y e p m)
    (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.IsWittRepresentation Z w a y e' p' m' := by
  classical
  exact (hMost S).mono h hm fun P hP hR =>
    (hDistBound9 S P Z w a y e p hP hR).controlled_approx_of_same_point y e' p' (by simpa using he) hp

private theorem labeled_graded_family_mono {R : ℕ} {D D' : ℝ} {y : A.M.F} (h : A.AdmissibleData R D y) (hD : D ≤ D') :
    A.AdmissibleData R D' y :=
  ⟨h.1, h.2.1, h.2.2.trans hD⟩

private theorem mul_div_pow_five_le_div_pow_ninety {q u l c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hl : 0 ≤ l)
    (hc : c ≤ u) : c * (l / u ^ 5) ≤ l / q ^ 90 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have hQPowLeUFourth : q ^ 90 ≤ u ^ 4 :=
    ((pow_le_pow_right₀ hq (by norm_num)).trans hu).trans (le_self_pow₀ hu1 (by norm_num))
  calc c * (l / u ^ 5) ≤ u * (l / u ^ 5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l / u ^ 4 := by field_simp
    _ ≤ l / q ^ 90 := div_le_div_of_nonneg_left hl (by positivity) hQPowLeUFourth

private theorem mul_rpow_le_pow_six_div_pow_twenty {q u J c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hIndexJ : u ^ 36 ≤ J)
    (hc : c ≤ u) : c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hJNonneg : 0 < J := (one_le_pow₀ hu1).trans_lt' one_pos |>.trans_le hIndexJ
  have hs : u * q ^ 20 ≤ J ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u * q ^ 20 ≤ u * u :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (by norm_num)).trans hu) (by linarith)
      _ ≤ √J := by
          refine Real.le_sqrt_of_sq_le ?_
          calc (u * u) ^ 2 = u ^ 4 := by ring
            _ ≤ u ^ 36 := pow_le_pow_right₀ hu1 (by norm_num)
            _ ≤ J := hIndexJ
  rw [le_div_iff₀ (by positivity)]
  calc c * J ^ (11 / 2 : ℝ) * q ^ 20 ≤ u * J ^ (11 / 2 : ℝ) * q ^ 20 := by gcongr
    _ = u * q ^ 20 * J ^ (11 / 2 : ℝ) := by ring
    _ ≤ J ^ (1 / 2 : ℝ) * J ^ (11 / 2 : ℝ) := by gcongr
    _ = J ^ 6 := by
      rw [← Real.rpow_add hJNonneg, show (1 / 2 : ℝ) + 11 / 2 = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]

private theorem pow_forty_nine_le_J {u t l J : ℝ} (hu : 1 ≤ u) (ht : u ^ 60 ≤ t) (hl : t ^ 20 ≤ l)
    (hIndexJ : l * t ^ 29 ≤ J ^ (1 / 10 : ℝ)) (hJNonneg : 0 ≤ J) : t ^ 49 ≤ J := by
  have hOneLeT4 : 1 ≤ t := (one_le_pow₀ hu).trans ht
  have hTPowLeJTenth : t ^ 49 ≤ J ^ (1 / 10 : ℝ) :=
    calc t ^ 49 = t ^ 20 * t ^ 29 := by ring
      _ ≤ l * t ^ 29 := by gcongr
      _ ≤ J ^ (1 / 10 : ℝ) := hIndexJ
  have hJ1 : 1 ≤ J := by
    by_contra hlt
    have : J ^ (1 / 10 : ℝ) < 1 := Real.rpow_lt_one hJNonneg (not_le.1 hlt) (by norm_num)
    linarith [one_le_pow₀ (n := 49) hOneLeT4]
  calc t ^ 49 ≤ J ^ (1 / 10 : ℝ) := hTPowLeJTenth
    _ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    _ = J := Real.rpow_one J

private theorem chain_count_le_U {Q V U n p r j : ℕ} (hq : 100 ≤ Q) (hj : j + 1 ≤ n) (hn : n ≤ Q)
    (hU : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    (j + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95 ≤ U := by
  have hP1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hn1 : 1 ≤ n := by omega
  have h7 : 6 * n * (p + 1) ^ n + 1 ≤ 7 * n * (p + 1) ^ n := by
    nlinarith [Nat.mul_le_mul hn1 hP1]
  have hQ : 245 * Q ^ 3 * Q ^ 95 ≤ Q ^ 100 :=
    calc 245 * Q ^ 3 * Q ^ 95 = 245 * Q ^ 98 := by ring
      _ ≤ Q ^ 2 * Q ^ 98 := by gcongr; nlinarith
      _ = Q ^ 100 := by ring
  calc (j + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95
      ≤ n * (35 * n * (7 * n * (p + 1) ^ n) * (r + 1) ^ n) * V * Q ^ 95 := by gcongr
    _ = 245 * n ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by ring
    _ ≤ 245 * Q ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ ≤ Q ^ 100 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ = Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := by ring
    _ ≤ U := hU

private theorem combined_lift_error_le {q u v l J κ c X a z : ℝ} (hq : 100 ≤ q) (hu : 1 ≤ u)
    (hc : c * v * q ^ 95 ≤ u) (hc0 : 0 ≤ c) (hWitness : 0 ≤ v) (hIndexJ : 0 ≤ J) (hKappaNonneg8 : 0 ≤ κ)
    (hκ : κ ≤ 2 / 5 * l ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ q) (hX : X * q ^ 95 ≤ 3 * J) :
    κ * (a * (z + X)) + c * (l ^ 2 * (v * J) / u) + c * (l ^ 2 * (v * J) / u ^ 3) ≤
      a * κ * z + l / q ^ 90 * l * J := by
  have hqPos2 : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have hXLeThreeJDivQPow : X ≤ 3 * J / q ^ 95 := by rw [le_div_iff₀ (by positivity)]; exact hX
  have h1 : κ * (a * X) ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) :=
    calc κ * (a * X) ≤ κ * (a * (3 * J / q ^ 95)) := by gcongr
      _ ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) := by gcongr
  have h3 : c * (l ^ 2 * (v * J) / u ^ 3) ≤ c * (l ^ 2 * (v * J) / u) := by
    gcongr
    exact le_self_pow₀ hu (by norm_num)
  have h2 : c * (l ^ 2 * (v * J) / u) ≤ l ^ 2 * J / q ^ 95 := by
    rw [mul_div_assoc', div_le_div_iff₀ hu0 (by positivity)]
    calc c * (l ^ 2 * (v * J)) * q ^ 95 = c * v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hc hw
      _ = l ^ 2 * J * u := by ring
  have hLinearQLeFifth : 6 / 5 * q + 2 ≤ q ^ 5 := by
    have : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have e1 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) =
      l ^ 2 * J * (6 / 5 * q + 2) / q ^ 95 := by field_simp; ring
  have e2 : l / q ^ 90 * l * J = l ^ 2 * J * q ^ 5 / q ^ 95 := by field_simp
  have h4 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) ≤
      l / q ^ 90 * l * J := by
    rw [e1, e2]; gcongr
  nlinarith

private theorem unit_level_weights_eq_single (j : Fin n) :
    (orderIndicator (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) =
      Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [orderIndicator, Pi.single_apply, Fin.ext_iff]

theorem frobenius_lift_assembly_reduction : contextLawsReduction2 := by
  intro hMost field_estimates hDistBound9 hWeightStep hBControl hBase8 hSizeParams3 A n _ S _ _ Q V U p j₀ J t G Ω hP
  classical
  have hL := hBase8 hP
  have hF := hSizeParams3 hP
  have hpb := hBControl hP
  have hHundredLeQ : 100 ≤ Q := hP.par.Q_lower_bound.1
  have hNLeQ : n ≤ Q := hP.par.Q_lower_bound.2.2.1
  have hEightLeV : 8 ≤ V := hP.par.Q_lower_bound.2.2.2.1
  have hQPowMulVLeU : Q ^ 100 * V ≤ U := hpb.2.2.2.1.1
  have hGRAddOneLeU : G.r + 1 ≤ U := hpb.2.2.2.1.2.1
  have hOmegaRLeU : Ω.r ≤ U := hpb.2.2.2.1.2.2
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hHundredLeQ
  have hOneLeQ : (1 : ℝ) ≤ Q := by linarith
  have hV : (8 : ℝ) ≤ V := by exact_mod_cast hEightLeV
  have hU : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hQPowMulVLeU
    exact_mod_cast this
  have hOneLeU : (1 : ℝ) ≤ U := (one_le_pow₀ hOneLeQ).trans hU
  have hfg : 0 ≤ presentationLiftBound A.F n := by unfold presentationLiftBound; positivity
  have hsum : (Q : ℝ) ^ 100 * presentationLiftBound A.F n ≤ J := hP.par.size.2.2.2.2
  have hJNonneg : 0 ≤ J := le_trans (mul_nonneg (by positivity) hfg) hsum
  have hTPowLeJ : t ^ 49 ≤ J :=
    pow_forty_nine_le_J hOneLeU hP.par.Q_lower_bound.2.2.2.2 hpb.1 hpb.2.1 hJNonneg
  have hHundredLeT : (100 : ℝ) ≤ t :=
    (hq.trans ((le_self_pow₀ hOneLeQ (by norm_num)).trans hU)).trans
      ((le_self_pow₀ hOneLeU (by norm_num)).trans hP.par.Q_lower_bound.2.2.2.2)
  have hOneLeT4 : (1 : ℝ) ≤ t := by linarith
  have hUPowLeJ : (U : ℝ) ^ 36 ≤ J :=
    calc (U : ℝ) ^ 36 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hOneLeU (by norm_num)
      _ ≤ t := hP.par.Q_lower_bound.2.2.2.2
      _ ≤ t ^ 49 := le_self_pow₀ hOneLeT4 (by norm_num)
      _ ≤ J := hTPowLeJ
  have hHundredTSqLeJ : 100 * t ^ 2 ≤ J :=
    calc 100 * t ^ 2 ≤ t * t ^ 2 := by gcongr
      _ = t ^ 3 := by ring
      _ ≤ t ^ 49 := pow_le_pow_right₀ hOneLeT4 (by norm_num)
      _ ≤ J := hTPowLeJ
  have hKappaNonneg8 : 0 ≤ S.κ := le_trans (by positivity) hL.lam.2.1
  have hx0 : 0 ≤ Ω.x := (Real.log_nonneg (le_max_left _ _)).trans (Ω.le.1 ∅)
  have hJPos : 0 < J := lt_of_lt_of_le (by positivity) hTPowLeJ
  refine ⟨fun b z j W hsize hBaseRelation => ?_, fun y z hy hz hx => ?_⟩
  · have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have ha0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
    have hJCastAddOneLeQ : ((j : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hj.trans hNLeQ
    have hz : t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ (b = false → t ^ 2 + Ω.x ≤ z) := by
      obtain ⟨rfl, rfl⟩ | ⟨i, hi, hr, rfl⟩ : (b = true ∧ z = t ^ 2) ∨ ∃ i : ℕ, i ≤ Q ^ 13 + 1 ∧
          (b = false → ⌈2 * Ω.x / (J / (Q : ℝ) ^ 13)⌉₊ ≤ i) ∧
          z = J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := hsize
      · exact ⟨le_rfl, by linarith, fun h => absurd h (by decide)⟩
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
      have hJDivQTwelfthLeHundredth : J / (Q : ℝ) ^ 12 ≤ J / 100 :=
        div_le_div_of_nonneg_left hJNonneg (by norm_num) (hq.trans (le_self_pow₀ hOneLeQ (by norm_num)))
      have hJDivQThirteenthLeHundredth : J / (Q : ℝ) ^ 13 ≤ J / 100 :=
        div_le_div_of_nonneg_left hJNonneg (by norm_num) (hq.trans (le_self_pow₀ hOneLeQ (by norm_num)))
      have hIMulJDivQPowLe : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by gcongr
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have hIMulJDivQPowNonneg : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      have h12 : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have hPos12 := sq_nonneg t
      refine ⟨by linarith, by linarith, fun h => ?_⟩
      linarith [(div_le_iff₀ (by positivity)).1 (Nat.ceil_le.1 (hr h))]
    have hint : ∀ N : ℤ, |(N : ℝ)| ≤ 1 → logHouse (N : 𝓞 A.F) ≤ 0 := fun N h =>
      (field_estimates (F := A.F) 0 0).2.2.2.2.2.2.1 N 0 le_rfl (by rwa [Real.exp_zero])
    have hBase4 : logHouse (1 : 𝓞 A.F) ≤ 0 := by simpa using hint 1 (by simp)
    have hZeroTerm : logHouse (0 : 𝓞 A.F) ≤ 0 := by simpa using hint 0 (by simp)
    have hAction4 : ∀ I : Finset (Fin Ω.r), HasConstantTaylorJet n ((frameValueContext S Q V U j₀ J t Ω).row b I) ∧
        max (t ^ 2) (z - if I = ∅ then 0 else Ω.x) + logHouse ((frameValueContext S Q V U j₀ J t Ω).row b I) ≤ z := by
      intro I
      by_cases hI : I = ∅
      · have e : (frameValueContext S Q V U j₀ J t Ω).row b I = 1 := by
          subst hI
          cases b
          exacts [Ω.one, if_pos rfl]
        rw [e, if_pos hI, sub_zero, max_eq_right hz.1]
        exact ⟨Ω.one ▸ Ω.flat ∅, by linarith⟩
      rw [if_neg hI]
      cases b
      · have := max_le (le_sub_iff_add_le.2 (hz.2.2 rfl)) (le_refl (z - Ω.x))
        exact ⟨Ω.flat I, (add_le_add this (Ω.le.1 I)).trans_eq (sub_add_cancel _ _)⟩
      · have e : (frameValueContext S Q V U j₀ J t Ω).row true I = 0 := if_neg hI
        rw [e]
        exact ⟨fun _ _ _ => ⟨0, by simp⟩, by linarith [max_le hz.1 (sub_le_self z hx0)]⟩
    have hcard : 2 ^ G.r + Fintype.card (Finset (Fin Ω.r)) + 2 ≤ (liftContext S V U J t).N := by
      show _ ≤ 2 ^ (U + 2)
      have h1 : 2 ^ G.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ Ω.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hOmegaRLeU
      have h3 : 2 ≤ 2 ^ U :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ U))
      rw [Fintype.card_finset, Fintype.card_fin, pow_add]
      omega
    set c : ℕ := ((j : ℕ) + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n) with hcEq
    have hS := hWeightStep (liftContext S V U J t) hL G _ hF ((frameValueContext S Q V U j₀ J t Ω).row b)
      (fun I => max (t ^ 2) (z - if I = ∅ then 0 else Ω.x)) z ⟨∅, by cases b; exacts [Ω.one, if_pos rfl]⟩
      (fun I => (hAction4 I).1) (fun I => ⟨le_max_left _ _, (hAction4 I).2⟩) hcard
      (show _ ≤ (V : ℝ) * J by nlinarith [hz.2.1]) ((j : ℕ) + 1) hj
    unfold LiftParameters.AbcCriteria at hS
    rw [unit_level_weights_eq_single] at hS
    obtain ⟨y, hy1, hy2⟩ := hS W hBaseRelation
    have hCVMulQPowLeU : c * V * Q ^ 95 ≤ U := chain_count_le_U hHundredLeQ hj hNLeQ (hP.par.count G.r G.r_le)
    have hcR : (c : ℝ) * V * (Q : ℝ) ^ 95 ≤ U := by exact_mod_cast hCVMulQPowLeU
    have hcU : (c : ℝ) ≤ U := by
      have h1 : (1 : ℝ) ≤ V * (Q : ℝ) ^ 95 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hOneLeQ)
      have : (c : ℝ) ≤ c * V * (Q : ℝ) ^ 95 := by
        rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
      linarith
    have hX : presentationLiftBound A.F n * (Q : ℝ) ^ 95 ≤ 3 * J := by
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeQ (show 95 ≤ 100 by norm_num)) hfg]
    refine ⟨y, labeled_graded_family_mono hy1 ?_, is_witt_representation_mono hMost hDistBound9 S hy2 (mul_div_pow_five_le_div_pow_ninety hOneLeQ hU (NNReal.coe_nonneg _) hcU)
      le_rfl (mul_rpow_le_pow_six_div_pow_twenty hOneLeQ hU hUPowLeJ hcU)⟩
    have key := combined_lift_error_le (q := Q) (u := U) (v := V) (l := (S.lam : ℝ)) (J := J) (κ := S.κ) (c := c)
      (a := ((j : ℕ) : ℝ) + 1) (z := z) hq hOneLeU hcR (Nat.cast_nonneg _) (Nat.cast_nonneg _) hJNonneg hKappaNonneg8 hL.lam.2.2 ha0 hJCastAddOneLeQ hX
    rw [Nat.cast_succ]
    exact key
  · obtain ⟨c, h1, h2, h3⟩ := Ω.coeffRepresentation y z hy hz hx
    refine ⟨c, h1, h2, fun I => (h3 I).trans (Real.exp_le_exp.2 ?_)⟩
    have h : degreeLogConstant A.F ≤ J / (Q : ℝ) ^ 13 := by
      have hQLe2 : (Q : ℝ) ^ 13 ≤ t := ((pow_le_pow_right₀ hOneLeQ (by norm_num)).trans hU).trans
        ((le_self_pow₀ hOneLeU (by norm_num)).trans hP.par.Q_lower_bound.2.2.2.2)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul hP.par.degree.2 hQLe2 (by positivity) (by linarith)]
    exact sub_le_sub_right (add_le_add le_rfl h) _

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
