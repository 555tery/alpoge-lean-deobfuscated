/- Reading edition
Combines a relation-or-pair alternative with a coloring excluding controlled pairs to
force a small polynomial relation among selected coordinates of rigid cluster points.
-/

import P.ExplicitBounds.T.TowerCountingReductionFramework

section

noncomputable section

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2.ClusterRelationReduction
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity MvPolynomial NumberField _root_.StatementData
    ArithmeticCore.V.Vojta
open Fintype (card)

theorem nat_lt_two_pow_self2 (x : ℕ) : x < 2 ^ x := by
  induction x with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem two_pow_add_one_le_cubic_exp {a : ℕ} (ha : 1 ≤ a) : 2 ^ a + 1 ≤ 2 ^ (81 * a ^ 3) := by
  have h3 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
  have hp := Nat.two_pow_pos a
  calc 2 ^ a + 1 ≤ 2 ^ (a + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ (81 * a ^ 3) := Nat.pow_le_pow_right (by norm_num)
        (by generalize a ^ 3 = b at h3 ⊢; omega)

theorem cluster_parameter_pow_le {a c : ℕ} (ha : 1 ≤ a) (hc : c ≤ expTower 2 a) :
    (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤ 2 ^ relationExponent (243 * a ^ 3 + 2) := by
  have hT : expTower 2 a = 2 ^ 2 ^ a := rfl
  have hP : relationExponent (243 * a ^ 3 + 2) = 2 ^ 2 ^ 2 ^ (100 * (243 * a ^ 3 + 2 + 1) ^ 2) := rfl
  rw [hP]
  rw [hT] at hc
  have hALtTwoPow := nat_lt_two_pow_self2 a
  have hc1 : c + 1 ≤ 2 ^ (2 ^ a + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (2 ^ a); generalize 2 ^ 2 ^ a = W at hc this ⊢; omega
  have hCubicBound : 81 * a ^ 3 + 1 ≤ 2 ^ (3 * a + 7) := by
    have h : a ^ 3 ≤ 2 ^ (3 * a) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hALtTwoPow.le 3
    have h7 : 2 ^ (3 * a + 7) = 2 ^ (3 * a) * 128 := by rw [pow_add]; norm_num
    rw [h7]; have := Nat.two_pow_pos (3 * a)
    generalize a ^ 3 = Z at h ⊢; generalize 2 ^ (3 * a) = W at h this ⊢; omega
  have hbase : 9 * (c + 1) * (81 * a ^ 3 + 1) ≤ 2 ^ 2 ^ (a + 4) := by
    calc 9 * (c + 1) * (81 * a ^ 3 + 1) ≤ 2 ^ 4 * 2 ^ (2 ^ a + 1) * 2 ^ (3 * a + 7) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hc1) hCubicBound
      _ = 2 ^ (4 + (2 ^ a + 1) + (3 * a + 7)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ 2 ^ (a + 4) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have hPowAddFour : 2 ^ (a + 4) = 2 ^ a * 16 := by rw [pow_add]; norm_num
        rw [hPowAddFour]; generalize 2 ^ a = X at hALtTwoPow ⊢; omega
  have hArithmeticBound : 2 ^ (a + 4) * (8 * a ^ 2) ≤ 2 ^ (3 * a + 7) := by
    have h2 : a ^ 2 ≤ 2 ^ (2 * a) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hALtTwoPow.le 2
    calc 2 ^ (a + 4) * (8 * a ^ 2) ≤ 2 ^ (a + 4) * (2 ^ 3 * 2 ^ (2 * a)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by norm_num) h2)
      _ = 2 ^ (3 * a + 7) := by rw [← pow_add, ← pow_add, show a + 4 + (3 + 2 * a) =
                                  3 * a + 7 by omega]
  generalize hN : 100 * (243 * a ^ 3 + 2 + 1) ^ 2 = N
  have haN : 3 * a + 7 ≤ N := by
    have h1 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
    have h2 : 243 * a ^ 3 + 2 + 1 ≤ (243 * a ^ 3 + 2 + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    rw [← hN]; generalize (243 * a ^ 3 + 2 + 1) ^ 2 = Y at h2 ⊢; generalize a ^ 3 =
        Z at h1 h2; omega
  have hN1 := nat_lt_two_pow_self2 N
  have hExponentBound : 3 * a + 7 ≤ 2 ^ 2 ^ N :=
    haN.trans (hN1.le.trans (Nat.pow_le_pow_right (by norm_num) hN1.le))
  calc (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤ (2 ^ 2 ^ (a + 4)) ^ (8 * a ^ 2) :=
        Nat.pow_le_pow_left hbase _
    _ = 2 ^ (2 ^ (a + 4) * (8 * a ^ 2)) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ 2 ^ (3 * a + 7) := Nat.pow_le_pow_right (by norm_num) hArithmeticBound
    _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ N := Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) hExponentBound)

theorem log_height_int_cast_le_of_abs_le_exp {n : ℤ} {L : ℝ} (hL : 0 ≤ L) (hn : |(n : ℝ)| ≤ Real.exp L) :
    Height.logHeight₁ (n : ℚ) ≤ L := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_natAbs,
    Int.cast_abs, Nat.cast_one]
  calc Real.log (max |(n : ℝ)| 1) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (lt_max_of_lt_right one_pos) (max_le hn (Real.one_le_exp hL))
    _ = L := Real.log_exp L

theorem cluster_relative_error_le_one {c₁ A ρ u J a : ℝ} (hc : 1 ≤ c₁) (hA : 1 ≤ A) (hρ : ρ ≤ 2 * Real.exp u)
    (hB : 9 * c₁ * A ≤ Real.exp u) (hIndexJ : J / (4 * a ^ 2) = 2 * u) :
    4 * c₁ * (A * ρ) * Real.exp (-(J / (4 * a ^ 2))) ≤ 1 := by
  rw [hIndexJ]
  have hw : Real.exp (-(2 * u)) * (Real.exp u * Real.exp u) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show -(2 * u) + (u + u) = 0 by ring, Real.exp_zero]
  have hw0 := (Real.exp_pos (-(2 * u))).le
  have hExpNonneg2 := (Real.exp_pos u).le
  have hCMulANonneg : 0 ≤ c₁ * A := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (mul_nonneg hCMulANonneg hw0),
    mul_nonneg (sub_nonneg.2 hB) (mul_nonneg hExpNonneg2 hw0), mul_nonneg (mul_nonneg hCMulANonneg hExpNonneg2) hw0]

theorem cluster_radius_le_exp_half {c₁ A ρ u J a : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c₁) (hA : 1 ≤ A)
    (hρ : ρ ≤ 2 * Real.exp u)
    (hB : 9 * c₁ * A ≤ Real.exp u) (hJEq4 : J = 8 * a ^ 2 * u) (hu : 0 < u) : 4 * (A * ρ) ≤
        Real.exp (J / 2) := by
  have hExpNonneg2 := (Real.exp_pos u).le
  have hNineALeExp : 9 * A ≤ Real.exp u := le_trans (by nlinarith) hB
  have hsq : Real.exp u * Real.exp u ≤ Real.exp (J / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp, hJEq4]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) hu.le,
        mul_nonneg (mul_nonneg (sub_nonneg.2 ha) hu.le) (by linarith : (0 : ℝ) ≤ a)]
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (by linarith : (0 : ℝ) ≤ A),
      mul_nonneg (sub_nonneg.2 hNineALeExp) hExpNonneg2,
    mul_nonneg hExpNonneg2 hExpNonneg2]

theorem cluster_color_factor_lt_radius_pow {a f : ℕ} {c₁ A ρ M J u : ℝ} (ha : 1 ≤ a) (hf : f ≤ a) (hc : 1 ≤ c₁)
    (hA : 1 ≤ A)
    (hMNonneg6 : 0 ≤ M) (hM : M ≤ Real.exp J) (hJEq4 : J = 8 * (a : ℝ) ^ 2 * u) (hu : 0 < u)
    (hρ : Real.exp u ≤ ρ)
    (hB : 9 * c₁ * A ≤ Real.exp u) :
    (8 * c₁ * (A * ρ) + 1) ^ f * (4 * (A * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ (40 * a ^ 2) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hOneLeExp : 1 ≤ Real.exp u := Real.one_le_exp hu.le
  have hRhoLower2 : 1 ≤ ρ := hOneLeExp.trans hρ
  have hOneLeARho : 1 ≤ A * ρ := by nlinarith
  have hb1 : 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have h1 : 8 * c₁ * (A * ρ) + 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have h2 : 4 * (A * ρ) + 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have hPowBound : (8 * c₁ * (A * ρ) + 1) ^ f ≤ (9 * c₁ * A * ρ) ^ a :=
    (pow_le_pow_left₀ (by nlinarith) h1 f).trans (pow_le_pow_right₀ hb1 hf)
  have hExpProductLt : Real.exp u ^ (a + 1) * Real.exp (3 * J) < Real.exp u ^ (38 * a ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
    push_cast
    rw [hJEq4]
    nlinarith [mul_nonneg (sub_nonneg.2 ha') hu.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha') hu.le) (by linarith : (0 : ℝ) ≤ a)]
  have hArithmeticBound : (a + 1) + 38 * a ^ 2 ≤ 40 * a ^ 2 := by nlinarith
  have hRhoPowPos : (0 : ℝ) < ρ ^ (a + 1) := pow_pos (by linarith) _
  have h0 : 0 ≤ (9 * c₁ * A * ρ) ^ a := pow_nonneg (by linarith) _
  calc (8 * c₁ * (A * ρ) + 1) ^ f * (4 * (A * ρ) + 1) * M * Real.exp (2 * J)
      ≤ (9 * c₁ * A * ρ) ^ a * (9 * c₁ * A * ρ) * Real.exp J * Real.exp (2 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hPowBound h2 (by linarith) h0) hM hMNonneg6
          (mul_nonneg h0 (by linarith))) (Real.exp_pos _).le
    _ = (9 * c₁ * A) ^ (a + 1) * ρ ^ (a + 1) * Real.exp (3 * J) := by
        rw [show (3 : ℝ) * J = J + 2 * J by ring, Real.exp_add]; ring
    _ ≤ Real.exp u ^ (a + 1) * ρ ^ (a + 1) * Real.exp (3 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by nlinarith) hB _) hRhoPowPos.le)
          (Real.exp_pos _).le
    _ = ρ ^ (a + 1) * (Real.exp u ^ (a + 1) * Real.exp (3 * J)) := by ring
    _ < ρ ^ (a + 1) * Real.exp u ^ (38 * a ^ 2) := mul_lt_mul_of_pos_left hExpProductLt hRhoPowPos
    _ ≤ ρ ^ (a + 1) * ρ ^ (38 * a ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hρ _) hRhoPowPos.le
    _ = ρ ^ ((a + 1) + 38 * a ^ 2) := (pow_add _ _ _).symm
    _ ≤ ρ ^ (40 * a ^ 2) := pow_le_pow_right₀ hRhoLower2 hArithmeticBound

theorem clusterPolynomials_bounded (hL : PolynomialBoundProperties) {k g g' : ℕ} {σ Φ : Type}
    {ξ : Φ → MvPolynomial σ ℤ}
    (hξ : ∀ i, Bounded2 g (ξ i)) (hg : g + 1 ≤ g') (p : Option (Fin k) × Φ ⊕ Fin k × Φ) :
    Bounded2 g' (clusterPolynomials k ξ p) := by
  have mono : ∀ {h : ℕ} {P : MvPolynomial (Option (Fin k) × σ) ℤ}, h ≤ g' → Bounded2 h P →
      Bounded2 g' P :=
    fun hh hP => (hL _ σ _ _ _ 0).1 hh hP
  have hPolyAux : ∀ (q : Option (Fin k)) (P : MvPolynomial σ ℤ), Bounded2 g P →
      Bounded2 g (rename (Prod.mk q) P) :=
    fun q P hP => (hL σ (Option (Fin k) × σ) g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP _
  rcases p with p | p
  · exact mono (by omega) (hPolyAux _ _ (hξ p.2))
  · show Bounded2 g' (rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2))
    rw [sub_eq_add_neg]
    have hneg := (hL (Option (Fin k) × σ) σ g 0 (rename (Prod.mk none) (ξ p.2)) 0).2.2.2.2.1
        (hPolyAux _ _ (hξ p.2))
    exact mono hg ((hL (Option (Fin k) × σ) σ g 0 _ _).2.2.2.2.2.1 (hPolyAux _ _ (hξ p.2)) hneg)

theorem cluster_dimension_le_cubic {a s f : ℕ} (h : s + f ≤ a) :
    (40 * a ^ 2 + 1) * s + ((40 * a ^ 2 + 1) * f + 40 * a ^ 2 * f) ≤ 81 * a ^ 3 := by
  have h3 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
  have hCubicExpand : (80 * a ^ 2 + 1) * a = 80 * a ^ 3 + a := by ring
  calc (40 * a ^ 2 + 1) * s + ((40 * a ^ 2 + 1) * f + 40 * a ^ 2 * f) ≤
        (80 * a ^ 2 + 1) * (s + f) := by
        nlinarith [Nat.zero_le (a ^ 2 * s)]
    _ ≤ (80 * a ^ 2 + 1) * a := Nat.mul_le_mul_left _ h
    _ ≤ 81 * a ^ 3 := by rw [hCubicExpand]; linarith

end ArithBounds.CountingFieldsBounds2.TowerConstants2.ClusterRelationReduction

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity MvPolynomial NumberField _root_.StatementData
    ArithmeticCore.V.Vojta
  CountingFieldsBounds2.TowerConstants2.ClusterRelationReduction
open Fintype (card)

theorem cluster_relation_reduction : ClusterRelationReduction := by
  intro hL hMem hConeValue a c M m σ Φ _ _ ξ i J e hcard hξ hc hM hLeJ hIndexJ he hGenAux hApproxDist
  have ha : 1 ≤ a := by
    have : 0 < card σ := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hPowLeJ : (9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1)) ^ (8 * a ^ 2) ≤ J := by
    have h1 : (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤
        (m + 2) ^ relationExponent (243 * a ^ 3 + 2) :=
      (ClusterRelationReduction.cluster_parameter_pow_le ha hc).trans (Nat.pow_le_pow_left (by omega) _)
    have h2 : (((9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) : ℕ) : ℝ) ≤ J :=
        (Nat.cast_le.mpr h1).trans hIndexJ
    exact_mod_cast h2
  have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hA1 : (1 : ℝ) ≤ 81 * (a : ℝ) ^ 3 + 1 := by
    linarith [pow_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) 3]
  have hb1 : (1 : ℝ) ≤ 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) := by nlinarith
  have hASqPos : 0 < a ^ 2 := pow_pos (by omega) 2
  have hn : 8 * a ^ 2 ≠ 0 := by omega
  have hJB : 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) ≤ J := (le_self_pow₀ hb1 hn).trans hPowLeJ
  have hJPos : 0 < J := by linarith
  have ha0 : (a : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < a).ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = J / (8 * (a : ℝ) ^ 2) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact div_pos hJPos (by positivity)
  have hJEq4 : J = 8 * (a : ℝ) ^ 2 * u := by rw [hu]; field_simp
  have hBaseLeExp : 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) ≤ Real.exp u := by
    refine (pow_le_pow_iff_left₀ (by linarith) (Real.exp_pos u).le hn).mp ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [← hJEq4]
    linarith [Real.add_one_le_exp J]
  have hDivEqTwoU : J / (4 * (a : ℝ) ^ 2) = 2 * u := by rw [hu]; field_simp; ring
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = ⌈Real.exp u⌉₊ := ⟨_, rfl⟩
  have hRhoLower2 : Real.exp u ≤ ρ := hρ ▸ Nat.le_ceil _
  have hRhoLeTwoExp : (ρ : ℝ) ≤ 2 * Real.exp u := by
    have := Nat.ceil_lt_add_one (Real.exp_pos u).le
    rw [hρ]; linarith [Real.one_le_exp hu0.le]
  have hRhoPos : 0 < ρ := Nat.one_le_cast.mp ((Real.one_le_exp hu0.le).trans hRhoLower2)
  have hRowBound : ∀ j, IsRigidAt ξ (c + 1) M fun l => (e j l : ℚ) := by
    intro j v hForallP
    refine hGenAux j v fun p => ⟨?_, (hForallP p).2⟩
    have h := (hForallP p).1
    have h0 := abs_nonneg (segmentPoint (fun l => (e j l : ℚ)) v (ξ p))
    push_cast at h
    nlinarith
  have hη : 4 * ((c + 1 : ℕ) : ℝ) * (((81 * a ^ 3 + 1) * ρ : ℕ) : ℝ) * Real.exp
      (-(J / (4 * a ^ 2))) ≤ 1 := by
    push_cast
    exact ClusterRelationReduction.cluster_relative_error_le_one hc1 hA1 hRhoLeTwoExp hBaseLeExp hDivEqTwoU
  obtain ⟨hCone, hcol⟩ := hConeValue (c + 1) M (40 * a ^ 2) ((81 * a ^ 3 + 1) * ρ) σ Φ ξ _
      (fun j l => (e j l : ℚ))
    (Nat.succ_pos c) (Nat.mul_pos (Nat.succ_pos _) hRhoPos) hη hRowBound hApproxDist
  have hCardSum : card (Option (Fin (40 * a ^ 2)) × σ) + card
      (Option (Fin (40 * a ^ 2)) × Φ ⊕ Fin (40 * a ^ 2) × Φ)
      ≤ 81 * a ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    exact ClusterRelationReduction.cluster_dimension_le_cubic hcard
  have hbdd : ∀ p, Bounded2 (2 ^ (81 * a ^ 3)) (clusterPolynomials (40 * a ^ 2) ξ p) :=
    ClusterRelationReduction.clusterPolynomials_bounded hL hξ (ClusterRelationReduction.two_pow_add_one_le_cubic_exp ha)
  have hALeTwoPow : (a : ℝ) ≤ 2 ^ (81 * a ^ 3) := by
    exact_mod_cast (ClusterRelationReduction.nat_lt_two_pow_self2 a).le.trans ((Nat.le_succ _).trans
        (ClusterRelationReduction.two_pow_add_one_le_cubic_exp ha))
  have hLogHeightE : ∀ l : Option (Fin (40 * a ^ 2)) × σ, Height.logHeight₁ ((e l.1 l.2 : ℤ) : ℚ) ≤
      2 ^ (81 * a ^ 3) * J :=
    fun l => (ClusterRelationReduction.log_height_int_cast_le_of_abs_le_exp (mul_nonneg (Nat.cast_nonneg a) hJPos.le)
        (he l.1 l.2)).trans
      (mul_le_mul_of_nonneg_right hALeTwoPow hJPos.le)
  have hJ' : ((m + 2) ^ relationExponent (3 * (81 * a ^ 3) + 2) : ℕ) ≤ J := by
    rw [show 3 * (81 * a ^ 3) + 2 = 243 * a ^ 3 + 2 by ring]; exact hIndexJ
  have hMemAux := hMem (81 * a ^ 3) m (40 * a ^ 2) M ρ _ (Option (Fin (40 * a ^ 2)) × σ)
    (Option (Fin (40 * a ^ 2)) × Φ ⊕ Fin (40 * a ^ 2) × Φ) (fun l => (e l.1 l.2 : ℚ))
        (clusterPolynomials (40 * a ^ 2) ξ)
    ⟨fun j => (some j, i), fun j j' h => Option.some_injective _ (congrArg Prod.fst h)⟩ J
        hCone hCardSum
    (by omega) hM hbdd hLogHeightE hJ'
    (by push_cast; exact ClusterRelationReduction.cluster_radius_le_exp_half ha' hc1 hA1 hRhoLeTwoExp hBaseLeExp hJEq4 hu0)
    (by push_cast; exact ClusterRelationReduction.cluster_color_factor_lt_radius_pow ha (by omega) hc1 hA1
          (Nat.cast_nonneg M) hLeJ hJEq4 hu0 hRhoLower2 hBaseLeExp)
  rcases hMemAux with h | h
  · rw [show 3 * (81 * a ^ 3) + 2 = 243 * a ^ 3 + 2 by ring] at h
    exact h
  · exact absurd h hcol

end ArithBounds.CountingFieldsBounds2.TowerConstants2
