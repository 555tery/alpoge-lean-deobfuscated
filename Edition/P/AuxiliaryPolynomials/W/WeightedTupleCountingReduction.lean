/- Reading edition
Rewrites constrained sums over digit tuples as weighted counts and combines first moment
and tail estimates to derive the required counting inequality.
-/

import P.AuxiliaryPolynomials.W.WeightedExponentCountingEstimates

open scoped ENNReal BigOperators

namespace ArithmeticCore.AuxiliaryPolynomials

private lemma tsum_const_of_iff_lt (r : ℕ → Prop) [DecidablePred r] (n : ℕ) (a : ℝ≥0∞)
    (h : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  have hf : (fun c => if r c then a else 0) = fun c => if c < n then a else 0 := by
    funext c
    simp only [h c]
  rw [hf, tsum_eq_sum (s := Finset.range n) (fun c hc => by simp_all)]
  rw [Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private lemma tsum_subtype_eq_ite {γ : Type*} (r : γ → Prop) [DecidablePred r] (F : γ → ℝ≥0∞) :
    ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private lemma tsum_triple_mul_eq_prod {ι β : Type*} (g : ι × β → ℝ≥0∞) (h : β → ℝ≥0∞) :
    ∑' x : ι × β × β, g (x.1, x.2.1) * h x.2.2 = (∑' x : ι × β, g x) * ∑' b, h b := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  exact ((Equiv.prodAssoc ι β β).tsum_eq fun x => g (x.1, x.2.1) * h x.2.2).symm

private lemma tsum_restricted_triple_factor2 {ι β : Type*} (r : ι × β → Prop) [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [tsum_subtype_eq_ite (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2]
  rw [← tsum_triple_mul_eq_prod (fun z : ι × β => if r z then w z.2 else 0) w]
  refine tsum_congr fun x => ?_
  split_ifs <;> simp

private lemma tsum_add_lt_eq_tsub_mul {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) = ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_const_of_iff_lt _ (X - u a) (w a) fun c => by dsimp only; omega

private lemma mul_tsum_eq_tsum_pairs {β : Type*} (f g : β → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' exists_fourth_roots : β × β, f exists_fourth_roots.1 * g exists_fourth_roots.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private lemma tsum_triple_le_eq_tsub_mul {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' exists_fourth_roots : β × β, ((X + 1 - (u exists_fourth_roots.1 + u exists_fourth_roots.2) : ℕ) : ℝ≥0∞) * (w exists_fourth_roots.1 * w exists_fourth_roots.2) := by
  rw [tsum_subtype_eq_ite (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun exists_fourth_roots =>
    tsum_const_of_iff_lt _ (X + 1 - (u exists_fourth_roots.1 + u exists_fourth_roots.2)) (w exists_fourth_roots.1 * w exists_fourth_roots.2) fun c => by
      dsimp only; omega

private lemma tsum_split_first_multiplier {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a => tsum_const_of_iff_lt _ (u a - (Y + V)) (w a) fun s => by
      dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private lemma exponentialTail_nonneg (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ exponentialTail m D i T := by
  unfold exponentialTail
  have he : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have hl : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have hlog : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hl
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg hlog (by positivity))

theorem weightedDimensionCount : countingReduction := by
  intro hExistsMeasure hUpperEstimate q p m D i N T hq hp hT hm hi hApply
  obtain ⟨hZPos, hComapTop, μ, hμ0, hμ, hK⟩ := hExistsMeasure p m T hp hT
  have hTwoPLe := hUpperEstimate p m D i T hp hT hm hi
  set y := geometricRatio p m T with hy
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => y ^ tailLevelWeightedDegree p a with hw
  set Z := geometricWeightSum p m T with hDataZ
  have hZAux8 : Z = ∑' a, w a := rfl
  set K := ∑' a, (tailSlotDegree p a : ℝ≥0∞) * w a with hKDef
  have hK' : K = ENNReal.ofReal μ * Z := hK
  set X := (D + i) * p ^ m with hX
  set A := ∑' a, ((X - tailSlotDegree p a : ℕ) : ℝ≥0∞) * w a with hA
  set setB := ∑' z : (ℕ × ℕ) × (Fin m → ℕ),
    (if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < tailSlotDegree p z.2 then w z.2 else 0) with hBMax
  set R := ENNReal.ofReal ((p : ℝ) ^ m * exponentialTail m D i T) with hR
  have hSetAux : ∑' x : LowSlotExponents p m D i, y ^ (tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2) = A * Z := by
    simp only [pow_add]
    exact (tsum_restricted_triple_factor2 (fun z : ℕ × (Fin m → ℕ) => z.1 + tailSlotDegree p z.2 < X) w).trans
      (by rw [tsum_add_lt_eq_tsub_mul]; rfl)
  have hSum2 : ∑' x : ChartExponents p m D i, y ^ (tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2) = setB * Z := by
    simp only [pow_add]
    exact tsum_restricted_triple_factor2 (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < tailSlotDegree p z.2) w
  have hPointSum : ∑' x : CandidateExponents p m N, y ^ (tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2) =
      ∑' exists_fourth_roots : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (tailSlotDegree p exists_fourth_roots.1 + tailSlotDegree p exists_fourth_roots.2) : ℕ) : ℝ≥0∞) * (w exists_fourth_roots.1 * w exists_fourth_roots.2) := by
    simp only [pow_add]
    exact tsum_triple_le_eq_tsub_mul (tailSlotDegree p) w (N * p ^ m)
  have hSumLeMul : A + K + setB ≤ (X + R) * Z := by
    have h1 : A + K = X * Z + ∑' a, ((tailSlotDegree p a - X : ℕ) : ℝ≥0∞) * w a := by
      rw [hZAux8, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      refine tsum_congr fun a => ?_
      rw [← add_mul, ← add_mul]
      congr 1
      exact_mod_cast (show X - tailSlotDegree p a + tailSlotDegree p a = X + (tailSlotDegree p a - X) by omega)
    have hsplit := tsum_split_first_multiplier (tailSlotDegree p) w (D * p ^ m) (i * p ^ m)
    rw [show D * p ^ m + i * p ^ m = X by rw [hX]; ring] at hsplit
    calc A + K + setB = X * Z + (∑' a, ((tailSlotDegree p a - X : ℕ) : ℝ≥0∞) * w a + setB) := by
          rw [h1, add_assoc]
      _ ≤ X * Z + R * Z := by
          gcongr
          rw [hBMax, ← hsplit]
          exact hTwoPLe
      _ = (X + R) * Z := by rw [add_mul]
  have hNormProd : (q : ℝ≥0∞) * (X + R) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
    have hpc := exponentialTail_nonneg m D i hT
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
    have hTwoLe7 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have key : (q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * exponentialTail m D i T) ≤
        ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
      rw [hX]
      push_cast [Nat.cast_sub hq]
      unfold HarmonicDegreeBound at hApply
      have h1 := mul_le_mul_of_nonneg_right hApply hp0
      have h2 := mul_le_mul_of_nonneg_left hμ (show (0 : ℝ) ≤ q - 2 by linarith)
      linarith
    calc (q : ℝ≥0∞) * (X + R) = ENNReal.ofReal ((q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * exponentialTail m D i T)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) := ENNReal.ofReal_le_ofReal key
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hU : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤
      ∑' x : CandidateExponents p m N, y ^ (tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2) + (K * Z + Z * K) := by
    rw [hPointSum, hKDef, hZAux8, mul_tsum_eq_tsum_pairs w w, mul_tsum_eq_tsum_pairs, mul_tsum_eq_tsum_pairs,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun exists_fourth_roots => ?_
    have hc : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) ≤
        ((N * p ^ m + 1 - (tailSlotDegree p exists_fourth_roots.1 + tailSlotDegree p exists_fourth_roots.2) : ℕ) : ℝ≥0∞) + tailSlotDegree p exists_fourth_roots.1 + tailSlotDegree p exists_fourth_roots.2 := by
      exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
    calc _ ≤ (((N * p ^ m + 1 - (tailSlotDegree p exists_fourth_roots.1 + tailSlotDegree p exists_fourth_roots.2) : ℕ) : ℝ≥0∞) + tailSlotDegree p exists_fourth_roots.1 + tailSlotDegree p exists_fourth_roots.2) *
          (w exists_fourth_roots.1 * w exists_fourth_roots.2) := by gcongr
      _ = _ := by ring
  have hK3 : K * Z ≠ ⊤ := by
    rw [hK']
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hComapTop) hComapTop
  rw [hSetAux, hSum2]
  have h1 : q * (A * Z + setB * Z) + q * (K * Z) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + setB * Z) + q * (K * Z) = q * ((A + K + setB) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ (((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal           μ) * (Z * Z) :=
          by gcongr
      _ = _ := by rw [hK']; ring
  have hTwoLe7 : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h2 : q * (A * Z + setB * Z) + 2 * (K * Z) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := by
    have hNonzero : ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK3
    refine (ENNReal.add_le_add_iff_right hNonzero).mp ?_
    calc _ = q * (A * Z + setB * Z) + q * (K * Z) := by rw [hTwoLe7]; ring
      _ ≤ _ := h1
  have hNAux2 : ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hComapTop hComapTop)
  have h3 : q * (A * Z + setB * Z) + 2 * (K * Z) <
      ∑' x : CandidateExponents p m N, y ^ (tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2) + 2 * (K * Z) :=
    calc _ ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := h2
      _ < ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right hNAux2 (mul_ne_zero hZPos hZPos)
      _ = ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
      _ ≤ _ := hU
      _ = _ := by ring
  exact lt_of_add_lt_add_right h3

end ArithmeticCore.AuxiliaryPolynomials
