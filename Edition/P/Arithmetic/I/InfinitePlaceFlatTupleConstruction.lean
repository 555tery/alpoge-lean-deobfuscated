/- Reading edition
Combines fractional ideal approximation with constant Taylor jet criteria to construct
auxiliary tuples satisfying relation, height, and infinite place order bounds.
-/

import P.Arithmetic.E.ExplicitAbcArithmeticStatements

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private theorem infinite_place_le_house9 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem house_le_of_forall_infinite_place_le6 {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem log_house_le_of_infinite_place_le_exp3 {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : logHouse x ≤ c := by
  unfold logHouse
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (house_le_of_forall_infinite_place_le6 h)

private theorem infinite_place_le_exp_of_log_house_le {x : 𝓞 F} {c : ℝ} (h : logHouse x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold logHouse at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (infinite_place_le_house9 v _).trans ((le_max_right _ _).trans h)

private theorem constant_two_jet_of_mem_different_rad (hT : ZeroDifferentialGivesConstantTwoJet) (hL : LocalPowerCriterionForZeroDifferential) {x : 𝓞 F} (hx : x ∈ differentTimesRadical F) :
    HasConstantTaylorJet 2 x := by
  refine hT _ x (hL F x fun v e hd _ => ?_)
  have hWitness : v.asIdeal ^ (e - 1) ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have hN : 0 < Ideal.absNorm (v.asIdeal ^ (e - 1)) := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hWitness)
  refine ⟨0, Ideal.absNorm (v.asIdeal ^ (e - 1)), Ideal.absNorm_mem _, hN, ?_⟩
  rw [zero_pow hN.ne', sub_zero]
  exact Ideal.le_of_dvd hd hx

private theorem one_le_abs_discr : 1 ≤ |(discr F : ℝ)| := by
  have := Int.one_le_abs (discr_ne_zero F); exact_mod_cast this

private theorem norm_different_rad_le_discr_sq : (Ideal.absNorm (differentTimesRadical F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := by
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs := absNorm_differentIdeal F (𝓞 F)
  have hNonzero : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [hD]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hMemRadical : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hNonzero) (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h : Ideal.absNorm (differentTimesRadical F) ≤ (discr F).natAbs ^ 2 := by
    rw [differentTimesRadical, map_mul, ← hD, sq]; exact Nat.mul_le_mul_left _ hMemRadical
  calc (Ideal.absNorm (differentTimesRadical F) : ℝ) ≤ (((discr F).natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ = |(discr F : ℝ)| ^ 2 := by push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl

private theorem different_times_radical_ne_bot : differentTimesRadical F ≠ ⊥ := by
  intro h
  have := norm_different_rad_le_discr_sq (F := F)
  have h0 : Ideal.absNorm (differentTimesRadical F) = 0 := Ideal.absNorm_eq_zero_iff.2 h
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [absNorm_differentIdeal F (𝓞 F)]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h' =>
    hD (Ideal.absNorm_eq_zero_iff.2 (le_bot_iff.1 (h' ▸ Ideal.le_radical)))
  have hD' : differentIdeal ℤ (𝓞 F) ≠ ⊥ := fun h' => hD (Ideal.absNorm_eq_zero_iff.2 h')
  exact mul_ne_zero hD' hR h

private theorem discr_log_bound_le_finrank_mul_half_theta {θ : ℝ} (hθ : taylorJetHeightBound 2 F ≤ θ) :
    2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * idealApproximationConstant F) ≤ finrank ℚ F * (θ / 2) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLogDegree : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hOneLeFinrank
  have hR : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg one_le_abs_discr) hd.le
  have hc : Real.log (3 * idealApproximationConstant F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
    unfold idealApproximationConstant
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) =
        6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_exp]
    push_cast; ring
  have h6 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
  have hlog : Real.log |(discr F : ℝ)| = finrank ℚ F * logRootDiscriminant F := by
    unfold logRootDiscriminant; field_simp
  unfold taylorJetHeightBound at hθ
  push_cast at hθ
  have key : 3 * logRootDiscriminant F + Real.log 6 + 2 * Real.log (finrank ℚ F) ≤ θ / 2 := by nlinarith
  rw [hc, hlog]
  nlinarith [mul_le_mul_of_nonneg_left key hd.le]

private theorem exists_nonzero_ideal_mem_in_place_bounds (hB : fractionalIdealPlaceBounds) (T : InfinitePlace F → ℝ) (hT : ∀ v, 0 < T v)
    (hsum : 2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * idealApproximationConstant F) ≤
      ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, u ∈ differentTimesRadical F ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < idealApproximationConstant F := by unfold idealApproximationConstant; positivity
  have h3μ : (0 : ℝ) < 3 * idealApproximationConstant F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * idealApproximationConstant F) with hConstDef7
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have hMult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hProdBound : ((Ideal.absNorm (differentTimesRadical F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * idealApproximationConstant F) := by
      simp only [hConstDef7, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMult]
    push_cast
    calc (Ideal.absNorm (differentTimesRadical F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := norm_different_rad_le_discr_sq
      _ ≤ _ := by
        rw [h1, h2, ← Real.exp_log (pow_pos (one_pos.trans_le one_le_abs_discr) 2), Real.log_pow]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((differentTimesRadical F : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 different_times_radical_ne_bot) hN (by rw [FractionalIdeal.coeIdeal_absNorm]; exact hProdBound)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have hWitness := hw v
    have e1 : idealApproximationConstant F * N v = T v / 3 := by simp only [hConstDef7]; field_simp
    have e2 : 3 * idealApproximationConstant F * N v = T v := by simp only [hConstDef7]; field_simp
    exact ⟨e1 ▸ hWitness.1, e2 ▸ hWitness.2⟩
  refine ⟨y, hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

private theorem coe_ne_zero_of_ne_zero2 {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by exact_mod_cast hx

private theorem infinite_place_pos_of_ne_zero3 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (coe_ne_zero_of_ne_zero2 hx)

private theorem log_house_le_of_log_infinite_place_le {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : logHouse x ≤ c :=
  log_house_le_of_infinite_place_le_exp3 hc fun v => (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero3 hx v)).1 (h v)

private theorem log_infinite_place_mul (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (infinite_place_pos_of_ne_zero3 hx v).ne' (infinite_place_pos_of_ne_zero3 hy v).ne']

private theorem log_infinite_place_pow (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem log_bounds_of_exp_div_three_le {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

private theorem inr_auxiliary_weights (r : ℕ) (j : Fin 3) : RelationIndex3.lossWeight (.inr j : RelationIndex3 r) = ![1, 2, r + 2, 7, 7] := rfl

private theorem inr_form_weights (r : ℕ) (j : Fin 3) :
    RelationIndex3.formWeight (.inr j : RelationIndex3 r) = ![1, 1, 1, 1, 2, r + 2] := by
  ext s; fin_cases s <;> rfl

private theorem aeval_inr_forms_and_relation (a b : 𝓞 F) (r : ℕ) (j : Fin 3) (t : Fin 5 → 𝓞 F) :
    (∀ s, aeval (localAssignment a b t) (RelationIndex3.tripleForm (.inr j : RelationIndex3 r) s) =
      ![![a, b, a + b] j, ![b, a, a] j, ![a, b, a + b] j, t 0, t 1, t 2] s) ∧
    aeval (localAssignment a b t) (RelationIndex3.constraintPolynomial (.inr j : RelationIndex3 r)) = t 2 * ![a, b, a + b] j - t 0 ^ r * (t 1 * ![b, a, a] j) := by
  constructor
  · intro s
    fin_cases s <;> fin_cases j <;>
      simp [RelationIndex3.tripleForm, RelationIndex3.selectedLinearForm, RelationIndex3.snd, RelationIndex3.top, RelationIndex3.shift, RelationIndex3.eventual_base_mem, RelationIndex3.constraintVariable, localAssignment]
  · fin_cases j <;> simp [RelationIndex3.constraintPolynomial, RelationIndex3.selectedLinearForm, RelationIndex3.snd, RelationIndex3.top, RelationIndex3.scaleParameter, RelationIndex3.shift, RelationIndex3.eventual_base_mem,
      RelationIndex3.constraintVariable, RelationIndex3.e, RelationIndex3.k, localAssignment]

private theorem base_pair_bounds_at_minimum {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : BoundedIntegralRepresentation x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ logHouse (![a, b, a + b] j) ≤ θ ∧ logHouse (![b, a, a] j) ≤ θ ∧
    ![a, b, a + b] j ∈ differentTimesRadical F ∧ ![b, a, a] j ∈ differentTimesRadical F ∧
    ∀ v : InfinitePlace F, (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
      v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![b, a, a] j : 𝓞 F) : F) ∧
      Real.exp (θ - 4) ≤ v ((![b, a, a] j : 𝓞 F) : F) := by
  obtain ⟨⟨_, hNonzero⟩, ⟨ha, hb'⟩, ⟨hla, hlb, hPointEq, _⟩, hControl4⟩ := hb
  have ha0 : a ≠ 0 := fun h => hNonzero (by rw [h]; ring)
  have hNonneg6 : b ≠ 0 := fun h => hNonzero (by rw [h]; ring)
  have hSumNe : a + b ≠ 0 := fun h => hNonzero (by rw [h]; ring)
  have hAddMem5 : a + b ∈ differentTimesRadical F := Ideal.add_mem _ ha hb'
  have e3 : Real.exp (θ - 4) ≤ Real.exp (θ - 3) := Real.exp_le_exp.2 (by linarith)
  fin_cases j
  · refine ⟨ha0, hNonneg6, hla, hlb, ha, hb', fun v hWitness => ?_⟩
    have h1 : v (a : F) ≤ v (b : F) := hWitness 1
    exact ⟨h1, e3.trans ((hControl4 v).trans (max_eq_right h1).le)⟩
  · refine ⟨hNonneg6, ha0, hlb, hla, hb', ha, fun v hWitness => ?_⟩
    have h1 : v (b : F) ≤ v (a : F) := hWitness 0
    exact ⟨h1, e3.trans ((hControl4 v).trans (max_eq_left h1).le)⟩
  · refine ⟨hSumNe, ha0, hPointEq, hla, hAddMem5, ha, fun v hWitness => ?_⟩
    have h0 : v ((a + b : 𝓞 F) : F) ≤ v (a : F) := hWitness 0
    have hTriangle : v (b : F) ≤ v ((a + b : 𝓞 F) : F) + v (a : F) := by
      have h := v.1.add_le ((a + b : 𝓞 F) : F) (-(a : F))
      have e : ((a + b : 𝓞 F) : F) + -(a : F) = (b : F) := by push_cast; ring
      rw [e, AbsoluteValue.map_neg] at h
      exact h
    have he : 2 * Real.exp (θ - 4) ≤ Real.exp (θ - 3) := by
      rw [show θ - 3 = (θ - 4) + 1 by ring, Real.exp_add]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos (θ - 4)]
    have hmax : max (v (a : F)) (v (b : F)) ≤ 2 * v (a : F) := max_le (by linarith [apply_nonneg v (a : F)])
      (by linarith)
    refine ⟨h0, ?_⟩
    have := (hControl4 v).trans hmax
    show Real.exp (θ - 4) ≤ v (a : F)
    linarith

private theorem sum_mult_mul_log_infinite_place_nonneg2 {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (infinite_place_pos_of_ne_zero3 hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

theorem infinite_place_estimate_of_auxiliary_data : InfinitePlaceTripleReduction := by
  intro hR hT hL hB F _ _ x θ a b r j hr hThetaCoe hb
  obtain ⟨hLowerBound, hlNonempty, hll, hll', hlm, hIndep43, hMin2⟩ := base_pair_bounds_at_minimum hb j
  have hTheta16 : taylorJetHeightBound 2 F ≤ θ := hb.le.2.2.2
  have hEvalEq6 := fun t => (aeval_inr_forms_and_relation (F := F) a b r j t).1
  have hrel := fun t => (aeval_inr_forms_and_relation (F := F) a b r j t).2
  set l : 𝓞 F := ![a, b, a + b] j
  set l' : 𝓞 F := ![b, a, a] j
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hR5 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hTheta : 0 ≤ θ := by linarith
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hMult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∀ v : InfinitePlace F, Real.log (v (l : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero3 hLowerBound v)).2 (infinite_place_le_exp_of_log_house_le hll v)
  have hA' : ∀ v : InfinitePlace F, Real.log (v (l' : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero3 hlNonempty v)).2 (infinite_place_le_exp_of_log_house_le hll' v)
  have hDivLeHalf : θ / r ≤ θ / 2 := div_le_div_of_nonneg_left hTheta (by norm_num) hR5
  have hSum6 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (θ - (θ - Real.log (v (l : F))) / r)) := by
    simp only [Real.log_exp]
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - (θ - Real.log (v (l : F))) / r) =
        finrank ℚ F * (θ - θ / r) + (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r := by
      rw [Finset.sum_div, ← hMult, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      field_simp
      ring
    rw [e]
    have h2 : 0 ≤ (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r :=
      div_nonneg (sum_mult_mul_log_infinite_place_nonneg2 hLowerBound) hr0.le
    have h3 := mul_le_mul_of_nonneg_left (show θ / 2 ≤ θ - θ / r by linarith) hd.le
    linarith
  have hSumBound11 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (2 * θ - Real.log (v (l : F)))) := by
    simp only [Real.log_exp]
    calc finrank ℚ F * (θ / 2) ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * θ := by
          rw [← Finset.sum_mul, hMult]; nlinarith
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (by linarith [hA v]) (Nat.cast_nonneg _)
  obtain ⟨t0, hValT0Upper, htNeZero, hPos12⟩ := exists_nonzero_ideal_mem_in_place_bounds hB (fun v => Real.exp (θ - (θ - Real.log (v (l : F))) / r))
    (fun v => Real.exp_pos _) ((discr_log_bound_le_finrank_mul_half_theta hTheta16).trans hSum6)
  obtain ⟨μ, hμm, hMuNeZero, hμ⟩ := exists_nonzero_ideal_mem_in_place_bounds hB (fun v => Real.exp (2 * θ - Real.log (v (l : F))))
    (fun v => Real.exp_pos _) ((discr_log_bound_le_finrank_mul_half_theta hTheta16).trans hSumBound11)
  have hτ : ∀ v : InfinitePlace F, θ - (θ - Real.log (v (l : F))) / r - Real.log 3 ≤ Real.log (v (t0 : F)) ∧
      Real.log (v (t0 : F)) ≤ θ - (θ - Real.log (v (l : F))) / r := fun v =>
    log_bounds_of_exp_div_three_le (infinite_place_pos_of_ne_zero3 htNeZero v) (hPos12 v)
  have hm : ∀ v : InfinitePlace F, 2 * θ - Real.log (v (l : F)) - Real.log 3 ≤ Real.log (v (μ : F)) ∧
      Real.log (v (μ : F)) ≤ 2 * θ - Real.log (v (l : F)) := fun v => log_bounds_of_exp_div_three_le (infinite_place_pos_of_ne_zero3 hMuNeZero v) (hμ v)
  have hq : ∀ v : InfinitePlace F, 0 ≤ (θ - Real.log (v (l : F))) / r := fun v =>
    div_nonneg (by linarith [hA v]) hr0.le
  have hqr : ∀ v : InfinitePlace F, (r : ℝ) * ((θ - Real.log (v (l : F))) / r) = θ - Real.log (v (l : F)) :=
    fun v => mul_div_cancel₀ _ hr0.ne'
  have hENonneg : μ * l ≠ 0 := mul_ne_zero hMuNeZero hLowerBound
  have hnNonneg : μ * t0 ^ r * l' ≠ 0 := mul_ne_zero (mul_ne_zero hMuNeZero (pow_ne_zero _ htNeZero)) hlNonempty
  have hLog3 : ∀ v : InfinitePlace F,
      Real.log (v ((μ * l : 𝓞 F) : F)) = Real.log (v (μ : F)) + Real.log (v (l : F)) := fun v =>
    log_infinite_place_mul v hMuNeZero hLowerBound
  have hLogN2 : ∀ v : InfinitePlace F, Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
      Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)) := fun v => by
    rw [log_infinite_place_mul v (mul_ne_zero hMuNeZero (pow_ne_zero _ htNeZero)) hlNonempty, log_infinite_place_mul v hMuNeZero (pow_ne_zero _ htNeZero),
      log_infinite_place_pow]
  have hSizeAux16 : ∀ v : InfinitePlace F, (r : ℝ) * Real.log (v (t0 : F)) ≤ r * θ - (θ - Real.log (v (l : F))) ∧
      r * θ - (θ - Real.log (v (l : F))) - r * Real.log 3 ≤ r * Real.log (v (t0 : F)) := by
    intro v
    have h1 := mul_le_mul_of_nonneg_left (hτ v).2 hr0.le
    have h2 := mul_le_mul_of_nonneg_left (hτ v).1 hr0.le
    rw [mul_sub, hqr v] at h1
    rw [mul_sub, mul_sub, hqr v] at h2
    exact ⟨h1, h2⟩
  have hAuxBound15 : logHouse t0 ≤ θ := log_house_le_of_log_infinite_place_le htNeZero hTheta fun v => by linarith [(hτ v).2, hq v]
  have hlAux2 : logHouse (μ * l) ≤ 2 * θ := log_house_le_of_log_infinite_place_le hENonneg (by linarith) fun v => by
    rw [hLog3]; linarith [(hm v).2]
  have hln : logHouse (μ * t0 ^ r * l') ≤ (r + 2) * θ := log_house_le_of_log_infinite_place_le hnNonneg (mul_nonneg (by positivity) hTheta) fun v => by
    rw [hLogN2]; nlinarith [(hm v).2, (hSizeAux16 v).1, hA' v]
  have hBase4 : ∀ v : InfinitePlace F, v ((1 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((1 : 𝓞 F) : F) = 1 := by norm_cast
    rw [e, map_one]; exact Real.one_le_exp (by positivity)
  have hZeroTerm : ∀ v : InfinitePlace F, v ((0 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((0 : 𝓞 F) : F) = 0 := by norm_cast
    rw [e, map_zero]; exact (Real.exp_pos _).le
  refine ⟨![t0, μ * l, μ * t0 ^ r * l', 1, 0], ⟨⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [inr_auxiliary_weights]
    fin_cases i
    · show HasConstantTaylorJet 2 t0 ∧ logHouse t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨constant_two_jet_of_mem_different_rad hT hL hValT0Upper, by rw [Nat.cast_one, one_mul]; exact hAuxBound15⟩
    · show HasConstantTaylorJet 2 (μ * l) ∧ logHouse (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨constant_two_jet_of_mem_different_rad hT hL (Ideal.mul_mem_left _ _ hlm), by push_cast; exact hlAux2⟩
    · show HasConstantTaylorJet 2 (μ * t0 ^ r * l') ∧ logHouse (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨constant_two_jet_of_mem_different_rad hT hL (Ideal.mul_mem_left _ _ hIndep43), by push_cast; exact hln⟩
    · show HasConstantTaylorJet 2 (1 : 𝓞 F) ∧ logHouse (1 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨by simpa using (hR (𝓞 F) 2).1 1, log_house_le_of_infinite_place_le_exp3 (by positivity) hBase4⟩
    · show HasConstantTaylorJet 2 (0 : 𝓞 F) ∧ logHouse (0 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨constant_two_jet_of_mem_different_rad hT hL (Ideal.zero_mem _), log_house_le_of_infinite_place_le_exp3 (by positivity) hZeroTerm⟩
  · rw [hrel]
    show μ * t0 ^ r * l' * l - t0 ^ r * (μ * l * l') = 0
    ring
  · intro s
    rw [hEvalEq6, inr_form_weights]
    fin_cases s
    · show l ≠ 0 ∧ logHouse l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hLowerBound, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show l' ≠ 0 ∧ logHouse l' ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hlNonempty, by rw [Nat.cast_one, one_mul]; exact hll'⟩
    · show l ≠ 0 ∧ logHouse l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hLowerBound, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show t0 ≠ 0 ∧ logHouse t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨htNeZero, by rw [Nat.cast_one, one_mul]; exact hAuxBound15⟩
    · show μ * l ≠ 0 ∧ logHouse (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨hENonneg, by push_cast; exact hlAux2⟩
    · show μ * t0 ^ r * l' ≠ 0 ∧ logHouse (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨hnNonneg, by push_cast; exact hln⟩
  · intro v hWitness o
    obtain ⟨hValLe11, hFourth2⟩ := hMin2 v hWitness
    have hAB : Real.log (v (l : F)) ≤ Real.log (v (l' : F)) := Real.log_le_log (infinite_place_pos_of_ne_zero3 hLowerBound v) hValLe11
    have hBSq : θ - 4 ≤ Real.log (v (l' : F)) := (Real.le_log_iff_exp_le (infinite_place_pos_of_ne_zero3 hlNonempty v)).2 hFourth2
    have hLogThree : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have hLogThreeNonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hrAux : (r : ℝ) * Real.log 3 ≤ 2 * r := by nlinarith
    have hFloorLe : (θ - Real.log (v (l : F))) / r ≤ θ - Real.log (v (l : F)) := by
      nlinarith [hqr v, hq v, mul_nonneg (show (0 : ℝ) ≤ r - 1 by linarith) (hq v)]
    have ho : ∀ s, o s = ![θ - Real.log (v (l : F)), θ - Real.log (v (l' : F)), θ - Real.log (v (l : F)),
        θ - Real.log (v (t0 : F)), 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))),
        (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))] s := by
      intro s
      show infiniteOrders (.inr j : RelationIndex3 r) θ a b ![t0, μ * l, μ * t0 ^ r * l', 1, 0] v s = _
      unfold infiniteOrders
      rw [hEvalEq6, inr_form_weights]
      fin_cases s
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l' : F)) = θ - Real.log (v (l' : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (t0 : F)) = θ - Real.log (v (t0 : F)); push_cast; ring
      · show ((2 : ℕ) : ℝ) * θ - Real.log (v ((μ * l : 𝓞 F) : F)) =
          2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F)))
        rw [hLog3]; push_cast; ring
      · show ((r + 2 : ℕ) : ℝ) * θ - Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
          (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))
        rw [hLogN2]; push_cast; ring
    have h0 : o 0 = θ - Real.log (v (l : F)) := ho 0
    have h1 : o 1 = θ - Real.log (v (l' : F)) := ho 1
    have h2 : o 2 = θ - Real.log (v (l : F)) := ho 2
    have h3 : o 3 = θ - Real.log (v (t0 : F)) := ho 3
    have h4 : o 4 = 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))) := ho 4
    have h5 : o 5 = (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F))) := ho 5
    have hValuation := hτ v
    have hMapEq := hm v
    have hAtPlace := hSizeAux16 v
    have hqv := hq v
    have hAv := hA v
    have hAAtPlace := hA' v
    refine ⟨⟨fun s => ?_, ⟨?_, ?_, fun _ => ?_⟩, ?_, ⟨?_, ?_, ?_, fun h => (Bool.false_ne_true h).elim⟩⟩, ?_, ?_⟩
    · fin_cases s
      · show 0 ≤ o 0; rw [h0]; linarith
      · show 0 ≤ o 1; rw [h1]; linarith
      · show 0 ≤ o 2; rw [h2]; linarith
      · show 0 ≤ o 3; rw [h3]; linarith
      · show 0 ≤ o 4; rw [h4]; linarith
      · show 0 ≤ o 5; rw [h5]; linarith
    · rw [h0, h1]; linarith
    · rw [h1, h2]; linarith
    · rw [h0, h2]
    · show ((1 : ℕ) : ℝ) * (o 5 + o 2) = ((r : ℕ) : ℝ) * o 3 + ((1 : ℕ) : ℝ) * (o 4 + o 1)
      rw [h5, h2, h3, h4, h1]; push_cast; ring
    · rw [h0, h1, h2, h3]; linarith
    · rw [h0, h1, h2, h4]; linarith
    · rw [h0, h1, h2, h5]; linarith
    · rw [h1]; linarith
    · rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; linarith

end ArithmeticCore.Flat.ExplicitAbc
