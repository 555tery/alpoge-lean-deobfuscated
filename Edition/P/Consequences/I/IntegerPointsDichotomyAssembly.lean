/- Reading edition
Combines branch, pole space, fraction and case-count hypotheses via reduction to a monic
irreducible factor and iterated growth bounds to show integer points on a curve are few or
polynomially parametrized.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs
public import P.Arithmetic.F.FunctionFieldModelExistence

public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open Polynomial Real ArithmeticCore.V.Vojta ArithmeticResults.Curves2

namespace PlanePointDichotomy

private def combinedBound (G : ℕ → ℕ) (n : ℕ) : ℕ := G (G ((n + 2) ^ 4) * (n + 1))

private theorem swap_coeff_coeff (p : ℚ[X][X]) (i k : ℕ) :
    ((Bivariate.swap p).coeff k).coeff i = (p.coeff i).coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = k <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

private theorem coeff_natDegree_le_iff_swap (p : ℚ[X][X]) (n : ℕ) :
    (∀ i, (p.coeff i).natDegree ≤ n) ↔ (Bivariate.swap p).natDegree ≤ n := by
  constructor
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    ext i
    rw [swap_coeff_coeff, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hk)
  · intro h i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [← swap_coeff_coeff, coeff_eq_zero_of_natDegree_lt (h.trans_lt hk), coeff_zero]

private theorem coeff_natDegree_le_of_dvd {p q : ℚ[X][X]} {n : ℕ} (hq : q ∣ p) (hp : p ≠ 0)
    (h : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ i, (q.coeff i).natDegree ≤ n := by
  rw [coeff_natDegree_le_iff_swap] at h ⊢
  refine (natDegree_le_of_dvd (map_dvd Bivariate.swap hq) fun h0 => hp ?_).trans h
  exact Bivariate.swap.injective (h0.trans (map_zero _).symm)

private theorem isUnit_leadingCoeff_of_dvd_monic {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) : IsUnit q.leadingCoeff := by
  obtain ⟨r, rfl⟩ := h
  have := hP.leadingCoeff
  rw [leadingCoeff_mul] at this
  exact ⟨⟨q.leadingCoeff, r.leadingCoeff, this, by rw [mul_comm]; exact this⟩, rfl⟩

private theorem natDegree_pos_of_irreducible_dvd {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    0 < q.natDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hq.not_isUnit
  rw [eq_C_of_natDegree_eq_zero h0]
  have := isUnit_leadingCoeff_of_dvd_monic hP h
  rw [leadingCoeff, h0] at this
  exact this.map C

private theorem exists_monic_irreducible_factor2 {P q : ℚ[X][X]} (hP : P.Monic) (h : q ∣ P) (hq : Irreducible q) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧ ∀ a b : ℚ, Q.evalEval a b = 0 ↔ q.evalEval a b = 0 := by
  obtain ⟨c, hc1⟩ : ∃ c : ℚ[X], c * q.leadingCoeff = 1 := ⟨_, (isUnit_leadingCoeff_of_dvd_monic hP h).val_inv_mul⟩
  have hcu : IsUnit c := ⟨⟨c, q.leadingCoeff, hc1, by rw [mul_comm]; exact hc1⟩, rfl⟩
  have hc : IsUnit (C c : ℚ[X][X]) := hcu.map C
  refine ⟨C c * q, ?_, (irreducible_isUnit_mul hc).2 hq, hc.mul_left_dvd.2 h, fun a b => ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hc1
  · rw [evalEval_mul, evalEval_C, mul_eq_zero, or_iff_right]
    have := (hcu.map (evalRingHom a)).ne_zero
    rwa [coe_evalRingHom] at this

private theorem exists_irreducible_factor_card_le {P : ℚ[X][X]} (hP : P.Monic) {T : Finset (Fin 2 → ℤ)}
    (hT : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) (hNonzero : T.Nonempty) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧
      T.card ≤ P.natDegree * (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
  set m := UniqueFactorizationMonoid.factors P with hm
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP.ne_zero
  have hcover : ∀ z ∈ T, ∃ q ∈ m, q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := by
    intro z hz
    have h0 := hT z hz
    rw [← hu, evalEval_mul, evalEval_multiset_prod] at h0
    have hu0 : evalEval (z 0 : ℚ) (z 1 : ℚ) (u : ℚ[X][X]) ≠ 0 := by
      have := (u.isUnit.map (evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ))).ne_zero
      rwa [coe_evalEvalRingHom] at this
    obtain ⟨q, hq, hqPos2⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_right hu0))
    exact ⟨q, hq, hqPos2⟩
  have hdeg : m.card ≤ P.natDegree := by
    have h1 : m.prod.natDegree ≤ P.natDegree := natDegree_le_of_dvd ⟨u, hu.symm⟩ hP.ne_zero
    have h0 : (0 : ℚ[X][X]) ∉ m := fun h => (UniqueFactorizationMonoid.irreducible_of_factor 0 h).ne_zero rfl
    rw [natDegree_multiset_prod m h0] at h1
    have h2 := Multiset.card_nsmul_le_sum (s := m.map natDegree) (a := 1) (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact natDegree_pos_of_irreducible_dvd hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
        (UniqueFactorizationMonoid.irreducible_of_factor q hq))
    simp only [Multiset.card_map, smul_eq_mul, mul_one] at h2
    omega
  obtain ⟨z, hz⟩ := hNonzero
  obtain ⟨q₀, hq₀, -⟩ := hcover z hz
  obtain ⟨q, hq, hmax⟩ := m.toFinset.exists_max_image
    (fun q => (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card) ⟨q₀, Multiset.mem_toFinset.2 hq₀⟩
  rw [Multiset.mem_toFinset] at hq
  obtain ⟨Q, hQ2, hQi, hQP, hQz⟩ := exists_monic_irreducible_factor2 hP (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    (UniqueFactorizationMonoid.irreducible_of_factor q hq)
  refine ⟨Q, hQ2, hQi, hQP, ?_⟩
  rw [Finset.filter_congr fun z _ => hQz (z 0 : ℚ) (z 1 : ℚ)]
  calc T.card ≤ (m.toFinset.biUnion fun q => T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨q', hq', hqPrimePos⟩ := hcover z hz
        exact Finset.mem_biUnion.2 ⟨q', Multiset.mem_toFinset.2 hq', Finset.mem_filter.2 ⟨hz, hqPrimePos⟩⟩
    _ ≤ ∑ q ∈ m.toFinset, (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := Finset.card_biUnion_le
    _ ≤ m.toFinset.card • (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card :=
        Finset.sum_le_card_nsmul _ _ _ hmax
    _ ≤ P.natDegree * (T.filter fun z => q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0).card := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le m).trans hdeg)

private theorem degreeLe_mono {Q : ℚ[X][X]} {n m : ℕ} (h : DegreeLe2 Q n) (hnm : n ≤ m) : DegreeLe2 Q m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem heightBounded_mono {Q : ℚ[X][X]} {J J' : ℝ} {T : Finset (Fin 2 → ℤ)} (h : PlanePointsInBox Q J T) (hIndexJ : J ≤ J') :
    PlanePointsInBox Q J' T :=
  fun z hz => ⟨fun i => ((h z hz).1 i).trans (exp_le_exp.2 hIndexJ), (h z hz).2⟩

private theorem fractionData_mono {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : FractionBounds S d a A B) : FractionBounds S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem twoPoleData_mono {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : TwoPoleData S d a T) : TwoPoleData S d b T := by
  obtain ⟨A, B, p, r, α, β, E, hf, h1, h2, h3, h4, h5, h6, h7, hAuxBound, hGrowth, hAux2, hEleven⟩ := h
  exact ⟨A, B, p, r, α, β, E, fractionData_mono hab hf, h1, h2, h3, h4, h5.trans hab, h6.trans hab, h7, hAuxBound, hGrowth,
    hAux2.trans hab, hEleven⟩

private theorem ellipticData_mono {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}
    (hab : a ≤ b) (h : SplitCubicData S d a T) : SplitCubicData S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, fractionData_mono hab hf, fractionData_mono hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem le_add_two_pow_four2 (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem pow_four_le_combinedBound_arg {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) :=
  (hG.lowerTail _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))

private theorem G_pow_four_le_combined {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : G ((n + 2) ^ 4) ≤ combinedBound G n :=
  hG.1 (((hG.lowerTail _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))))

private theorem G_succ_le_combined {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : G (n + 1) ≤ combinedBound G n :=
  hG.1 ((show n + 1 ≤ (n + 2) ^ 4 from (by omega : n + 1 ≤ n + 2).trans (Nat.le_self_pow (by norm_num) _)).trans
    (pow_four_le_combinedBound_arg hG n))

private theorem sixteen_mul_cube_le_combinedBound {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : 16 * n ^ 3 ≤ combinedBound G n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans ((pow_four_le_combinedBound_arg hG n).trans (hG.lowerTail _).le)

private theorem combined_le_iterate_six {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : combinedBound G n ≤ G^[6] n := by
  have a1 : (n + 2) ^ 4 ≤ G^[2] n := hG.mul_le_next_iterate2 (i := 1) (by simpa using (hG.lowerTail n).le)
    (by have := hG.add_two_le_growth n; simp only [Function.iterate_one]; omega)
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.growth_le_step a1
  have a3 : n + 1 ≤ G^[3] n := by have := hG.add_le_iterate 3 n; omega
  have hMulLeftLe : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := hG.val_prod_le_add a2 a3
  exact (hG.growth_le_step hMulLeftLe).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)

private theorem mul_combined_le_iterate_seven {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : n * combinedBound G n ≤ G^[7] n :=
  hG.val_prod_le_add (hG.le_growth_iterate 6 n) (combined_le_iterate_six hG n)

private theorem dichotomy_of_card_le {n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (hIndexJ : 0 ≤ J) (h : T.card ≤ B) :
    SmallOrParametrized (fun _ => B) n J T := by
  left
  calc (T.card : ℝ) ≤ B := by exact_mod_cast h
    _ ≤ B * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp (by positivity))

private theorem dichotomy_weaken {G : ℕ → ℕ} {m n B : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (hIndexJ : 0 ≤ J)
    (h : SmallOrParametrized G m J T) (hnm : n ≤ m) (hB : G m ≤ B) : SmallOrParametrized (fun _ => B) n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    refine h.trans (mul_le_mul (by exact_mod_cast hB) (exp_le_exp.2 ?_) (exp_pos _).le (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_left hIndexJ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · right
    refine ⟨p, T', hT', hc.trans (Nat.mul_le_mul_right _ hB), fun i => (hp i).trans hB, fun x hx => ?_⟩
    obtain ⟨s, hs1, hSqrtLe4⟩ := hs x hx
    exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hIndexJ)), hSqrtLe4⟩

private theorem dichotomy_lift_subset {G' : ℕ → ℕ} {n B : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (hIndexJ : 0 ≤ J)
    (h : SmallOrParametrized (fun _ => B) n J T₀) (hsub : T₀ ⊆ T) (hcard : T.card ≤ n * T₀.card) (h1 : n * B ≤ G' n)
    (h2 : B ≤ G' n) : SmallOrParametrized G' n J T := by
  rcases h with h | ⟨p, T', hT', hc, hp, hs⟩
  · left
    calc (T.card : ℝ) ≤ n * T₀.card := by exact_mod_cast hcard
      _ ≤ n * (B * exp (J / (n + 1))) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ((n * B : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
      _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (exp_pos _).le
  · right
    refine ⟨p, T', hT'.trans hsub, ?_, fun i => (hp i).trans h2, fun x hx => ?_⟩
    · calc T.card ≤ n * T₀.card := hcard
        _ ≤ n * (B * T'.card) := Nat.mul_le_mul_left _ hc
        _ = n * B * T'.card := by ring
        _ ≤ G' n * T'.card := Nat.mul_le_mul_right _ h1
    · obtain ⟨s, hs1, hSqrtLe4⟩ := hs x hx
      exact ⟨s, hs1.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hIndexJ)), hSqrtLe4⟩

private theorem dichotomy_of_case_data {D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop}
    (mono : ∀ {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (Fin 2 → ℤ)}, a ≤ b → D S d a T →
      D S d b T)
    {G : ℕ → ℕ} (hG : Good G) (scaled : NumberFieldDescendable G D) (count : PlaneDataCountingBound G D) {n : ℕ} {J : ℝ} (hIndexJ : 1 ≤ J)
    {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (hm : Q.Monic) (hi : Irreducible Q) (hd : DegreeLe2 Q n)
    (hz : PlanePointsInBox Q J T) (hD : D (k := AlgebraicClosure ℚ) (fun _ => True) Q.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ combinedBound G n * exp (J / (n + 1)) := by
  obtain ⟨F, _, _, hF, hDF⟩ := scaled Q.natDegree ((n + 2) ^ 4) J T (hd.1.trans (le_add_two_pow_four2 n)) hIndexJ
    (fun z hzBound3 => (hz z hzBound3).1) hD
  have hLevelAux := pow_four_le_combinedBound_arg hG n
  have h1 : 1 ≤ G ((n + 2) ^ 4) := by have := hG.add_two_le_growth ((n + 2) ^ 4); omega
  have hFirst : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by exact_mod_cast h1
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hArith2 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.val_add_le (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h2 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) * (n + 1) := hArith2.trans hF'
  have hJ1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have hJLe : J ≤ G ((n + 2) ^ 4) * J := by nlinarith
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := (le_add_two_pow_four2 n).trans hLevelAux
  have hc := count (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * J) Q T F hJ1 hm hi (degreeLe_mono hd hn)
    (heightBounded_mono hz hJLe) ⟨hF.1.trans hF', hF.2⟩ (mono h2 hDF)
  refine hc.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

private theorem irreducible_dichotomy (branch : LaurentBranchExistence) (poleSubmodule : SinglePoleDimensionBound)
    (genus_le_one_dichotomy : RationalOrCubicModel)
    (fraction : BoundedFractionRepresentation) (rationalReduction : RationalModelReduction) (cubicReduction :
        CubicModelReduction) (common : CommonZeroBound)
    {G : ℕ → ℕ} (hG : Good G) (high : UniformAffineZeroCountBound G) (bounded_descent_two_pole_data :
        NumberFieldDescendable G TwoPoleData)
    (bounded_descent_split_cubic_data : NumberFieldDescendable G SplitCubicData) (polynomial :
        ParametrizedPlaneDichotomy G) (unitCount : PlaneDataCountingBound G TwoPoleData)
    (splitCubicCount : PlaneDataCountingBound G SplitCubicData) {n : ℕ} {J : ℝ} (hIndexJ : 1 ≤ J) {Q : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)}
    (hm : Q.Monic) (hi : Irreducible Q) (hd : DegreeLe2 Q n) (hz : PlanePointsInBox Q J T) :
    SmallOrParametrized (fun _ => combinedBound G n) n J T := by
  have hJNonneg : 0 ≤ J := by linarith
  have hpos : 0 < Q.natDegree := natDegree_pos_of_irreducible_dvd hm dvd_rfl hi
  by_cases hSingle4 : ∀ z ∈ T, (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0
  · refine dichotomy_of_card_le hJNonneg (le_trans ?_ (sixteen_mul_cube_le_combinedBound hG n))
    have hNonzero : derivative Q ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative Q).natDegree < Q.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative Q).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (Fin 2 → ℤ)) ⊆ {z : Fin 2 → ℤ | Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧
        (derivative Q).evalEval (z 0 : ℚ) (z 1 : ℚ) = 0} := fun z hzBound3 => ⟨(hz z hzBound3).2, hSingle4 z hzBound3⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n Q (derivative Q) hm hi hd hNonzero hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at hSingle4
  obtain ⟨z, hzBound3, hZero⟩ := hSingle4
  obtain ⟨K, _, _, t, y, hCongr3⟩ := ArithmeticCore.IntegralPointCounting2.SaturatedFiltration.function_field_model_exists Q hi hpos
  obtain ⟨hReduction, ι, hι⟩ := branch K Q t y (z 0 : ℚ) (z 1 : ℚ) hm hCongr3 (hz z hzBound3).2 hZero
  by_cases hg : 2 ≤ ArithmeticResults.Curves2.genus2 ℚ K
  · refine dichotomy_of_card_le hJNonneg (le_trans ?_ (G_succ_le_combined hG n))
    have hLevelSet := high n ℚ K Q t y hReduction hg hCongr3 hd hm.isPrimitive
    rw [Module.finrank_self] at hLevelSet
    have hsub : (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) '' ↑T ⊆ {p : ℚ × ℚ | Q.evalEval p.1 p.2 = 0} := by
      rintro _ ⟨z, hzBound3, rfl⟩
      exact (hz z hzBound3).2
    have hinj : Set.InjOn (fun z : Fin 2 → ℤ => ((z 0 : ℚ), (z 1 : ℚ))) ↑T := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq, Int.cast_inj] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2
    have h := Set.encard_le_encard hsub
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h.trans hLevelSet
  have hV : ∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, HasBoundedSinglePole ι j f := by
    intro j
    obtain ⟨V, h1, h2⟩ := poleSubmodule K Q t y (z 0 : ℚ) (z 1 : ℚ) ι hm hCongr3 (hz z hzBound3).2 hZero hReduction hι j
    exact ⟨V, by omega, h2⟩
  have hModelAux8 := (genus_le_one_dichotomy K ι hReduction hV).elim
    (rationalReduction fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm hCongr3 hReduction hd hι hz)
    (cubicReduction fraction K Q t y (z 0 : ℚ) (z 1 : ℚ) ι n J T hm hCongr3 hReduction hd hι hz)
  rcases hModelAux8 with hp | hu | hc
  · exact dichotomy_weaken hJNonneg (polynomial _ J Q T hIndexJ hm (degreeLe_mono hd (le_add_two_pow_four2 n)) hz hp)
      (le_add_two_pow_four2 n)
      (G_pow_four_le_combined hG n)
  · exact Or.inl (dichotomy_of_case_data (D := TwoPoleData) twoPoleData_mono hG bounded_descent_two_pole_data
      unitCount hIndexJ hm hi hd hz hu)
  · exact Or.inl (dichotomy_of_case_data (D := SplitCubicData) ellipticData_mono hG bounded_descent_split_cubic_data
      splitCubicCount hIndexJ hm hi hd hz hc)

end PlanePointDichotomy

open PlanePointDichotomy in
theorem integer_points_dichotomy (branch : LaurentBranchExistence) (poleSubmodule : SinglePoleDimensionBound)
    (genus_le_one_dichotomy : RationalOrCubicModel)
    (fraction : BoundedFractionRepresentation) (rationalReduction : RationalModelReduction) (cubicReduction :
        CubicModelReduction) (common : CommonZeroBound)
    (G G' : ℕ → ℕ) (hG : ArithmeticCore.V.Vojta.Lift G G') (high : ArithmeticResults.Curves2.UniformAffineZeroCountBound G)
    (bounded_descent_two_pole_data : NumberFieldDescendable G TwoPoleData) (bounded_descent_split_cubic_data :
        NumberFieldDescendable G SplitCubicData) (polynomial : ParametrizedPlaneDichotomy G)
    (unitCount : PlaneDataCountingBound G TwoPoleData) (splitCubicCount : PlaneDataCountingBound G SplitCubicData) :
        PlanePointDichotomy G' := by
  intro n J P T hIndexJ hP hd hz
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  rcases T.eq_empty_or_nonempty with rfl | hT
  · left
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨Q, hQ2, hQi, hQP, hcard⟩ := exists_irreducible_factor_card_le hP (fun z hzBound3 => (hz z hzBound3).2) hT
  have hQAux : DegreeLe2 Q n :=
    ⟨(natDegree_le_of_dvd hQP hP.ne_zero).trans hd.1, coeff_natDegree_le_of_dvd hQP hP.ne_zero hd.2⟩
  have hZero2 : PlanePointsInBox Q J (T.filter fun z => Q.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) := fun z hzBound3 => by
    rw [Finset.mem_filter] at hzBound3
    exact ⟨(hz z hzBound3.1).1, hzBound3.2⟩
  exact dichotomy_lift_subset hJNonneg (irreducible_dichotomy branch poleSubmodule genus_le_one_dichotomy
      fraction rationalReduction cubicReduction common hG.1 high
    bounded_descent_two_pole_data bounded_descent_split_cubic_data polynomial unitCount splitCubicCount hIndexJ
        hQ2 hQi hQAux hZero2) (Finset.filter_subset _ _)
    (hcard.trans (Nat.mul_le_mul_right _ hd.1)) (hG.le (mul_combined_le_iterate_seven hG.1 n) (by norm_num))
    (hG.le (combined_le_iterate_six hG.1 n) (by norm_num))

end ArithmeticResults.IntegralPointCounting
