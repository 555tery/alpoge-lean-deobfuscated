/- Reading edition
Develops closure rules for weighted span bounds on Witt vectors under sums, products,
powers, determinants, adjugates and matrix products, and constructs bounded inverses of
matrices with boundedly invertible determinant.
-/

import P.Arithmetic.W.WittSubstitutionInterfaceStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittSpanCalculus
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound weightedSpanLawsStatement)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem eval_space_monotone (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {k k' : ℝ} (h : k ≤ k') :
    evalSpace p K n w k ≤ evalSpace p K n w k' :=
  (hL p K n η S w).1 h

theorem mul_mem_filtration (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {a b : ℝ} {y z : S}
    (hy : y ∈ evalSpace p K n w a) (hz : z ∈ evalSpace p K n w b) : y * z ∈ evalSpace p K n w (a + b) :=
  (hL p K n η S w).2.2.1 a b y z hy hz

theorem pow_mem_evaluated_filtration (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {a : ℝ} {y : S}
    (hy : y ∈ evalSpace p K n w a) : ∀ k : ℕ, y ^ k ∈ evalSpace p K n w (k * a)
  | 0 => by simpa using (hL p K n η S w).2.1
  | k + 1 => by
    have e : ((k + 1 : ℕ) : ℝ) * a = k * a + a := by push_cast; ring
    rw [pow_succ, e]
    exact mul_mem_filtration hL w (pow_mem_evaluated_filtration hL w hy k) hy

theorem evaluatedFiltration_le_of_bounded (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {η' : Type} (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, WittWeightBound p K n w c (y l)) (k : ℝ) : evalSpace p K n y k ≤ evalSpace p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem weighted_span_bound_mono6 (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c') {a : WittVector p S}
    (ha : WittWeightBound p K n w c a) : WittWeightBound p K n w c' a := fun j hj =>
  eval_space_monotone hL w (by gcongr) (ha j hj)

theorem weighted_span_bound_int_cast3 (hL : weightedSpanLawsStatement) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    WittWeightBound p K n w c (z : WittVector p S) :=
  weighted_span_bound_mono6 hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem weighted_span_bound_zero (hL : weightedSpanLawsStatement) (w : η → WittVector p S) (c : ℕ) :
    WittWeightBound p K n w c (0 : WittVector p S) := by
  simpa using weighted_span_bound_int_cast3 (K := K) hL w c 0

theorem weighted_span_bound_one (hL : weightedSpanLawsStatement) (w : η → WittVector p S) (c : ℕ) :
    WittWeightBound p K n w c (1 : WittVector p S) := by
  simpa using weighted_span_bound_int_cast3 (K := K) hL w c 1

theorem weighted_span_bound_generator (hL : weightedSpanLawsStatement) (w : η → WittVector p S) (l : η) :
    WittWeightBound p K n w 1 (w l) :=
  (hL p K n η S w).2.2.2.1 l

theorem weighted_span_bound_add3 (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : WittWeightBound p K n w c a) (hb : WittWeightBound p K n w c b) : WittWeightBound p K n w c (a + b) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a b ha hb).1

theorem weighted_span_bound_neg2 (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : WittWeightBound p K n w c a) : WittWeightBound p K n w c (-a) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a a ha ha).2

theorem witt_span_bound_sub (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : WittWeightBound p K n w c a) (hb : WittWeightBound p K n w c b) : WittWeightBound p K n w c (a - b) := by
  rw [sub_eq_add_neg]
  exact weighted_span_bound_add3 hL w ha (weighted_span_bound_neg2 hL w hb)

theorem weighted_span_bound_mul3 (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : WittWeightBound p K n w c a) (hb : WittWeightBound p K n w c' b) : WittWeightBound p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

theorem weighted_span_bound_sum3 (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, WittWeightBound p K n w c (f i)) : WittWeightBound p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_span_bound_zero hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weighted_span_bound_add3 hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem weighted_span_bound_prod (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, WittWeightBound p K n w (c i) (f i)) :
    WittWeightBound p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_span_bound_one hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact weighted_span_bound_mul3 hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_span_bound_prod_card (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, WittWeightBound p K n w c (f i)) :
    WittWeightBound p K n w (s.card * c : ℕ) (∏ i ∈ s, f i) := by
  have e : s.card * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, smul_eq_mul]
  rw [e]
  exact weighted_span_bound_prod hL w s h

theorem weighted_span_bound_pow3 (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : WittWeightBound p K n w c a) : ∀ k : ℕ, WittWeightBound p K n w (k * c : ℕ) (a ^ k)
  | 0 => by simpa using weighted_span_bound_one hL w 0
  | k + 1 => by
    have e : (k + 1) * c = k * c + c := by ring
    rw [pow_succ, e]
    exact weighted_span_bound_mul3 hL w (weighted_span_bound_pow3 hL w ha k) ha

theorem weighted_span_bound_det (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, WittWeightBound p K n w c (M i j)) :
    WittWeightBound p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine weighted_span_bound_sum3 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := weighted_span_bound_mul3 hL w (weighted_span_bound_int_cast3 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (witt_span_bound_prod_card hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem weighted_span_bound_adjugate_entry (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {ι :
    Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, WittWeightBound p K n w c (M i j)) (i j : ι) :
    WittWeightBound p K n w (Fintype.card ι * c : ℕ) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine weighted_span_bound_det hL w _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact weighted_span_bound_one hL w c
    · exact weighted_span_bound_zero hL w c
  · exact h a b

omit [CharP K p] in
theorem witt_span_bound_teichmuller2 {w : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (ha : WittWeightBound p K n w c a) : WittWeightBound p K n w c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact ha 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]
    exact Submodule.zero_mem _

theorem coeff_zero_mem_evaluatedFiltration_one (hL : weightedSpanLawsStatement) (w : η → WittVector p S) (hn : 0 < n) (l : η) :
    (w l).coeff 0 ∈ evalSpace p K n w 1 := by
  refine eval_space_monotone hL w ?_ (weighted_span_bound_generator hL w l 0 hn)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_mul, zero_add, pow_one, div_le_one (by positivity)]
  exact le_self_pow₀ hp (by omega)

theorem coeff_zero_pow_mem_evaluatedFiltration (hL : weightedSpanLawsStatement) (w : η → WittVector p S) (hn : 0 < n) (l : η) (k : ℕ) :
    (w l).coeff 0 ^ k ∈ evalSpace p K n w k := by
  simpa using pow_mem_evaluated_filtration hL w (coeff_zero_mem_evaluatedFiltration_one hL w hn l) k

theorem coeff_zero_mul_eq_one_of_mul_eq_one {a a' : WittVector p S} (h : a * a' = 1) : a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem isBoundedUnit_mul (hL : weightedSpanLawsStatement) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : isBoundedUnit p m K w c a) (hb : isBoundedUnit p m K w c' b) : isBoundedUnit p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', haLe, ha'⟩ := ha
  obtain ⟨hb, b', hbSq, hb'⟩ := hb
  exact ⟨weighted_span_bound_mul3 hL w ha hb, a' * b', by rw [mul_mul_mul_comm, haLe, hbSq, one_mul],
      weighted_span_bound_mul3 hL w ha' hb'⟩

theorem isBoundedUnit_pow (hL : weightedSpanLawsStatement) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : isBoundedUnit p m K w c a) (k : ℕ) : isBoundedUnit p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', haLe, ha'⟩ := ha
  exact ⟨weighted_span_bound_pow3 hL w ha k, a' ^ k, by rw [← mul_pow, haLe, one_pow], weighted_span_bound_pow3 hL w ha' k⟩

theorem isBoundedUnit_mono (hL : weightedSpanLawsStatement) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : isBoundedUnit p m K w c a) : isBoundedUnit p m K w c' a := by
  obtain ⟨ha, a', haLe, ha'⟩ := ha
  exact ⟨weighted_span_bound_mono6 hL w (by exact_mod_cast h) ha, a', haLe, weighted_span_bound_mono6 hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem isUnit_coeff_zero_of_isBoundedUnit {m : ℕ} {w : η → WittVector p S} {c : ℕ} {a : WittVector p S}
    (ha : isBoundedUnit p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', haLe, -⟩ := ha
  have h := coeff_zero_mul_eq_one_of_mul_eq_one haLe
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem witt_span_bound_matrix_mul_entry (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ] {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S)) (hA : ∀ i k, WittWeightBound p K n w c (A i k))
    (hB : ∀ k j, WittWeightBound p K n w c' (B k j)) (i : ι) (j : μ) : WittWeightBound p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact weighted_span_bound_sum3 hL w _ fun k _ => weighted_span_bound_mul3 hL w (hA i k) (hB k j)

theorem exists_bounded_inverse_of_bounded_unit_det (hL : weightedSpanLawsStatement) {m : ℕ} (w : η →
    WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, WittWeightBound p K (m + 1) w c (M i j))
    (hd : isBoundedUnit p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, WittWeightBound p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', hDegreeLe, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hDegreeLe, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hDegreeLe, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact weighted_span_bound_mul3 hL w hd' (weighted_span_bound_adjugate_entry hL w M h i j)

end ArithmeticCore.FixedDegree2.WittSpanCalculus
