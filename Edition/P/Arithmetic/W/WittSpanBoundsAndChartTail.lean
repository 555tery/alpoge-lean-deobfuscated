/- Reading edition
Extends Witt span bound calculus with bounded unit products and triangular matrix
inverses, then combines these with weight index estimates to prove chart tail reduction
and segment block transfer.
-/

import P.Arithmetic.W.WittSubstitutionFiltrationLemmas
import P.Arithmetic.W.WittStageCoefficientBoundReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittSpanCalculus
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound weightedSpanLawsStatement)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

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

theorem evaluatedFiltration_le_of_bounded (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {η' : Type}
    (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, WittWeightBound p K n w c (y l)) (k : ℝ) : evalSpace p K n y k ≤
        evalSpace p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem weighted_span_bound_mono7 (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S}
    (ha : WittWeightBound p K n w c a) : WittWeightBound p K n w c' a := fun j hj =>
  eval_space_monotone hL w (by gcongr) (ha j hj)

theorem weighted_span_bound_int_cast3 (hL : weightedSpanLawsStatement) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    WittWeightBound p K n w c (z : WittVector p S) :=
  weighted_span_bound_mono7 hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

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
    {f : ι → WittVector p S} (h : ∀ i ∈ s, WittWeightBound p K n w c (f i)) :
        WittWeightBound p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_span_bound_zero hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weighted_span_bound_add3 hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem weighted_span_bound_prod (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, WittWeightBound p K n w (c i) (f i)) :
    WittWeightBound p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_span_bound_one hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact weighted_span_bound_mul3 hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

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

theorem weighted_span_bound_det (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, WittWeightBound p K n w c (M i j)) :
    WittWeightBound p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine weighted_span_bound_sum3 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := weighted_span_bound_mul3 hL w (weighted_span_bound_int_cast3 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (witt_span_bound_prod_card hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem weighted_span_bound_adjugate_entry (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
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

theorem coeff_zero_pow_mem_evaluatedFiltration (hL : weightedSpanLawsStatement) (w : η → WittVector p S) (hn : 0 < n) (l : η)
    (k : ℕ) :
    (w l).coeff 0 ^ k ∈ evalSpace p K n w k := by
  simpa using pow_mem_evaluated_filtration hL w (coeff_zero_mem_evaluatedFiltration_one hL w hn l) k

theorem coeff_zero_mul_eq_one_of_mul_eq_one {a a' : WittVector p S} (h : a * a' = 1) :
    a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem isBoundedUnit_mul (hL : weightedSpanLawsStatement) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ}
    {a b : WittVector p S}
    (ha : isBoundedUnit p m K w c a) (hb : isBoundedUnit p m K w c' b) :
        isBoundedUnit p m K w (c + c') (a * b) := by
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
  exact ⟨weighted_span_bound_mono7 hL w (by exact_mod_cast h) ha, a', haLe,
      weighted_span_bound_mono7 hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem isUnit_coeff_zero_of_isBoundedUnit {m : ℕ} {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S}
    (ha : isBoundedUnit p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', haLe, -⟩ := ha
  have h := coeff_zero_mul_eq_one_of_mul_eq_one haLe
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem witt_span_bound_matrix_mul_entry (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ]
    {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S))
    (hA : ∀ i k, WittWeightBound p K n w c (A i k))
    (hB : ∀ k j, WittWeightBound p K n w c' (B k j)) (i : ι) (j : μ) :
        WittWeightBound p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact weighted_span_bound_sum3 hL w _ fun k _ => weighted_span_bound_mul3 hL w (hA i k) (hB k j)

theorem exists_bounded_inverse_of_bounded_unit_det (hL : weightedSpanLawsStatement) {m : ℕ} (w : η → WittVector p S) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S))
    (h : ∀ i j, WittWeightBound p K (m + 1) w c (M i j))
    (hd : isBoundedUnit p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, WittWeightBound p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', hDegreeLe, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hDegreeLe, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hDegreeLe, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact weighted_span_bound_mul3 hL w hd' (weighted_span_bound_adjugate_entry hL w M h i j)

end ArithmeticCore.FixedDegree2.WittSpanCalculus

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound weightedSpanLawsStatement)
open ArithmeticCore.FixedDegree2.WittSpanCalculus

namespace ChartTailBoundReduction

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem is_bounded_unit_prod {ι : Type} [Fintype ι] (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, isBoundedUnit p m K w c (f i)) :
    isBoundedUnit p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact witt_span_bound_prod_card hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact witt_span_bound_prod_card hL w Finset.univ fun i _ => hf' i

theorem exists_bounded_triangular_inverse {N : ℕ} (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, WittWeightBound p K (m + 1) w c (a i k)) (hd : ∀ i, isBoundedUnit p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, WittWeightBound p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have hDetAux4 : isBoundedUnit p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := is_bounded_unit_prod hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := exists_bounded_inverse_of_bounded_unit_det hL w a h hDetAux4
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem arith_bound_pow_five {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) =
        2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end ChartTailBoundReduction

open ChartTailBoundReduction in
theorem chart_tail_bound_reduction : ChartTailBoundReduction := by
  intro hL lin toPoint2 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB
      I hI hIndexWeightEq
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.cut_parameter_bounds
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, hMemAll⟩ := hC.admissibleScale_weightTarget
  obtain ⟨-, -, hfEq⟩ := hMemAll f
  obtain ⟨-, hZeroTerm, hfr, -⟩ := hfEq j
  obtain ⟨⟨-, u', huu', -⟩, ⟨hWitness, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hvPrimeSpec : isBoundedUnit p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', hWitness⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, WittWeightBound p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hSpan : ∀ i k, WittWeightBound p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact weighted_span_bound_mono7 hL w (by exact_mod_cast Nat.add_le_add_left
                                                   (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (weighted_span_bound_mul3 hL w (hb (i, k)) (weighted_span_bound_pow3 hL w hv' (P.σ j k)))
  have hdiag : ∀ i, isBoundedUnit p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact isBoundedUnit_mono hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (isBoundedUnit_mul hL w ((hU j).2 f i) (isBoundedUnit_pow hL w hvPrimeSpec (P.σ j i)))
  have hTriangle : a.BlockTriangular id := fun i k hki => by
    rw [ha, hZeroTerm (i, k) hki, zero_mul]
  obtain ⟨M, haM, htBound, hM⟩ := exists_bounded_triangular_inverse hL w a hTriangle hSpan hdiag
  have hEvalCompat5 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.auxiliary z j = P.chart2 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [Wiring.auxiliary, Wiring.chart2, Matrix.mul_apply, ha]
    calc z.x l * P.eventual_base_mem z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.eventual_base_mem z j l k) := by
          linear_combination (-(z.x l * P.eventual_base_mem z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.eventual_base_mem z j l k * hEvalCompat5 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hRecover : P.chart2 z j f = P.auxiliary z j * M := by
    rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := toPoint2 hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.auxiliary z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => htBound (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 hIndexWeightEq)
  rw [hRecover]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (eval_space_monotone hL w ?_) key
  exact_mod_cast arith_bound_pow_five (s := s) (r := r) (by omega) (by omega)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace SegmentBlockMatrixTransfer

theorem weighted_sum_eq_indexWeight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : WittMultiIndex dep) :
    ∑ l, slotDegree p b l = Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) b := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem witt_weight_le_index {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : WittMultiIndex fun _ : κ => m + 1) :
    Finsupp.weight (fun v : CoordIndex (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have hWitness : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem finsupp_prod_pow_mem_filtration {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have hPowBound8 : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
    intro v e
    induction e with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      convert hmul _ _ _ _ ih (hf v) using 2
      push_cast
      ring
  unfold Finsupp.prod
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact hmul _ _ _ _ (hPowBound8 v (b v)) ih

end SegmentBlockMatrixTransfer

open SegmentBlockMatrixTransfer in
theorem segment_block_matrix_transfer : SegmentBlockMatrixTransfer := by
  intro hSL hL4 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := hL4 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := hSL p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : CoordIndex (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have hRealization : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [hRealization, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases hProb3 : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, hWitness, hi, hk⟩ := hProb3
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero hWitness ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp hWitness]
    simp [hz]
  push Not at hProb3
  obtain ⟨hAction4, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hZeroTerm : ∀ i k, i ∉ A → k ∈ A → slotDegree p b (i, k) = 0 := by
    intro i k hi hk
    simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v hWitness => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (hProb3 v hWitness (h ▸ hi))
    · simp
  have hFrame : Finsupp.weight (fun v : CoordIndex (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : CoordIndex (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← weighted_sum_eq_indexWeight, ← weighted_sum_eq_indexWeight, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have hVanish3 := witt_weight_le_index (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, slotDegree p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, slotDegree p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← hAction4 i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => hZeroTerm i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, slotDegree p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, slotDegree p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have hProdBound := finsupp_prod_pow_mem_filtration (evalSpace p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ hProdBound
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : CoordIndex (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) /
            p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : CoordIndex (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤
        θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight
                           (fun v : CoordIndex (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end ArithmeticCore.FixedDegree2

end
