/- Reading edition
Combines coefficient degree estimates, weighted support bounds, and a counting inequality
to construct an auxiliary polynomial whose transformed coefficients vanish at sufficiently
low row weights.
-/

import P.Arithmetic.W.WittSubstitutionInterfaceStatements
import P.Vojta.W.WittChartLeadingCoefficientAssembly
import P.Arithmetic.C.ChartTreeAndWittPolynomialHeightBounds
import P.Arithmetic.S.StagedCommonKernelDimension

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.UniformSelection.AuxVar.HeightEstimates2 ArithmeticCore.V.FourPointHypotheses
open Fintype (card)

section Degrees
variable {σ τ K : Type} [Field K]

private lemma totalDegree_coeff_mul_le {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))

private lemma totalDegree_coeff_pow_le {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact totalDegree_coeff_mul_le ih hP c

private lemma totalDegree_coeff_prod_le {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact totalDegree_coeff_mul_le (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c

end Degrees

private lemma weightedDegeneration_pow {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : WeightedDegeneration w N P) (k : ℕ) : WeightedDegeneration w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using WeightedDegeneration.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

section Spaces
variable (K : Type) [Field K]

private def boundedDegreeSpan (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun k : Fin n → Fin (d + 1) =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (k i : ℕ)) (1 : K))

private lemma finrank_boundedDegreeSpan_le (n d : ℕ) : Module.finrank K (boundedDegreeSpan K n d) ≤ (d + 1) ^ n :=
  (finrank_range_le_card (R := K) _).trans (by simp)

private lemma finite_boundedDegreeSpan (n d : ℕ) : Module.Finite K (boundedDegreeSpan K n d) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

private lemma mem_boundedDegreeSpan {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (h : ∀ c ∈ P.support, ∀ i, c i ≤ d) :
    P ∈ boundedDegreeSpan K n d := by
  classical
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  have hMonomialSmul : monomial c (P.coeff c) = P.coeff c • monomial c (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hMonomialSmul]
  refine Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun i => ⟨c i, Nat.lt_succ_of_le (h c hc i)⟩, ?_⟩)
  ext i
  simp

private lemma exponent_le_of_totalDegree_le2 {n d : ℕ} {P : MvPolynomial (Fin n) K} (h : P.totalDegree ≤ d) :
    ∀ c ∈ P.support, ∀ i, c i ≤ d := by
  intro c hc i
  refine le_trans ?_ ((le_totalDegree hc).trans h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private def monomialCombination2 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ) :
    (T × (Fin n → Fin (d + 1)) → K) →ₗ[K] ChartPolynomial (MvPolynomial (Fin n) K) n m :=
  Fintype.linearCombination K fun x =>
    monomial x.1.1 (monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K))

variable {K}

private lemma coeff_monomialCombination {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (monomialCombination2 K T d u).coeff b = ∑ x : T × (Fin n → Fin (d + 1)), if x.1.1 = b then
      u x • monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K) else 0 := by
  classical
  simp only [monomialCombination2, Fintype.linearCombination_apply, coeff_sum, coeff_smul, coeff_monomial]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

private lemma coeff_monomialCombination_mem_restrictSupport {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (monomialCombination2 K T d u).coeff b ∈ restrictSupport K {a | ∀ i, a i ≤ d} := by
  classical
  rw [coeff_monomialCombination]
  refine Submodule.sum_mem _ fun x _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ((mem_restrictSupport_iff K).2 fun c hc => ?_)
    have hc' := Finset.mem_singleton.1 (support_monomial_subset hc)
    subst hc'
    intro i
    simpa using Nat.lt_succ_iff.1 (x.2 i).isLt
  · exact zero_mem _

private lemma mem_of_mem_support_monomialCombination {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) {b : Fin n × Fin m →₀ ℕ}
    (hb : b ∈ (monomialCombination2 K T d u).support) : b ∈ T := by
  classical
  by_contra hT
  refine (mem_support_iff.1 hb) ?_
  rw [coeff_monomialCombination]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · exact absurd (h ▸ x.1.2) hT
  · rfl

private lemma monomialCombination_ne_zero2 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    {u : T × (Fin n → Fin (d + 1)) → K} (hu : u ≠ 0) : monomialCombination2 K T d u ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hu
  intro h
  have h1 := congrArg (fun q : ChartPolynomial (MvPolynomial (Fin n) K) n m =>
    (q.coeff x₀.1.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (x₀.2 i : ℕ))) h
  simp only [coeff_monomialCombination, coeff_zero_poly, coeff_sum] at h1
  rw [Finset.sum_eq_single x₀] at h1
  · simp only [↓reduceIte, coeff_smul, coeff_monomial, smul_eq_mul, mul_one] at h1
    exact hx₀ h1
  · intro x _ hx
    split_ifs with hb
    · rw [coeff_smul, coeff_monomial]
      split_ifs with hk
      · exfalso
        apply hx
        have h2 : ∀ i, (x.2 i : ℕ) = x₀.2 i := fun i => by
          simpa using congrArg (fun f : Fin n →₀ ℕ => f i) hk
        exact Prod.ext (Subtype.ext hb) (funext fun i => Fin.ext (h2 i))
      · simp
    · simp
  · simp

end Spaces

private lemma weight_homogenized_le_mul_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (chartVariableWeight p) b ≤ m * ∑ i, Finsupp.weight (rowPrimePowerWeight p i) b := by
  simp only [weight_eq_sum4, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  have hsum : ∑ i : Fin n, m * (b v * rowPrimePowerWeight p i v) = m * (b v * p ^ ((v.2 : ℕ) + 1)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp [rowPrimePowerWeight]
  rw [hsum, chartVariableWeight]
  have hSuccLeM : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  calc b v * (((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        = ((v.2 : ℕ) + 1) * (b v * p ^ ((v.2 : ℕ) + 1)) := by ring
    _ ≤ m * (b v * p ^ ((v.2 : ℕ) + 1)) := Nat.mul_le_mul_right _ hSuccLeM

private lemma weight_homogenizedWittCoeff_eq_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (chartVariableWeight p) b = ∑ v ∈ b.support, b v * chartVariableWeight p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

private def reducedCoeffTerm (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → ChartPolynomial (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    ChartPolynomial (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (chartVariableWeight p) b)) * ∏ v ∈ b.support, η v ^ b v

private lemma reducedCoeffs_eq_sum (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → ChartPolynomial (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : ChartPolynomial (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    reducedCoeffs p K D w Δ η q = ∑ b ∈ T, q.coeff b • reducedCoeffTerm p K D w Δ η b := by
  unfold reducedCoeffs
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [reducedCoeffTerm, smul_eq_C_mul, map_mul, mul_assoc]

private lemma arith_bound_lt {n g m D A P : ℕ} (hn : 0 < n) (hg : n ≤ g) (hm : 0 < m) (hD : 0 < D) :
    n * P + (n * (D * P) + 2 * (g * m * D * P) * (n * A) +
      4 * (n + 1) * (A + 1) * (g * m * D * P)) <
      7 * (g + 1) * (A + 1) * (g * m * D) * (P + 1) := by
  have hnLe : n ≤ g * m * D := by
    calc n = n * 1 * 1 := by ring
      _ ≤ g * m * D := Nat.mul_le_mul (Nat.mul_le_mul hg hm) hD
  have hnDLe : n * D ≤ g * m * D := Nat.mul_le_mul_right _ (by nlinarith)
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hTwoLe : 2 ≤ (g + 1) * (A + 1) := by nlinarith
  have e1 : n * P ≤ g * m * D * P := Nat.mul_le_mul_right _ hnLe
  have e2 : n * (D * P) ≤ g * m * D * P := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hnDLe
  have hMulLe : 2 * (g * m * D * P) * (n * A) ≤ 2 * (g * m * D * P) * ((g + 1) * (A + 1)) :=
    Nat.mul_le_mul_left _ hB
  have hFourLe : 4 * (n + 1) * (A + 1) * (g * m * D * P) ≤ 4 * (g + 1) * (A + 1) * (g * m * D * P) := by
    gcongr
  have hTwoMulLe : 2 * (g * m * D * P) ≤ (g + 1) * (A + 1) * (g * m * D * P) := Nat.mul_le_mul_right _ hTwoLe
  have hProdPos : 0 < (g + 1) * (A + 1) * (g * m * D) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by omega) hm) hD)
  nlinarith

private lemma totalDegree_coeff_reducedCoeffs_le (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → ChartPolynomial (MvPolynomial (Fin n) K) n m)
    (q : ChartPolynomial (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤ d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * chartVariableWeight p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (chartVariableWeight p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((reducedCoeffs p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [reducedCoeffs_eq_sum p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [reducedCoeffTerm, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (totalDegree_coeff_prod_le _ _ (fun v => b v * (B * chartVariableWeight p v))
      (fun v _ c' => totalDegree_coeff_pow_le (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * chartVariableWeight p v) = B * Finsupp.weight (chartVariableWeight p) b := by
          rw [weight_homogenizedWittCoeff_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)

private lemma weightedDegeneration_reducedCoeffs (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → ChartPolynomial (MvPolynomial (Fin n) K) n m)
    (q : ChartPolynomial (MvPolynomial (Fin n) K) n m) (hη : ∀ v, WeightedDegeneration (chartVariableWeight p) (chartVariableWeight p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (chartVariableWeight p) b ≤ N) :
    WeightedDegeneration (chartVariableWeight p) N (reducedCoeffs p K D w Δ η q) := by
  unfold reducedCoeffs
  refine WeightedDegeneration.sum2 fun b hb => ?_
  refine ((WeightedDegeneration.C 0 _).mul (WeightedDegeneration.abelianProd fun v _ => weightedDegeneration_pow (hη v) (b v))).mono ?_
  rw [zero_add, ← weight_homogenizedWittCoeff_eq_sum]
  exact hwt b hb

theorem chart_count_le_double_exponential (g δ l y n B : ℕ) (hn : n ≤ g) (hB : B ≤ 2 ^ l)
    (hy : (g + 1) * (3 * l + δ + 10 * g + 30) ≤ 2 ^ y) :
    64 * n * ((7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n * (B ^ n + 1)) ≤
      2 ^ 2 ^ y := by
  have h2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => Nat.lt_two_pow_self
  have a3 : l + 10 * g + 10 ≤ 2 ^ l * 2 ^ (4 * g + 4) := by
    have hTenLePow : 10 * g + 10 ≤ 2 ^ (4 * g + 4) := by
      calc 10 * g + 10 ≤ (4 * g + 1) * 2 ^ 4 := by omega
        _ ≤ 2 ^ (4 * g) * 2 ^ 4 := Nat.mul_le_mul_right _ (h2 _)
        _ = 2 ^ (4 * g + 4) := (pow_add _ _ _).symm
    calc l + 10 * g + 10 ≤ (l + 1) * (10 * g + 10) := by nlinarith
      _ ≤ 2 ^ l * 2 ^ (4 * g + 4) := Nat.mul_le_mul (h2 l) hTenLePow
  have hF : 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      2 ^ (2 * l + δ + 6 * g + 8) := by
    have a1 : g + 1 ≤ 2 ^ g := h2 g
    have a2 : 2 ^ δ + 1 ≤ 2 ^ (δ + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := δ)
      omega
    calc 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        2 ^ 3 * 2 ^ g * 2 ^ (δ + 1) * (2 ^ g * 2 ^ l * (2 ^ l * 2 ^ (4 * g + 4))) := by
          gcongr
          · norm_num
          · omega
      _ = 2 ^ (2 * l + δ + 6 * g + 8) := by ring
  have hB1 : B ^ n + 1 ≤ 2 ^ (l * n + 1) := by
    have h1 : B ^ n ≤ 2 ^ (l * n) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hB n
    have h3 : 1 ≤ 2 ^ (l * n) := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have hn2 : n ≤ 2 ^ n := (Nat.le_succ n).trans (h2 n)
  have hExp : 7 + n + (2 * l + δ + 6 * g + 8) * n + l * n ≤ 2 ^ y := by
    have h4 := Nat.mul_le_mul_left (3 * l + δ + 6 * g + 9) hn
    nlinarith
  calc 64 * n * ((7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n *
        (B ^ n + 1)) ≤
      2 ^ 6 * 2 ^ n * ((2 ^ (2 * l + δ + 6 * g + 8)) ^ n * 2 ^ (l * n + 1)) := by
        gcongr
        norm_num
    _ = 2 ^ (7 + n + (2 * l + δ + 6 * g + 8) * n + l * n) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hExp

theorem exists_auxiliary_chart_polynomial2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (hChartCount : WeightedChartCountBound) (n l y g A : ℕ) (J : Type) [Fintype J] (Δ : J → MvPolynomial (Fin n) K)
    (η : J → Fin n × Fin (2 ^ l) → ChartPolynomial (MvPolynomial (Fin n) K) n (2 ^ l))
    (hη : ∀ j v, WeightedDegeneration (chartVariableWeight p) (chartVariableWeight p v) (η j v) ∧
      ∀ b, ((η j v).coeff b).totalDegree ≤ 4 * (n + 1) * (A + 1) * chartVariableWeight p v)
    (hΔ : ∀ j, (Δ j).totalDegree ≤ n * A) (hn : 0 < n) (hg : n ≤ g) (hp : 2 * 2 ^ l ≤ p)
    (hDoubleExpBound : 64 * n * ((7 * (g + 1) * (A + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n *
      Fintype.card J) ≤ 2 ^ 2 ^ y) :
    ∃ q : ChartPolynomial (MvPolynomial (Fin n) K) n (2 ^ l), q ≠ 0 ∧
      (∀ b, q.coeff b ∈ wittCoeffSpace p K n (2 ^ l)) ∧
      (∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ (l + 10 * n + 10) * p ^ 2 ^ l) ∧
      WeightedDegeneration (chartVariableWeight p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q ∧
      (∀ (e' : Fin n → ℤ) i₀, WeightedDegeneration (rowPrimePowerWeight p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ 2 ^ l)
        (wittPowerSubstitution p _ (2 ^ l) e' i₀ q)) ∧
      ∀ j b, (∃ i, Finsupp.weight (rowPrimePowerWeight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
        (reducedCoeffs p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) (Δ j)
          (η j) q).coeff b = 0 := by
  classical
  have hCS : PowerSubstitutionPreservesFiltration p K := ArithmeticCore.UniformSelection.AuxVar.chartPolynomial p K
  obtain ⟨w₀, hw⟩ := hChartCount p n l y _ hn hp hDoubleExpBound
  set P := p ^ 2 ^ l with hP
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set c := l + 10 * n + 10 with hc
  set T := 7 * (g + 1) * (A + 1) * W * (P + 1) with hT
  have hP0 : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  have hm0 : 0 < 2 ^ l := by positivity
  have hWPos : 0 < W := Nat.mul_pos (Nat.mul_pos (by omega) hm0) (by omega)
  have hTPos : 0 < T := Nat.mul_pos (Nat.mul_pos (by positivity) hWPos) (by omega)
  let G : Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := (finite_weight_le_of_pos (p := p) n (2 ^ l) w₀).toFinset
  have hG : ∀ b, b ∈ G ↔ Finsupp.weight (chartVariableWeight p) b ≤ w₀ := fun b => Set.Finite.mem_toFinset _
  have hCountFilter : ∀ (Q : (Fin n × Fin (2 ^ l) →₀ ℕ) → Prop) [DecidablePred Q],
      (∀ b, Q b → Finsupp.weight (chartVariableWeight p) b ≤ w₀) → {b | Q b}.ncard = (G.filter Q).card := by
    intro Q _ hQ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hG]
    exact ⟨fun h => ⟨hQ b h, h⟩, fun h => h.2⟩
  let Typ := G.filter fun b => Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧ ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ c * P
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀
  let fibreSet : (Fin n → ℤ) × Fin n → Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := fun eiPair => G.filter fun b =>
    Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧ (c + ∑ i, (eiPair.1 i).natAbs) * P < Finsupp.weight (rowPrimePowerWeight p eiPair.2) b
  let sigmaSet := (box ×ˢ (Finset.univ : Finset (Fin n))).sigma fibreSet
  let boundedMonomials := G.filter fun b => Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧
    ∃ i, Finsupp.weight (rowPrimePowerWeight p i) b + (y + 4) * P < l * P
  have hMemFibre : ∀ (e : Fin n → ℤ) (i₀ : Fin n) (b : Fin n × Fin (2 ^ l) →₀ ℕ),
      Finsupp.weight (chartVariableWeight p) b ≤ w₀ →
      (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (rowPrimePowerWeight p i₀) b → e ∈ box := by
    intro e i₀ b hb hlt
    have h1 : Finsupp.weight (rowPrimePowerWeight p i₀) b ≤ w₀ := (weight_mono2 (chart_row_weight_le_total i₀) b).trans hb
    have h2 : ∑ i, (e i).natAbs ≤ (c + ∑ i, (e i).natAbs) * P :=
      (Nat.le_mul_of_pos_right _ hP0).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h3 : (e i).natAbs ≤ w₀ :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le ((e j).natAbs)) (Finset.mem_univ i)).trans
        (by omega)
    rcases Int.natAbs_eq (e i) with h4 | h4 <;> constructor <;> omega
  have hUnionCard : (∑ᶠ (e : Fin n → ℤ) (i₀ : Fin n),
      {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧
        (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (rowPrimePowerWeight p i₀) b}.ncard) = sigmaSet.card := by
    rw [Finset.card_sigma]
    simp_rw [finsum_eq_sum_of_fintype]
    rw [finsum_eq_sum_of_support_subset _ (s := box) ?_, Finset.sum_product]
    · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i₀ _ => hCountFilter _ fun b h => h.1
    · intro e he
      obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 he)
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero hi
      exact Finset.mem_coe.2 (hMemFibre e i₀ b hb.1 hb.2)
  have hMonomialSet2 : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ c * P}.ncard = Typ.card := hCountFilter _ fun b h => h.1
  have hMonomialSet : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (rowPrimePowerWeight p i) b + (y + 4) * P < l * P}.ncard = boundedMonomials.card :=
    hCountFilter _ fun b h => h.1
  rw [hUnionCard, hMonomialSet2, hMonomialSet] at hw
  let qMap := monomialCombination2 K Typ P
  have hQs : ∀ u b, b ∈ (qMap u).support → b ∈ Typ :=
    fun u b hb => mem_of_mem_support_monomialCombination Typ P u hb
  have hCoeffMem : ∀ u b, (qMap u).coeff b ∈ wittCoeffSpace p K n (2 ^ l) :=
    fun u b => coeff_monomialCombination_mem_restrictSupport Typ P u b
  have hCoeffDegLe : ∀ u b, ((qMap u).coeff b).totalDegree ≤ n * P := by
    intro u b
    have hmem := (mem_restrictSupport_iff K).1 (hCoeffMem u b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => P) fun i _ => hmem ha i).trans (by simp)
  have hWeightLe : ∀ b ∈ Typ, Finsupp.weight (chartVariableWeight p) b ≤ W * P := by
    intro b hb
    have h := (Finset.mem_filter.1 hb).2.2
    calc Finsupp.weight (chartVariableWeight p) b ≤ 2 ^ l * ∑ i, Finsupp.weight (rowPrimePowerWeight p i) b := weight_homogenized_le_mul_sum b
      _ ≤ 2 ^ l * ∑ _i : Fin n, c * P := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => h i)
      _ = n * 2 ^ l * c * P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ g * 2 ^ l * D * P := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) (by simp only [hc, hD]; omega))
  have hSupportWeightLe : ∀ u, ∀ b ∈ (qMap u).support, Finsupp.weight (chartVariableWeight p) b ≤ w₀ :=
    fun u b hb => (hG b).1 (Finset.mem_filter.1 (hQs u b hb)).1
  let Z : J → (Fin n × Fin (2 ^ l) →₀ ℕ) → ChartPolynomial (MvPolynomial (Fin n) K) n (2 ^ l) :=
    fun j => reducedCoeffTerm p K D (W * P) (Δ j) (η j)
  let UniformizationHoms : J →
      (ChartPolynomial (MvPolynomial (Fin n) K) n (2 ^ l) →ₗ[K] ChartPolynomial (MvPolynomial (Fin n) K) n (2 ^ l)) :=
    fun j => ∑ a ∈ Typ, ((lcoeff (MvPolynomial (Fin n) K) a).smulRight (Z j a)).restrictScalars K
  have hHoms : ∀ j q, UniformizationHoms j q = ∑ a ∈ Typ, q.coeff a • Z j a := fun j q => by
    simp [UniformizationHoms]
  let ι := {x // x ∈ sigmaSet} ⊕ (J × {x // x ∈ boundedMonomials})
  let f : ι → (Typ × (Fin n → Fin (P + 1)) → K) →ₗ[K] MvPolynomial (Fin n) K := Sum.elim
    (fun x => ((lcoeff (MvPolynomial (Fin n) K) x.1.2).comp
      (wittPowerSubstitution p (MvPolynomial (Fin n) K) (2 ^ l) x.1.1.1 x.1.1.2).toLinearMap).restrictScalars K ∘ₗ
        qMap)
    (fun x => (lcoeff (MvPolynomial (Fin n) K) x.2.1).restrictScalars K ∘ₗ UniformizationHoms x.1 ∘ₗ qMap)
  let polySpaces : ι → Submodule K (MvPolynomial (Fin n) K) :=
    Sum.elim (fun _ => boundedDegreeSpan K n P) (fun _ => boundedDegreeSpan K n (T - 1))
  have hf1 : ∀ x u, f (Sum.inl x) u = (wittPowerSubstitution p _ (2 ^ l) x.1.1.1 x.1.1.2 (qMap u)).coeff x.1.2 :=
    fun _ _ => rfl
  have hf2 : ∀ x u, f (Sum.inr x) u =
      (reducedCoeffs p K D (W * P) (Δ x.1) (η x.1) (qMap u)).coeff x.2.1 := by
    intro x u
    change (UniformizationHoms x.1 (qMap u)).coeff x.2.1 = _
    rw [hHoms, reducedCoeffs_eq_sum p K D (W * P) (Δ x.1) (η x.1) Typ (qMap u) (hQs u)]
  have hfMem : ∀ k u, f k u ∈ polySpaces k := by
    rintro (x | x) u
    · rw [hf1]
      refine mem_boundedDegreeSpan K fun c' hc' i => ?_
      have h := (hCS n (2 ^ l) (MvPolynomial (Fin n) K) x.1.1.1 x.1.1.2 (qMap u)).2.1
        (wittCoeffSpace p K n (2 ^ l)) (hCoeffMem u) x.1.2
      exact (mem_restrictSupport_iff K).1 h hc' i
    · rw [hf2]
      refine mem_boundedDegreeSpan K (exponent_le_of_totalDegree_le2 K ?_)
      have h := totalDegree_coeff_reducedCoeffs_le p K D (W * P) (n * P) (n * A)
        (4 * (n + 1) * (A + 1)) (Δ x.1) (η x.1)
        (qMap u) (hCoeffDegLe u) (hΔ x.1) (fun v c' => (hη x.1 v).2 c')
        (fun b hb => hWeightLe b (hQs u b hb)) x.2.1
      have h2 := arith_bound_lt (A := A) (P := P) hn hg hm0 (show 0 < D by omega)
      exact Nat.le_sub_one_of_lt (lt_of_le_of_lt h h2)
  have hFinite : ∀ k, Module.Finite K (polySpaces k) := by
    rintro (x | x) <;> exact finite_boundedDegreeSpan K n _
  have hcard : Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) = Typ.card * (P + 1) ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hTSubAdd : T - 1 + 1 = T := Nat.sub_add_cancel hTPos
  have hFinrankLt : ∑ k, Module.finrank K (polySpaces k) <
      Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) := by
    rw [hcard, Fintype.sum_sum_type]
    calc _ ≤ sigmaSet.card * (P + 1) ^ n + Fintype.card J * boundedMonomials.card * (T - 1 + 1) ^ n := by
          refine Nat.add_le_add ?_ ?_
          · refine (Finset.sum_le_sum (g := fun _ => (P + 1) ^ n) fun x _ =>
              finrank_boundedDegreeSpan_le K n P).trans ?_
            simp
          · refine (Finset.sum_le_sum (g := fun _ => (T - 1 + 1) ^ n) fun x _ =>
              finrank_boundedDegreeSpan_le K n (T - 1)).trans ?_
            simp [Fintype.card_prod]
      _ = (sigmaSet.card + (7 * (g + 1) * (A + 1) * W) ^ n * Fintype.card J * boundedMonomials.card) *
          (P + 1) ^ n := by
          rw [hTSubAdd, hT, mul_pow]
          ring
      _ < Typ.card * (P + 1) ^ n := Nat.mul_lt_mul_of_pos_right hw (by positivity)
  obtain ⟨u, hu0, hu⟩ := staged_common_kernel_exists K _ _ ι (fun _ => 0) f polySpaces hFinite (fun k u _ => hfMem k u)
    hFinrankLt
  refine ⟨qMap u, monomialCombination_ne_zero2 Typ P hu0, hCoeffMem u,
    fun b hb i => (Finset.mem_filter.1 (hQs u b hb)).2.2 i, fun b hb => hWeightLe b (hQs u b hb),
    fun e i₀ b hb => ?_, fun j b hUpper => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hwb : Finsupp.weight (chartVariableWeight p) b ≤ w₀ := (hCS n (2 ^ l) _ e i₀ (qMap u)).1 w₀ (hSupportWeightLe u) b hb
    have hmem : (⟨(e, i₀), b⟩ : (_ : (Fin n → ℤ) × Fin n) × (Fin n × Fin (2 ^ l) →₀ ℕ)) ∈ sigmaSet :=
      Finset.mem_sigma.2 ⟨Finset.mem_product.2 ⟨hMemFibre e i₀ b hwb hlt, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, hlt⟩⟩
    have h0 := hu (Sum.inl ⟨_, hmem⟩)
    rw [hf1] at h0
    exact (mem_support_iff.1 hb) h0
  · by_cases hwb : Finsupp.weight (chartVariableWeight p) b ≤ w₀
    · have hmem : b ∈ boundedMonomials := Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, hUpper⟩
      have h0 := hu (Sum.inr (j, ⟨b, hmem⟩))
      rwa [hf2] at h0
    · by_contra h0
      exact hwb (weightedDegeneration_reducedCoeffs p K D (W * P) w₀ (Δ j) (η j) (qMap u) (fun v => (hη j v).1)
        (hSupportWeightLe u) b (mem_support_iff.2 h0))

end ArithmeticCore.FixedDegree2
