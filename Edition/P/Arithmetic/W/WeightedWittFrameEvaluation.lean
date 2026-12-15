/- Reading edition
Combines inverse clearing, weighted power sums, and simple root estimates to express a
frame evaluation as a scaled element of a bounded filtration.
-/

module
public import P.Arithmetic.L.LocalFrameReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc.WeightedFrameReduction
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.PeriodRepresentation

section CharP3
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem pow_mem_scaled_span (spanLaws : weightedSpanLawsStatement) {x : η → WittVector p S} {s : S} {d : ℝ} (h : s ∈ evalSpace p K n x d) (e : ℕ) :
    s ^ e ∈ evalSpace p K n x (e * d) := by
  induction e with
  | zero => simpa using (spanLaws p K n η S x).2.1
  | succ e ih => simpa [pow_succ, add_mul] using (spanLaws p K n η S x).2.2.1 _ _ _ _ ih h

theorem prod_mem2 (spanLaws : weightedSpanLawsStatement) {x : η → WittVector p S} {V : Type} (s : Finset V) (f : V → S) (d : V → ℝ)
    (h : ∀ v ∈ s, f v ∈ evalSpace p K n x (d v)) : ∏ v ∈ s, f v ∈ evalSpace p K n x (∑ v ∈ s, d v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (spanLaws p K n η S x).2.1
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact (spanLaws p K n η S x).2.2.1 _ _ _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem mem_evaluated_filtration_of_le (spanLaws : weightedSpanLawsStatement) {x : η → WittVector p S} {s : S} {d d' : ℝ} (h : s ∈ evalSpace p K n x d)
    (hd : d ≤ d') : s ∈ evalSpace p K n x d' := (spanLaws p K n η S x).1 hd h

theorem weighted_span_bound_mono11 (spanLaws : weightedSpanLawsStatement) {x : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : WittWeightBound p K n x c a) (hc : c ≤ c') : WittWeightBound p K n x c' a := fun j hj =>
  mem_evaluated_filtration_of_le spanLaws (h j hj) (by gcongr)

theorem weighted_span_bound_zero (spanLaws : weightedSpanLawsStatement) (x : η → WittVector p S) (c : ℕ) : WittWeightBound p K n x c 0 :=
  weighted_span_bound_mono11 spanLaws (by simpa using (spanLaws p K n η S x).2.2.2.2.1 0) (Nat.cast_nonneg c)

theorem weighted_span_bound_sum5 (spanLaws : weightedSpanLawsStatement) (x : η → WittVector p S) (c : ℕ) {V : Type} (s : Finset V)
    (f : V → WittVector p S) (h : ∀ v ∈ s, WittWeightBound p K n x c (f v)) : WittWeightBound p K n x c (∑ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_span_bound_zero spanLaws x c
  | insert v s hWitness ih =>
    rw [Finset.sum_insert hWitness]
    exact ((spanLaws p K n η S x).2.2.2.2.2.1 c _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).1

theorem weighted_span_bound_pow5 (spanLaws : weightedSpanLawsStatement) (x : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (h : WittWeightBound p K n x c a) (e : ℕ) : WittWeightBound p K n x (e * c : ℕ) (a ^ e) := by
  induction e with
  | zero => simpa using (spanLaws p K n η S x).2.2.2.2.1 1
  | succ e ih => simpa [pow_succ, add_mul] using (spanLaws p K n η S x).2.2.2.2.2.2.1 _ _ _ _ ih h

theorem weighted_span_bound_eval2 (spanLaws : weightedSpanLawsStatement) (x : η → WittVector p S) {c c₁ G : ℕ} (P : (WittVector p S)[X])
    (hP : P.natDegree ≤ G) (hc : ∀ k, WittWeightBound p K n x c (P.coeff k)) {θ : WittVector p S}
    (hθ : WittWeightBound p K n x c₁ θ) : WittWeightBound p K n x (c + G * c₁ : ℕ) (P.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine weighted_span_bound_sum5 spanLaws x _ _ _ fun k hk => ?_
  have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact weighted_span_bound_mono11 spanLaws ((spanLaws p K n η S x).2.2.2.2.2.2.1 _ _ _ _ (hc k) (weighted_span_bound_pow5 spanLaws x hθ k))
    (by push_cast; gcongr)

omit [CharP K p] in
theorem span_bound_teichmuller_coeff_zero {x : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (h : WittWeightBound p K n x c a) : WittWeightBound p K n x c (WittVector.teichmuller p (a.coeff 0)) := fun j hj => by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]; exact Submodule.zero_mem _

end CharP3


section Chains
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]

omit [Fact p.Prime] in
theorem ev_monomial2 (F : CoordinateFamily p ι S) (m : WittMultiIndex dep) (c : K) :
    ev K dep F (MvPolynomial.monomial m c) = c • ∏ v ∈ m.support, (F v.1.1).coeff v.1.2 ^ m v := by
  rw [ev, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]

omit [Fact p.Prime] in
theorem index_weight_eq_sum_support (ω : ι → ℝ) (m : WittMultiIndex dep) :
    indexWeight p ω m = ∑ v ∈ m.support, (m v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end Chains

section clear
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem cleared_mixed_eval_mem_filtration (spanLaws : weightedSpanLawsStatement) (hCAux6 : TeichmullerInverseWeightClearing) {ι η ζ S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : ι → WittVector p S) (v u : S) (hvu : v * u = 1) (hWitness : WittWeightBound p K n x 1 (WittVector.teichmuller p v))
    (Y : η → WittVector p S) (hY : ∀ j, WittWeightBound p K n x 1 (Y j)) (Z : ζ → WittVector p S) (c : ℕ)
    (hDataZ : ∀ i, WittWeightBound p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x) c (Z i))
    (R : CoordPolynomial K fun _ : η ⊕ ζ => n) (k integerShift : ℕ) (hk : R ∈ weightAtMost p _ K 1 k) (hκ : R ∈ weightAtMost p _ K (Sum.elim 0 1) integerShift) :
    v ^ (c * integerShift * p ^ (n - 1)) * ev K _ (Sum.elim Y Z) R ∈ evalSpace p K n x (k + 2 * (c * integerShift) : ℕ) := by
  classical
  rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [ev_monomial2, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
  have hL : ∏ w ∈ m.support with w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      evalSpace p K n x (∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * coordWeight p w) := by
    refine prod_mem2 spanLaws _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact pow_mem_scaled_span spanLaws (by simpa [coordWeight] using hY j l hl) _
    · cases (Finset.mem_filter.1 hw).2
  have hR : ∏ w ∈ m.support with ¬ w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      evalSpace p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x)
        (∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (c * coordWeight p w)) := by
    refine prod_mem2 spanLaws _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact ((Finset.mem_filter.1 hw).2 rfl).elim
    · exact pow_mem_scaled_span spanLaws (by simpa [coordWeight, mul_div_assoc] using hDataZ i l hl) _
  have hsum := mem_weightAtMost_iff.1 hk m hm
  have hWeightLe5 := mem_weightAtMost_iff.1 hκ m hm
  rw [index_weight_eq_sum_support, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hsum
  rw [index_weight_eq_sum_support, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hWeightLe5
  have e1 : ∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * coordWeight p w) = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · simp
      · cases (Finset.mem_filter.1 hw).2
  have e2 : ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * coordWeight p w) =
      ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * coordWeight p w :=
    Finset.sum_congr rfl fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · simp
  simp only [Pi.one_apply, one_mul] at hsum
  rw [e1, e2, zero_add] at hWeightLe5
  have hnn : 0 ≤ ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * coordWeight p w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (coord_weight_pos w).le
  have hR' := hCAux6 p K n ι S x v u 1 (c * integerShift) hn hvu (by simpa using hWitness) _ (mem_evaluated_filtration_of_le spanLaws hR (by
    simp only [mul_left_comm _ (c : ℝ), ← Finset.mul_sum]; push_cast; gcongr))
  have hmul := (spanLaws p K n ι S x).2.2.1 _ _ _ _ hL hR'
  refine mem_evaluated_filtration_of_le spanLaws (by rw [mul_left_comm]; exact hmul) ?_
  push_cast; linarith

end clear

section trace
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {Ω : Type} [Field Ω] [Algebra K Ω]
  {η' J A : Type} [Fintype J] [Fintype A] [DecidableEq J]

def constantAndTeichmullerFamily (r : η' → WittVector p Ω) (t : J → A → Ω) : η' ⊕ J → WittVector p (A → Ω) :=
  Sum.elim (fun l => WittVector.map (Pi.constRingHom A Ω) (r l)) fun j => WittVector.teichmuller p (t j)

theorem coord_weight_eq_pow_mul (hn : 0 < n) {ι : Type} (w : CoordIndex fun _ : ι => n) : coordWeight p w = (p : ℝ) ^ w.1.2 / (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [coordWeight, Nat.add_sub_cancel, pow_succ]
  field_simp

theorem weighted_eval_sum_mem_filtration (spanLaws : weightedSpanLawsStatement) (spanBound : filtrationPowerSumStatement) [CharP K p] (hn : 0 < n) (r : η' → WittVector p Ω)
    (t : J → A → Ω) (e : A → Ω) (j₀ : J) (ht : ∀ a, t j₀ a = 1)
    (hchar : ∀ j k, (∏ a, (X - C (e a * t j a))).coeff k ∈ evalSpace p K n r (1 / (p : ℝ) ^ (n - 1)))
    (hSumMem15 : ∀ μ : J → ℕ, (∀ j, μ j < Fintype.card A) →
      ∑ a, ∏ j, (e a * t j a) ^ μ j ∈ evalSpace p K n r (1 / (p : ℝ) ^ (n - 1)))
    (Q : CoordPolynomial K fun _ : η' ⊕ J => n) (D : ℕ) (hQ : Q ∈ weightAtMost p _ K 1 D) :
    ∑ a, e a ^ (p ^ (n - 1) * D) * ev K _ (constantAndTeichmullerFamily r t) Q a ∈ evalSpace p K n r (2 * D + 1 : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hι : (1 : ℝ) ≤ (p : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hPowPos : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by linarith
  set N := p ^ (n - 1) * D with hN
  let scaledFiltration : ℕ → Submodule K Ω := fun d => evalSpace p K n r (d / (p : ℝ) ^ (n - 1))
  have hFiltrationMono : Monotone scaledFiltration := fun a b h => (spanLaws p K n η' Ω r).1 (by gcongr)
  have hB1 : (1 : Ω) ∈ scaledFiltration 0 := by simpa [scaledFiltration] using (spanLaws p K n η' Ω r).2.1
  have hFiltrationMulLe : ∀ a b, scaledFiltration a * scaledFiltration b ≤ scaledFiltration (a + b) := fun a b => Submodule.mul_le.2 fun y hy z hz => by
    simpa [scaledFiltration, add_div] using (spanLaws p K n η' Ω r).2.2.1 _ _ y z hy hz
  rw [Q.as_sum, map_sum]
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hSupportBound := mem_weightAtMost_iff.1 hQ m hm
  simp_rw [ev_monomial2, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, mul_smul_comm, ← Finset.smul_sum]
  refine Submodule.smul_mem _ _ ?_
  by_cases hz : ∃ w ∈ m.support, w.1.1.isRight ∧ w.1.2 ≠ 0
  · obtain ⟨⟨⟨l | j, lv⟩, hl⟩, hw, h1, h2⟩ := hz
    · cases h1
    have h0 : ∀ a, ((constantAndTeichmullerFamily r t (Sum.inr j)).coeff lv a) ^ m ⟨(Sum.inr j, lv), hl⟩ = 0 := fun a => by
      simp [constantAndTeichmullerFamily, WittVector.teichmuller_coeff_pos p _ lv (Nat.pos_of_ne_zero h2),
        zero_pow (Finsupp.mem_support_iff.1 hw)]
    rw [Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero hw (h0 a), mul_zero]]
    exact Submodule.zero_mem _
  push Not at hz
  set leftSupport := m.support.filter fun w => w.1.1.isLeft
  set rightSupport := m.support.filter fun w => ¬ w.1.1.isLeft
  let g : (CoordIndex fun _ : η' ⊕ J => n) → J := fun w => w.1.1.elim (fun _ => j₀) id
  let μ₀ : J → ℕ := fun j => ∑ w ∈ rightSupport with g w = j, m w
  let leftWeight : ℕ := ∑ w ∈ leftSupport, m w * p ^ w.1.2
  let B : Ω := ∏ w ∈ leftSupport, (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w
  have hμ₀ : ∑ j, μ₀ j = ∑ w ∈ rightSupport, m w := Finset.sum_fiberwise rightSupport g _
  have hScaledWeightLeD : ((leftWeight + ∑ j, μ₀ j : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ D := by
    refine le_trans (le_of_eq ?_) hSupportBound
    rw [index_weight_eq_sum_support, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft), hμ₀]
    simp only [leftWeight, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Pi.one_apply, one_mul, coord_weight_eq_pow_mul hn]; ring
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [Pi.one_apply, one_mul, coord_weight_eq_pow_mul hn]
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · rw [hz _ (Finset.mem_filter.1 hw).1 rfl]; simp [div_eq_mul_inv]
  have hTotalWeightLeN : leftWeight + ∑ j, μ₀ j ≤ N := by
    have := (div_le_iff₀ hPowPos).1 hScaledWeightLeD
    rw [hN]; exact_mod_cast (by linarith : ((leftWeight + ∑ j, μ₀ j : ℕ) : ℝ) ≤ (p : ℝ) ^ (n - 1) * D)
  let μ : J → ℕ := fun j => μ₀ j + if j = j₀ then N - ∑ j, μ₀ j else 0
  have hμ : ∑ j, μ j = N := by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hB : B ∈ scaledFiltration leftWeight := by
    have := prod_mem2 (K := K) (n := n) spanLaws (x := r) leftSupport
      (fun w => (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w) (fun w => (m w : ℝ) * coordWeight p w) fun w hw => by
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · have h := (spanLaws p K n η' Ω r).2.2.2.1 l lv hl
        rw [one_mul] at h
        exact pow_mem_scaled_span spanLaws h _
      · cases (Finset.mem_filter.1 hw).2
    refine mem_evaluated_filtration_of_le spanLaws this (le_of_eq ?_)
    simp only [leftWeight, coord_weight_eq_pow_mul hn]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  have key := spanBound K Ω scaledFiltration J A (fun j a => e a * t j a) hFiltrationMono hB1 hFiltrationMulLe
    (fun j k => by simpa [scaledFiltration] using hchar j k) (fun μ hμ => by simpa [scaledFiltration] using hSumMem15 μ hμ) B leftWeight μ hB
  rw [hμ] at key
  have hsum : ∑ a, e a ^ N * ∏ w ∈ m.support, (constantAndTeichmullerFamily r t w.1.1).coeff w.1.2 a ^ m w =
      ∑ a, B * ∏ j, (e a * t j a) ^ μ j := Finset.sum_congr rfl fun a _ => by
    rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
    have hL : ∏ w ∈ leftSupport, ((constantAndTeichmullerFamily r t w.1.1).coeff w.1.2 a) ^ m w = B :=
      Finset.prod_congr rfl fun w hw => by
        rcases w with ⟨⟨l | j, lv⟩, hl⟩
        · simp [constantAndTeichmullerFamily, WittVector.map_coeff]
        · cases (Finset.mem_filter.1 hw).2
    have hR : ∏ w ∈ rightSupport, ((constantAndTeichmullerFamily r t w.1.1).coeff w.1.2 a) ^ m w = ∏ j, t j a ^ μ₀ j := by
      rw [← Finset.prod_fiberwise rightSupport g]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw1, hFilterCond⟩ := Finset.mem_filter.1 hw
      rcases w with ⟨⟨l | j', lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw1).2 rfl).elim
      · obtain rfl : lv = 0 := hz _ (Finset.mem_filter.1 hw1).1 rfl
        obtain rfl : j' = j := hFilterCond
        simp [constantAndTeichmullerFamily]
    rw [hL, hR]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμ]
    rw [mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj; simp [ht]
    · simp [μ, hj]
  rw [hsum]
  refine mem_evaluated_filtration_of_le spanLaws key ?_
  rw [div_le_iff₀ hPowPos]
  have h1 : ((leftWeight : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) hTotalWeightLeN
  have h2 : (N : ℝ) = (p : ℝ) ^ (n - 1) * D := by rw [hN]; push_cast; ring
  push_cast
  nlinarith

end trace

section WittRing
variable {p : ℕ} [Fact p.Prime] {Ω A : Type} [CommRing Ω]

def assembleWittFamily (w : A → WittVector p Ω) : WittVector p (A → Ω) := WittVector.mk p fun j a => (w a).coeff j

def proj (a : A) : WittVector p (A → Ω) →+* WittVector p Ω := WittVector.map (Pi.evalRingHom (fun _ : A => Ω) a)

theorem proj_assemble_witt_family (w : A → WittVector p Ω) (a : A) : proj a (assembleWittFamily w) = w a := by
  ext j; simp [proj, assembleWittFamily, WittVector.map_coeff]

theorem proj_comp_map_const (a : A) : (proj (p := p) a).comp (WittVector.map (Pi.constRingHom A Ω)) = RingHom.id _ :=
  RingHom.ext fun w => by ext j; simp [proj, WittVector.map_coeff]

theorem proj_teichmuller (a : A) (f : A → Ω) : proj a (WittVector.teichmuller p f) = WittVector.teichmuller p (f a) :=
  WittVector.map_teichmuller _ _ _

theorem coeff_apply_eq_proj_coeff (w : WittVector p (A → Ω)) (j : ℕ) (a : A) : w.coeff j a = (proj a w).coeff j := by
  simp [proj, WittVector.map_coeff]

theorem eq_of_forall_proj_eq {w w' : WittVector p (A → Ω)} (h : ∀ a, proj a w = proj a w') : w = w' :=
  WittVector.ext fun j => funext fun a => by rw [coeff_apply_eq_proj_coeff, coeff_apply_eq_proj_coeff, h]

theorem proj_eval_map_const (a : A) (P : (WittVector p Ω)[X]) (w : WittVector p (A → Ω)) :
    proj a ((P.map (WittVector.map (Pi.constRingHom A Ω))).eval w) = P.eval (proj a w) := by
  rw [← eval_map_apply, Polynomial.map_map, proj_comp_map_const, Polynomial.map_id]

theorem ev_apply {K : Type} [Field K] [Algebra K Ω] {ι : Type} {dep : ι → ℕ} (F : CoordinateFamily p ι (A → Ω)) (Q : CoordPolynomial K dep)
    (a : A) : ev K dep F Q a = ev K dep (fun l => proj a (F l)) Q := by
  have : (Pi.evalAlgHom K (fun _ : A => Ω) a).comp (ev K dep F) = ev K dep (fun l => proj a (F l)) :=
    MvPolynomial.algHom_ext fun v => by simp [ev, coeff_apply_eq_proj_coeff]
  exact DFunLike.congr_fun this Q

end WittRing

theorem coeff_zero_pow9 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (w : WittVector p R) (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := map_pow WittVector.constantCoeff w m

theorem coeff_zero_mem_evaluated_filtration {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
    (hn : 0 < n) {x : η → WittVector p S} {w : WittVector p S} (h : WittWeightBound p K n x 1 w) :
    w.coeff 0 ∈ evalSpace p K n x (1 / (p : ℝ) ^ (n - 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have := h 0 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 : ℝ) * p ^ (0 + 1) / p ^ (m + 1) = 1 / p ^ (m + 1 - 1) := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  rw [e] at this; exact this

theorem cast_pow_mul_reciprocal_eq_one {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p ^ (n - 1) : ℕ) : ℝ) * (1 / (p : ℝ) ^ (n - 1)) = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  push_cast; field_simp

theorem nat_degree_interpolation_numerator_le_card {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) :
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans (Finset.card_univ (α := ι)).le

theorem natDegree_prod_X_sub_C_le2 {R ι : Type} [CommRing R] [Fintype ι] (θ : ι → R) :
    (∏ σ, (X - C (θ σ))).natDegree ≤ Fintype.card ι :=
  (natDegree_prod_le _ _).trans <| (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by simp

end ArithmeticCore.UniformSelection.Loc.WeightedFrameReduction

namespace ArithmeticCore.UniformSelection.Loc
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.PeriodRepresentation ArithmeticCore.UniformSelection.Loc.WeightedFrameReduction

theorem weighted_frame_reduction : WeightedFrameReduction := by
  intro spanLaws hConstantExists hCAux6 hEvaluationTransfer2 spanBound δ n
  obtain ⟨c₁, hc₁⟩ := hConstantExists δ 2 n
  obtain ⟨c₂, hc₂⟩ := hConstantExists 1 (3 + δ * c₁) n
  refine ⟨c₂ + 1, ?_⟩
  intro p _ K Ω _ _ _ _ integerShift k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE hWithin hvp hForms hRBound hTrdegLe hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set constCoeff := T.vp.coeff 0 with hValNeZero2
  set k₂ := k2 (c₂ + 1) integerShift k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.coeff12 a] (Sum.elim (T.y · a) fun v => ![T.exceptionRateNNReal v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := constantAndTeichmullerFamily r t
  let u : A → Ω := fun _ => constCoeff⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, WittWeightBound p K n x 1 (x l) := (spanLaws p K n _ _ x).2.2.2.1
  have hx' : ∀ o, WittWeightBound p K n x' 1 (x' o) := (spanLaws p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, WittWeightBound p K n x' c a → WittWeightBound p K n x' c' b →
      WittWeightBound p K n x' (c + c' : ℕ) (a * b) := (spanLaws p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, WittWeightBound p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have hTeichmullerMem : ∀ j, WittWeightBound p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : WittWeightBound p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, WittWeightBound p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * constCoeff⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (hTeichmullerMem j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => assembleWittFamily fun a => T.exceptionRateNNReal i (T.s i a)
  have hProjTheta : ∀ i a, proj a (Θ i) = T.exceptionRateNNReal i (T.s i a) := fun i a => proj_assemble_witt_family _ a
  have hDerivativeEvalEq : ∀ i τ, (derivative (∏ σ, (X - C (T.exceptionRateNNReal i σ)))).eval (T.exceptionRateNNReal i τ) = T.g' i τ := fun i τ => by
    have := hEvaluationTransfer2 _ _ (T.exceptionRateNNReal i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, LocalFrame.g', ← this]
    simp
  have hΘ : ∀ i, WittWeightBound p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.exceptionRateNNReal i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * constCoeff⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((natDegree_prod_X_sub_C_le2 _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := hForms (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact weighted_span_bound_mono11 spanLaws (hconst l) (by norm_num)
    · refine eq_of_forall_proj_eq fun a => ?_
      rw [proj_eval_map_const, map_zero, hProjTheta, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (hWithin.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeff_apply_eq_proj_coeff, derivative_map, proj_eval_map_const, hProjTheta, hDerivativeEvalEq]
      show (T.ia i a).coeff 0 * constCoeff⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact weighted_span_bound_mono11 spanLaws (hTeichmullerMem (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let polyFamily : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.interpolationNumerator i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (polyFamily i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (polyFamily i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => assembleWittFamily fun a => T.z i (T.s i a)
  have hProjZ : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => proj_assemble_witt_family _ a
  have hProjL : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_map_const, hProjTheta]; exact hEvaluationTransfer2 _ _ (T.exceptionRateNNReal i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_map_const, hProjTheta]; exact hEvaluationTransfer2 _ _ (T.exceptionRateNNReal i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, WittWeightBound p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    weighted_span_bound_eval2 spanLaws x' _ (natDegree_map_le.trans ((nat_degree_interpolation_numerator_le_card _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := hForms (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, WittWeightBound p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    weighted_span_bound_eval2 spanLaws x' _ (natDegree_map_le.trans ((nat_degree_interpolation_numerator_le_card _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := hForms (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hDataZ : ∀ i, WittWeightBound p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = constCoeff := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (hWithin.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * constCoeff⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact weighted_span_bound_mono11 spanLaws (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact weighted_span_bound_mono11 spanLaws (((spanLaws p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact weighted_span_bound_mono11 spanLaws (weighted_span_bound_zero spanLaws x' 0) (by push_cast; positivity)
    · refine eq_of_forall_proj_eq fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, hProjL, hpL, hProjZ]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeff_apply_eq_proj_coeff, hProjL, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * constCoeff⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * constCoeff⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeff_apply_eq_proj_coeff (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * constCoeff⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * constCoeff⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * constCoeff⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact weighted_span_bound_mono11 spanLaws (hmul' _ _ _ _ (hinv _) (span_bound_teichmuller_coeff_zero (hL i))) (by push_cast; linarith)
    · exact weighted_span_bound_mono11 spanLaws (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have hWitness : WittWeightBound p K n x 1 (WittVector.teichmuller p fun _ : A => constCoeff) := hx (.inr (.inl 1))
  have hScaledProduct := cleared_mixed_eval_mem_filtration spanLaws hCAux6 hn x (fun _ => constCoeff) u (funext fun _ => mul_inv_cancel₀ hvp) hWitness Y (fun j => hx _)
    Z c₂ hDataZ R k integerShift hRBound hTrdegLe
  have hPowQMem := pow_mem_scaled_span spanLaws (coeff_zero_mem_evaluated_filtration hn (hx (.inr (.inl 2)))) q
  have hPowKappaQMem := pow_mem_scaled_span spanLaws (coeff_zero_mem_evaluated_filtration hn hWitness) (integerShift * q)
  rw [cast_pow_mul_reciprocal_eq_one] at hPowQMem
  rw [Nat.cast_mul, mul_assoc, cast_pow_mul_reciprocal_eq_one, mul_one] at hPowKappaQMem
  have hW := (spanLaws p K n _ _ x).2.2.1 _ _ _ _ ((spanLaws p K n _ _ x).2.2.1 _ _ _ _ hPowQMem hPowKappaQMem) hScaledProduct
  obtain ⟨preimagePoly, hQW, hMapPreimageEq⟩ := Submodule.mem_map.1 (mem_evaluated_filtration_of_le spanLaws hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, k2]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) integerShift,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * integerShift)]))
  have hEvalPreimage : ∀ a, ev K _ x preimagePoly a = (T.coeff12 a).coeff 0 ^ q * constCoeff ^ (integerShift * q) * (constCoeff ^ (c₂ * integerShift * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun hMapPreimageEq a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ev_apply]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, constantAndTeichmullerFamily, proj_teichmuller, t, st]
    · exact hProjZ i a
  have htrace := weighted_eval_sum_mem_filtration spanLaws spanBound hn r t (fun a => (T.f670928 a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := hForms (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have hMapProdConstCoeff : (∏ a, (X - C (T.auxCoord2 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.f670928 a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← hMapProdConstCoeff, coeff_map, ← hl]
      exact coeff_zero_mem_evaluated_filtration hn ((spanLaws p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := hForms (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.f670928 a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.auxCoord2 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeff_zero_mem_evaluated_filtration hn ((spanLaws p K n _ _ r).2.2.2.1 l)) preimagePoly k₂ hQW
  obtain ⟨l₀, hl₀⟩ := hForms (Or.inl rfl)
  have hCoeffPowMem := pow_mem_scaled_span spanLaws (coeff_zero_mem_evaluated_filtration hn ((spanLaws p K n _ _ r).2.2.2.1 l₀)) q
  rw [cast_pow_mul_reciprocal_eq_one, hl₀] at hCoeffPowMem
  refine ⟨T.binaryEncode.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) * ev K _ x preimagePoly a,
    mem_evaluated_filtration_of_le spanLaws ((spanLaws p K n _ _ r).2.2.1 _ _ _ _ hCoeffPowMem htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.coeff12 a).coeff 0 * T.β.coeff 0 * constCoeff ^ ((c₂ + 1) * integerShift + 1) := fun a => by
    rw [← (hWithin.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_zero_pow9]
  have hConstCoeffEq : constCoeff = T.binaryEncode.coeff 0 * ∑ a, (T.f670928 a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff hWithin.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * constCoeff ^ q * ev K _ x preimagePoly a := fun a => by
    rw [hEvalPreimage a, hc₀ a, hbe a]
    ring
  have hSumPowEq : (∑ a, (T.f670928 a).coeff 0 ^ k₂) ^ q = ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * constCoeff ^ q = c₀ * (T.binaryEncode.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂)) by
    rw [hConstCoeffEq, mul_pow, hSumPowEq]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

end ArithmeticCore.UniformSelection.Loc
