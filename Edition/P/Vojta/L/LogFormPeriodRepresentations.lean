/- Reading edition
Combines local expansions of logarithmic forms with common denominator clearing to
construct a period representation for every finite family of such forms.
-/

module
public import P.Vojta.L.LogFormChartsAndHeightApplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.importedCharts
open StatementData MvPolynomial

namespace LogFormChartCover

variable (P : Pair)

theorem chart_eval_mul2 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    chartEval2 P b (p * p') = chartEval2 P b p * chartEval2 P b p' := map_mul _ _ _

theorem chart_eval_pow2 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) (e : ℕ) :
    chartEval2 P b (p ^ e) = chartEval2 P b p ^ e := map_pow _ _ _

theorem chart_eval_add (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    chartEval2 P b (p + p') = chartEval2 P b p + chartEval2 P b p' := map_add _ _ _

theorem chart_eval_int_const (b : Fin (P.M + 1)) (z : ℤ) : chartEval2 P b (C z) = z := by
  simp [chartEval2]

theorem chart_eval_mem_chart (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : chartEval2 P b p ∈ P.chart2 b := by
  have h : chartEval2 P b p = aeval (fun i => P.x i / P.x b) (map (algebraMap ℤ ℚ) p) :=
    (aeval_map_algebraMap ℚ _ p).symm
  rw [h, Pair.chart2, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem exists_chart_eval_nat_mul (b : Fin (P.M + 1)) {y : P.K} (hy : y ∈ P.chart2 b) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, chartEval2 P b p = E * y := by
  let A : Subalgebra ℚ P.K :=
    { carrier := {y | ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, chartEval2 P b p = E * y}
      mul_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, p * p', ?_⟩
        rw [chart_eval_mul2, hp, hp']
        push_cast
        ring
      add_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, C (F : ℤ) * p + C (E : ℤ) * p', ?_⟩
        rw [chart_eval_add, chart_eval_mul2, chart_eval_mul2, chart_eval_int_const, chart_eval_int_const, hp, hp']
        push_cast
        ring
      algebraMap_mem' := fun r => by
        refine ⟨r.den, r.den_pos, C r.num, ?_⟩
        have hd : (r.den : P.K) ≠ 0 := by exact_mod_cast r.den_nz
        rw [chart_eval_int_const, eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hd] }
  have hle : P.chart2 b ≤ A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, one_pos, X i, by simp [chartEval2]⟩)
  exact hle hy

theorem exists_common_chart_denominator {ι : Type*} [Fintype ι] (β : ι → Fin (P.M + 1)) (y : ι → P.K)
    (hy : ∀ i, y i ∈ P.chart2 (β i)) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : ι → MvPolynomial (Fin (P.M + 1)) ℤ, ∀ i, chartEval2 P (β i) (p i) = E * y i := by
  classical
  choose E hE p hp using fun i => exists_chart_eval_nat_mul P (β i) (hy i)
  refine ⟨∏ i, E i, Finset.prod_pos fun i _ => hE i,
    fun i => C ((∏ j ∈ Finset.univ.erase i, E j : ℕ) : ℤ) * p i, fun i => ?_⟩
  rw [chart_eval_mul2, chart_eval_int_const, hp i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  push_cast
  ring

theorem regular_at_zero (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart2 b)) : P.RegularAt2 b q 0 :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using (P.chart2 b).zero_mem⟩

theorem exists_common_regular_denominator {ι : Type*} [Fintype ι] (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart2 b))
    (y : ι → P.K) (hy : ∀ i, P.RegularAt2 b q (y i)) :
    ∃ s : P.chart2 b, s ∉ q.asIdeal ∧ ∀ i, (s : P.K) * y i ∈ P.chart2 b := by
  classical
  choose s hs hsy using hy
  refine ⟨∏ i, s i, ?_, fun i => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, -, hi⟩
    exact hs i hi
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Subalgebra.coe_mul, mul_assoc]
    exact (P.chart2 b).mul_mem (∏ j ∈ Finset.univ.erase i, s j).2 (hsy i)

theorem sum_fin_eq_of_zero_tail {A : Type*} [AddCommMonoid A] {T T' : ℕ} (h : T ≤ T') (F : ℕ → A)
    (hF : ∀ a, T ≤ a → F a = 0) : ∑ a : Fin T', F a = ∑ a : Fin T, F a := by
  rw [Fin.sum_univ_eq_sum_range F T', Fin.sum_univ_eq_sum_range F T]
  exact (Finset.sum_subset (Finset.range_mono h) fun a _ ha => hF a (by simpa using ha)).symm

theorem nonempty_local_of_prime {m k N : ℕ} {f : Fin N → P.K} (hf : ∀ i, P.IsLogForm2 m k (f i)) (b : Fin (P.M + 1))
    (q : PrimeSpectrum (P.chart2 b)) :
    ∃ s : P.chart2 b, s ∉ q.asIdeal ∧ ∃ S : MvPolynomial (Fin (P.M + 1)) ℤ, chartEval2 P b S = s ∧
      ∃ (T : ℕ) (C : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ) (U : ℕ → Fin m → Fin P.n → P.K),
        (∀ T', T ≤ T' → ∀ i, chartEval2 P b S * (f i / P.x b ^ k) =
          ∑ a : Fin T', chartEval2 P b (C i a) * ∏ l, P.logJacobian2 (U a l)) ∧
        ∀ a l i, U a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
          chartEval2 P b (S * P.g j ^ n) * U a l i = chartEval2 P b p ∧
          chartEval2 P b (S * P.g j ^ n) * (U a l i)⁻¹ = chartEval2 P b p' := by
  classical
  choose t c u hc hu heq using fun i => hf i b q
  have hu' : ∀ i a e i', u i a e i' ≠ 0 ∧ ∀ j, ∃ n : ℕ,
      P.RegularAt2 b q (chartEval2 P b (P.g j) ^ n * u i a e i') ∧
      P.RegularAt2 b q (chartEval2 P b (P.g j) ^ n * (u i a e i')⁻¹) := hu
  choose hNonzero n hn₁ hn₂ using hu'
  let ι := Σ i, Fin (t i)
  let y : (Fin N × ι) ⊕ ((ι × Fin m × Fin P.n × Fin P.r) ⊕ (ι × Fin m × Fin P.n × Fin P.r)) → P.K :=
    Sum.elim (fun z => if z.2.1 = z.1 then c z.2.1 z.2.2 else 0)
      (Sum.elim (fun z => chartEval2 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          u z.1.1 z.1.2 z.2.1 z.2.2.1)
        (fun z => chartEval2 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          (u z.1.1 z.1.2 z.2.1 z.2.2.1)⁻¹))
  have hy : ∀ z, P.RegularAt2 b q (y z) := by
    rintro (⟨i, x⟩ | ⟨x, l, i', j⟩ | ⟨x, l, i', j⟩)
    · show P.RegularAt2 b q (if x.1 = i then c x.1 x.2 else 0)
      split_ifs
      exacts [hc x.1 x.2, regular_at_zero P b q]
    · exact hn₁ x.1 x.2 l i' j
    · exact hn₂ x.1 x.2 l i' j
  obtain ⟨s₀, hs₀, hS0Spec⟩ := exists_common_regular_denominator P b q y hy
  obtain ⟨E, hE, p, hp⟩ := exists_common_chart_denominator P (fun _ => b)
    (fun o => Option.elim o (s₀ : P.K) fun z => (s₀ : P.K) * y z)
    (by rintro (_ | z); exacts [s₀.2, hS0Spec z])
  have hS : chartEval2 P b (p none) = (E : P.K) * s₀ := hp none
  have hpz : ∀ z, chartEval2 P b (p (some z)) = (E : P.K) * (s₀ * y z) := fun z => hp (some z)
  let e := Fintype.equivFin ι
  let squareSite : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ := fun i a =>
    if h : a < Fintype.card ι then p (some (Sum.inl (i, e.symm ⟨a, h⟩))) else 0
  let upperUnit : ι → Fin m → Fin P.n → P.K := fun x => u x.1 x.2
  let IsUniformizer2 : ℕ → Fin m → Fin P.n → P.K := fun a =>
    if h : a < Fintype.card ι then upperUnit (e.symm ⟨a, h⟩) else fun _ _ => 1
  refine ⟨⟨_, chart_eval_mem_chart P b (p none)⟩, ?_, p none, rfl, Fintype.card ι, squareSite, IsUniformizer2, ?_, ?_⟩
  · intro hmem
    have heq' : (⟨_, chart_eval_mem_chart P b (p none)⟩ : P.chart2 b) = (E : P.chart2 b) * s₀ :=
      Subtype.ext (by show chartEval2 P b (p none) = _; rw [hS]; norm_cast)
    rw [heq'] at hmem
    rcases q.isPrime.mem_or_mem hmem with h | h
    · have hENondeg : IsUnit (E : P.chart2 b) := by
        have h0 : IsUnit (E : ℚ) := (Nat.cast_ne_zero.2 hE.ne').isUnit
        simpa using h0.map (algebraMap ℚ (P.chart2 b))
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hENondeg)
    · exact hs₀ h
  · intro T' hT' i
    have hZeroTerm : ∀ a, Fintype.card ι ≤ a → chartEval2 P b (squareSite i a) * ∏ l, P.logJacobian2 (IsUniformizer2 a l) = 0 := by
      intro a ha
      simp [squareSite, not_lt.2 ha, chartEval2]
    rw [sum_fin_eq_of_zero_tail hT' (fun a => chartEval2 P b (squareSite i a) * ∏ l, P.logJacobian2 (IsUniformizer2 a l)) hZeroTerm]
    calc chartEval2 P b (p none) * (f i / P.x b ^ k)
        = (E : P.K) * s₀ * ∑ a, c i a * ∏ l, P.logJacobian2 (u i a l) := by rw [hS, ← heq i]
      _ = ∑ x : ι, (E : P.K) * s₀ * ((if x.1 = i then c x.1 x.2 else 0) * ∏ l, P.logJacobian2 (u x.1 x.2 l)) := by
          rw [← Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_eq_single i (fun i' hi' => by simp [hi'])]
          simp
      _ = ∑ a : Fin (Fintype.card ι), chartEval2 P b (squareSite i a) * ∏ l, P.logJacobian2 (IsUniformizer2 a l) := by
          refine Fintype.sum_equiv e _ _ fun x => ?_
          have hlt : ((e x : Fin (Fintype.card ι)) : ℕ) < Fintype.card ι := (e x).2
          have hx : e.symm ⟨(e x : ℕ), hlt⟩ = x := by simp
          have hC : squareSite i (e x) = p (some (Sum.inl (i, x))) := by simp only [squareSite, dif_pos hlt, hx]
          have hU : IsUniformizer2 (e x) = upperUnit x := by simp only [IsUniformizer2, dif_pos hlt, hx]
          beta_reduce
          rw [hC, hU, hpz]
          simp only [y, upperUnit, Sum.elim_inl]
          ring
  · intro a l i'
    by_cases h : a < Fintype.card ι
    · have hU : IsUniformizer2 a = upperUnit (e.symm ⟨a, h⟩) := by simp only [IsUniformizer2, dif_pos h]
      rw [hU]
      refine ⟨hNonzero _ _ l i', fun j => ⟨n (e.symm ⟨a,    h⟩).1 (e.symm ⟨a, h⟩).2 l i' j,
        p (some (Sum.inr (Sum.inl (e.symm ⟨a, h⟩,          l, i', j)))),
        p (some (Sum.inr (Sum.inr (e.symm ⟨a, h⟩,          l, i', j)))), ?_, ?_⟩⟩
      · rw [hpz, chart_eval_mul2, chart_eval_pow2, hS]
        simp only [y, upperUnit, Sum.elim_inr, Sum.elim_inl]
        ring
      · rw [hpz, chart_eval_mul2, chart_eval_pow2, hS]
        simp only [y, upperUnit, Sum.elim_inr]
        ring
    · have hU : IsUniformizer2 a = fun _ _ => 1 := by simp only [IsUniformizer2, dif_neg h]
      rw [hU]
      exact ⟨one_ne_zero, fun j => ⟨0, p none   * P.g j ^ 0, p none * P.g j ^ 0, mul_one _,
        by rw [inv_one, mul_one]⟩⟩

end LogFormChartCover

open LogFormChartCover in
theorem exists_period_representation : LogFormChartCover := by
  classical
  intro P m k N f hf
  choose s hs S hS T C U hExp hunit using fun b q => nonempty_local_of_prime P hf b q
  have hBase4 : ∀ b, ∃ c : PrimeSpectrum (P.chart2 b) →₀ P.chart2 b, (c.sum fun q a => a • s b q) = 1 := by
    intro b
    have htop : Ideal.span (Set.range (s b)) = ⊤ := by
      by_contra hNonzero
      obtain ⟨M', hM, hle⟩ := Ideal.exists_le_maximal _ hNonzero
      exact hs b ⟨M', hM.isPrime⟩ (hle (Ideal.subset_span (Set.mem_range_self _)))
    have h1 : (1 : P.chart2 b) ∈ Ideal.span (Set.range (s b)) := htop ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  choose c hc using hBase4
  let ι := Σ b, (c b).support
  obtain ⟨E, hE, R, hR⟩ := exists_common_chart_denominator P (fun x : ι => x.1)
    (fun x => (c x.1 x.2 : P.K)) (fun x => (c x.1 x.2).2)
  let e := Fintype.equivFin ι
  refine ⟨{ hPair6 := Fintype.card ι
            pairing_radical_bound := Finset.univ.sup fun x : ι => T x.1 x.2
            chart2 := fun t => (e.symm t).1
            s := fun t => S (e.symm t).1 (e.symm t).2
            r := fun t => R (e.symm t)
            den := E
            den_pos := hE
            partition := ?_
            c := fun t i a => C (e.symm t).1 (e.symm t).2 i a
            u := fun t a => U (e.symm t).1 (e.symm t).2 a
            expand := ?_
            unit := ?_ }⟩
  · intro b
    rw [Finset.sum_filter, Fintype.sum_equiv e.symm _
      (fun x : ι => if x.1 = b then chartEval2 P b (R x * S x.1 x.2) else 0) (fun _ => rfl),
      Fintype.sum_sigma, Fintype.sum_eq_single b (fun b' hb' => by simp [hb'])]
    simp only [if_true]
    have h1 : ∑ q ∈ (c b).support, (c b q : P.K) * s b q = 1 := by
      have := congrArg (fun z : P.chart2 b => (z : P.K)) (hc b)
      simpa [Finsupp.sum] using this
    calc ∑ q : (c b).support, chartEval2 P b (R ⟨b, q⟩ * S b q)
        = ∑ q : (c b).support, (E : P.K) * ((c b q : P.K) * s b q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have hMapEvalEq : chartEval2 P b (R ⟨b, q⟩) = E * (c b q : P.K) := hR ⟨b, q⟩
          rw [chart_eval_mul2, hMapEvalEq, hS]
          ring
      _ = E := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort (c b).support (fun q => (c b q : P.K) * s b q), h1, mul_one]
  · intro t i
    exact hExp _ _ _ (Finset.le_sup (f := fun x : ι => T x.1 x.2) (Finset.mem_univ (e.symm t))) i
  · intro t a l i
    exact hunit _ _ a l i

end ArithmeticCore.V.importedCharts
