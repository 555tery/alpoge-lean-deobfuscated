/- Reading edition
Derives a quadratic recurrence for even Eisenstein sums by removing the pole of ℘ at zero
and comparing derivatives in its differential equation.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

public section

namespace ArithmeticResults

open PeriodPair Filter Topology Finset
open scoped Nat

private lemma weierstrassP_eq_regular_add_pole (L : PeriodPair) (z : ℂ) :
    L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  have h := L.weierstrassPExcept_def (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at h
  rw [h]
  simp

private lemma derivP_eq_regular_sub_pole (L : PeriodPair) (z : ℂ) :
    L.derivWeierstrassP z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h := L.derivWeierstrassPExcept_sub (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at h
  exact h.symm

private lemma eventually_zero_of_punctured_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0) : ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h' | h'
  · exact h'
  · obtain ⟨z, hz, hz'⟩ := (h.and h').exists
    exact absurd hz hz'

private lemma regular_part_differential_identity (L : PeriodPair) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ^ 2 * (deriv (deriv (L.weierstrassPExcept 0)) z -
      6 * L.weierstrassPExcept 0 z ^ 2 + L.g₂ / 2) - 12 * L.weierstrassPExcept 0 z = 0 := by
  set g := L.weierstrassPExcept 0 with hg
  have hU : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have hA : AnalyticOnNhd ℂ g ((L.lattice : Set ℂ) \ {0})ᶜ := L.analyticOnNhd_weierstrassPExcept 0
  have hA1 := hA.deriv
  have hA2 := hA1.deriv
  have hEventually : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ g z ∧ AnalyticAt ℂ (deriv g) z ∧
      AnalyticAt ℂ (deriv (deriv g)) z ∧ deriv g z = L.derivWeierstrassPExcept 0 z ∧
      z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ := by
    filter_upwards [hU] with z hz
    exact ⟨hA z hz, hA1 z hz, hA2 z hz,
      L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz, hz⟩
  obtain ⟨hg0, hg10, hDerivAn2, -, -⟩ := Filter.Eventually.self_of_nhds hEventually
  set Q : ℂ → ℂ := fun z ↦ (z ^ 3 * deriv g z - 2) ^ 2 - 4 * (z ^ 2 * g z + 1) ^ 3 +
    L.g₂ * (z ^ 6 * g z + z ^ 4) + L.g₃ * z ^ 6 with hQDef
  have hQEventZero : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Q z = 0 := by
    filter_upwards [nhdsWithin_le_nhds hEventually, self_mem_nhdsWithin] with z hz hZero
    obtain ⟨-, -, -, hd, hNotLattice⟩ := hz
    have hzNeZero4 : z ≠ 0 := hZero
    have hNotLattice2 : z ∉ L.lattice := fun h ↦ hNotLattice ⟨h, hzNeZero4⟩
    have key := L.derivWeierstrassP_sq z hNotLattice2
    rw [weierstrassP_eq_regular_add_pole, derivP_eq_regular_sub_pole, ← hd] at key
    simp only [hQDef]
    field_simp at key
    linear_combination key
  have hQAnalytic : AnalyticAt ℂ Q 0 := by
    simp only [hQDef]
    fun_prop
  have hQ := eventually_zero_of_punctured_zero hQAnalytic hQEventZero
  have hEventualEq : ∀ᶠ z in 𝓝 (0 : ℂ), 2 * (z ^ 3 * deriv g z - 2) *
      (3 * z ^ 2 * deriv g z + z ^ 3 * deriv (deriv g) z) -
      12 * (z ^ 2 * g z + 1) ^ 2 * (2 * z * g z + z ^ 2 * deriv g z) +
      L.g₂ * (6 * z ^ 5 * g z + z ^ 6 * deriv g z + 4 * z ^ 3) + 6 * L.g₃ * z ^ 5 = 0 := by
    filter_upwards [hEventually, hQ.eventually_nhds] with z hz hQEq13
    obtain ⟨ha, hDerivAn, -, -, -⟩ := hz
    have h0 := ha.differentiableAt.hasDerivAt
    have h1 := hDerivAn.differentiableAt.hasDerivAt
    have hd : HasDerivAt Q _ z :=
      (((((hasDerivAt_pow 3 z).mul h1).sub_const 2).pow 2).sub
        (((((hasDerivAt_pow 2 z).mul h0).add_const 1).pow 3).const_mul 4)).add
        ((((hasDerivAt_pow 6 z).mul h0).add (hasDerivAt_pow 4 z)).const_mul L.g₂) |>.add
        ((hasDerivAt_pow 6 z).const_mul L.g₃)
    have h2 : deriv Q z = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (hQEq13 : Q =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ))]
      simp
    rw [hd.deriv] at h2
    simp only [Pi.mul_apply] at h2
    push_cast at h2
    linear_combination h2
  have hEventNe : ∀ᶠ z in 𝓝 (0 : ℂ), z ^ 3 * deriv g z - 2 ≠ 0 := by
    have hc : ContinuousAt (fun z ↦ z ^ 3 * deriv g z - 2) 0 := by fun_prop
    exact hc.eventually_ne (by simp)
  refine eventually_zero_of_punctured_zero (by fun_prop) ?_
  filter_upwards [nhdsWithin_le_nhds hQ, nhdsWithin_le_nhds hEventualEq, nhdsWithin_le_nhds hEventNe,
    self_mem_nhdsWithin] with z hq hDeriv35 hn hZero
  have hzNeZero4 : z ≠ 0 := hZero
  have hq' : Q z = 0 := hq
  simp only [hQDef] at hq'
  have hProductEq : (2 * z ^ 2 * (z ^ 3 * deriv g z - 2)) * (z ^ 2 * (deriv (deriv g) z -
      6 * g z ^ 2 + L.g₂ / 2) - 12 * g z) = 0 := by
    linear_combination z * hDeriv35 - 6 * hq'
  exact (mul_eq_zero.mp hProductEq).resolve_left (by simp [hzNeZero4, hn])

private noncomputable def regularPartCoeff (L : PeriodPair) (i : ℕ) : ℂ :=
  if i = 0 then 0 else (i + 1) * L.G (i + 2)

private lemma iterated_deriv_regular_part_zero (L : PeriodPair) (i : ℕ) :
    iteratedDeriv i (L.weierstrassPExcept 0) 0 = i ! * regularPartCoeff L i := by
  rw [L.iteratedDeriv_weierstrassPExcept_self 0]
  rcases i with _ | i
  · simp [regularPartCoeff]
  · simp [regularPartCoeff, Nat.factorial_succ]
    ring

private lemma iterated_deriv_sq_mul_at_zero (K : ℂ → ℂ) (k : ℕ) (hK : ContDiffAt ℂ (k + 2) K 0) :
    iteratedDeriv (k + 2) (fun z ↦ z ^ 2 * K z) 0 =
      (k + 2) * (k + 1) * iteratedDeriv k K 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hK, Finset.sum_eq_single 2]
  · rw [iteratedDeriv_fun_pow_zero, Nat.cast_choose_two, Nat.add_sub_cancel]
    simp only [↓reduceIte]
    push_cast
    ring
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]
  · intro h
    simp at h

private lemma iterated_deriv_square_convolution (f : ℂ → ℂ) (a : ℕ → ℂ) (k : ℕ) (hf : ContDiffAt ℂ k f 0)
    (ha : ∀ i, iteratedDeriv i f 0 = i ! * a i) :
    iteratedDeriv k (fun z ↦ f z ^ 2) 0 = k ! * ∑ i ∈ range (k + 1), a i * a (k - i) := by
  simp_rw [sq]
  rw [iteratedDeriv_fun_mul hf hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ha, ha, ← Nat.choose_mul_factorial_mul_factorial hik]
  push_cast
  ring

private lemma sum_even_indices_of_odd_zero (f : ℕ → ℂ) (hf : ∀ i, Odd i → f i = 0) (N : ℕ) :
    ∑ i ∈ range (2 * N + 1), f i = ∑ j ∈ range (N + 1), f (2 * j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      hf _ (odd_two_mul_add_one N), sum_range_succ (n := N + 1)]
    simp only [add_zero]
    congr 2

private lemma regular_coeff_convolution_eq_even_sum (L : PeriodPair) (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ range (2 * N + 1), regularPartCoeff L i * regularPartCoeff L (2 * N - i) =
      ∑ m ∈ Icc 2 N, ((2 * m - 1) * L.G (2 * m)) *
        ((2 * ((N + 2 - m : ℕ) : ℂ) - 1) * L.G (2 * (N + 2 - m))) := by
  rw [sum_even_indices_of_odd_zero]
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ', sum_range_succ, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    simp only [regularPartCoeff, mul_zero, ite_true, zero_mul, add_zero, Nat.sub_self]
    rw [show M + 1 + 1 - 2 = M by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hj)
    rw [show 2 * (j + t + 1 + 1) - 2 * (j + 1) = 2 * t + 2 by omega,
      show j + t + 1 + 1 + 2 - (2 + j) = t + 2 by omega]
    simp only [show 2 * (j + 1) ≠ 0 by omega, show 2 * t + 2 ≠ 0 by omega, ite_false]
    push_cast
    ring_nf
  · intro i hi
    have hiNe : i ≠ 0 := by rintro rfl; simp at hi
    have hodd : Odd (i + 2) := hi.add_even even_two
    simp [regularPartCoeff, hiNe, L.G_eq_zero_of_odd _ hodd]

theorem even_eisenstein_recurrence : EvenEisensteinRecurrence := by
  intro L n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
  set g := L.weierstrassPExcept 0 with hg
  have hg0 : AnalyticAt ℂ g 0 := L.analyticAt_weierstrassPExcept 0
  have hU : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have hA : AnalyticOnNhd ℂ g ((L.lattice : Set ℂ) \ {0})ᶜ := L.analyticOnNhd_weierstrassPExcept 0
  have hg1 : AnalyticAt ℂ (deriv g) 0 := hA.deriv 0 (mem_of_mem_nhds hU)
  have hg2 : AnalyticAt ℂ (deriv (deriv g)) 0 := hA.deriv.deriv 0 (mem_of_mem_nhds hU)
  have hH := Filter.EventuallyEq.iteratedDeriv_eq (2 * (p + 2) + 2) (regular_part_differential_identity L :
    (fun z ↦ z ^ 2 * (deriv (deriv g) z - 6 * g z ^ 2 + L.g₂ / 2) - 12 * g z) =ᶠ[𝓝 0]
      fun _ ↦ (0 : ℂ))
  have hK : AnalyticAt ℂ (fun z ↦ deriv (deriv g) z - 6 * g z ^ 2 + L.g₂ / 2) 0 := by fun_prop
  have hK1 : AnalyticAt ℂ (fun z ↦ z ^ 2 * (deriv (deriv g) z - 6 * g z ^ 2 + L.g₂ / 2)) 0 := by
    fun_prop
  have hK2 : AnalyticAt ℂ (fun z ↦ 12 * g z) 0 := by fun_prop
  have hDiffAn : AnalyticAt ℂ (fun z ↦ deriv (deriv g) z - 6 * g z ^ 2) 0 := by fun_prop
  have hSqAn : AnalyticAt ℂ (fun z ↦ g z ^ 2) 0 := by fun_prop
  have hSixSqAn : AnalyticAt ℂ (fun z ↦ 6 * g z ^ 2) 0 := by fun_prop
  have hIterEq : iteratedDeriv (2 * (p + 2)) (deriv (deriv g)) 0 =
      iteratedDeriv (2 * (p + 2) + 1 + 1) g 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
  rw [iteratedDeriv_const, iteratedDeriv_fun_sub hK1.contDiffAt hK2.contDiffAt,
    iterated_deriv_sq_mul_at_zero _ _ hK.contDiffAt, iteratedDeriv_const_mul _ hg0.contDiffAt,
    iteratedDeriv_fun_add hDiffAn.contDiffAt contDiffAt_const,
    iteratedDeriv_fun_sub hg2.contDiffAt hSixSqAn.contDiffAt,
    iteratedDeriv_const_mul _ hSqAn.contDiffAt, iteratedDeriv_const, hIterEq,
    iterated_deriv_square_convolution g (regularPartCoeff L) _ hg0.contDiffAt
      (iterated_deriv_regular_part_zero L),
    iterated_deriv_regular_part_zero, regular_coeff_convolution_eq_even_sum L (p + 2) (by omega)] at hH
  simp only [regularPartCoeff, show 2 * (p + 2) + 1 + 1 ≠ 0 by omega,
    show 2 * (p + 2) ≠ 0 by omega, ite_false, add_zero] at hH
  rw [show p + 2 + 2 = p + 4 by omega, show 2 * (p + 2) + 1 + 1 + 2 = 2 * (p + 4) by omega,
    show 2 * (p + 2) + 2 = 2 * (p + 2) + 1 + 1 by omega, Nat.factorial_succ,
    Nat.factorial_succ] at hH
  rw [show p + 4 - 2 = p + 2 by omega]
  have hF : ((2 * (p + 2))! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hC : (2 * ((2 * (p + 2))! : ℂ) * (2 * p + 6) * (2 * p + 5)) ≠ 0 := by
    have hCoeffNe : (2 * p + 6 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * p + 6 ≠ 0 by omega)
    have h5 : (2 * p + 5 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * p + 5 ≠ 0 by omega)
    simp [hF, hCoeffNe, h5]
  apply mul_left_cancel₀ hC
  push_cast at hH ⊢
  linear_combination hH

end ArithmeticResults
