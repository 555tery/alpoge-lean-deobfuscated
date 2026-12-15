/- Reading edition
Proves height and logarithm inequalities, finds number field elements of small height with
prescribed archimedean sizes, and uses them to produce local trace scaling data for
reduced basis families.
-/

module
public import P.Arithmetic.U.UniformFinitePlaceMatrixDenominators
public import P.Arithmetic.T.TraceMatrixPivotBounds
import P.Arithmetic.C.ConductorBoundsForSmallPrimeEnlargement

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem height_zpow {F : Type} [Field F] [NumberField F] (x : F) (e : ℤ) :
    ht (x ^ e) = (e.natAbs : ℝ) * ht x := by
  rcases e with n | n
  · simp [ht_pow]
  · rw [zpow_negSucc, ht_inv, ht_pow]
    simp [Int.natAbs_negSucc]

private theorem exists_two_zpow_approx {x : ℝ} (hx : 0 < x) :
    ∃ e : ℤ, x ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ 2 * x ∧ (e.natAbs : ℝ) * Real.log 2 ≤ |Real.log x| + 1 := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hx (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n + 1, hn2, ?_, ?_⟩
  · rw [zpow_add_one₀ two_ne_zero]
    linarith
  · have hLogTwo3 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (n : ℝ) * Real.log 2 < Real.log x := by
      rw [← Real.log_zpow]
      exact Real.log_lt_log (zpow_pos two_pos _) hn1
    have h2 : Real.log x ≤ ((n + 1 : ℤ) : ℝ) * Real.log 2 := by
      rw [← Real.log_zpow]
      exact Real.log_le_log hx hn2
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos hLogTwo3, ← abs_mul]
    push_cast at h2 ⊢
    rw [abs_le]
    constructor <;> cases abs_cases (Real.log x) <;> nlinarith

theorem exists_element_with_place_sizes {F : Type} [Field F] [NumberField F] {x : ℝ} (hx : 0 < x) :
    ∃ t : F, t ≠ 0 ∧ ht t ≤ |Real.log x| + 1 ∧ ∀ v : InfinitePlace F, x ≤ v t ∧ v t ≤ 2 * x := by
  obtain ⟨e, he1, hESq, hSmallE⟩ := exists_two_zpow_approx hx
  have hWitness : ∀ v : InfinitePlace F, v ((2 : F) ^ e) = (2 : ℝ) ^ e := fun v => by
    rw [map_zpow₀]
    congr 1
    exact_mod_cast v.map_natCast 2
  refine ⟨(2 : F) ^ e, zpow_ne_zero _ two_ne_zero, ?_, fun v => ⟨(hWitness v).symm ▸ he1, (hWitness v).symm ▸ hESq⟩⟩
  rw [height_zpow]
  refine le_trans ?_ hSmallE
  have : ht (2 : F) ≤ Real.log 2 := by exact_mod_cast ht_nat_cast_le_log4 (F := F) 2
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω : Type}

theorem ReducedBasisFamily.transferCost_discr_le_exp (V : ReducedBasisFamily hT s d Ω) (o : Ω) :
    V.transferCost * ((discr (V.X o).F).natAbs : ℝ) ^ V.transferCost ≤ Real.exp (2 * V.transferCost * (V.X o).size) := by
  have hs : 1 ≤ (V.X o).size := (V.X o).one_le_size
  have hD : 1 + Real.log |(discr (V.X o).F : ℝ)| ≤ (V.X o).size := one_add_log_discr_le_conductor_size _
  have hpos : (0 : ℝ) < ((discr (V.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have hDBound2 : ((discr (V.X o).F).natAbs : ℝ) ≤ Real.exp (V.X o).size := by
    rw [← Real.log_le_iff_le_exp hpos, Nat.cast_natAbs, Int.cast_abs]
    linarith
  have hL : (V.transferCost : ℝ) ≤ Real.exp (V.transferCost * (V.X o).size) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [(Nat.cast_nonneg V.transferCost : (0 : ℝ) ≤ V.transferCost)]
  calc (V.transferCost : ℝ) * ((discr (V.X o).F).natAbs : ℝ) ^ V.transferCost
      ≤ Real.exp (V.transferCost * (V.X o).size) * Real.exp (V.X o).size ^ V.transferCost :=
        mul_le_mul hL (pow_le_pow_left₀ hpos.le hDBound2 _) (pow_nonneg hpos.le _) (Real.exp_pos _).le
    _ = Real.exp (2 * V.transferCost * (V.X o).size) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

private theorem log_le_of_le_exp {Q a : ℝ} (hNonneg60 : 0 ≤ Q) (ha : 0 ≤ a) (h : Q ≤ Real.exp a) : Real.log Q ≤ a := by
  rcases hNonneg60.eq_or_lt with rfl | hQ
  · simpa using ha
  · exact (Real.log_le_iff_le_exp hQ).2 h

private theorem two_fifty_six_le_exp_six : (256 : ℝ) ≤ Real.exp 6 := by
  rw [← Real.log_le_iff_le_exp (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith

theorem ReducedBasisFamily.exists_local_trace_scaling_data (V : ReducedBasisFamily hT s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp (δ * V.J o) ≤ V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (LocalTraceScalingData V pivot A c δ o) := by
  obtain ⟨C₀, hCZeroNonneg3, hC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ V.patchState ≤ C₀ := ⟨max V.patchState 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c', hcPrime, hDual⟩ := s.scaledTraceBound_le_exp (2 * V.transferCost)
  obtain ⟨c₁, hCOne4, hc₁⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      Real.log (s.σ.chartDegree2 * s.β.d).factorial + (s.σ.chartDegree2 * s.β.d : ℕ) * (2 * V.transferCost + d) ≤ c₁ :=
    ⟨_, by positivity, le_rfl⟩
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊, C₀ + c₁ + c' + 7, by positivity, fun o pivot hmax hEstimate4 => ?_⟩
  have hIndexJ : 1 ≤ V.J o := V.one_le_bound3 o
  have hsBound : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).one_le_size
  have hLamBound : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.coeffMem2 o i)]
    have h1 := V.valuePos o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.patchState * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, hqLower, hQGe, hQLeExp2, hqEstimate2, hqSpec7⟩ :=
    hT.depthCase.1 4 (V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) hEstimate4
  have hProduct := hqSpec7 C₀ hCZeroNonneg3
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have hqPos2 : (0 : ℝ) < q := by exact_mod_cast hqLower
  norm_num at hQGe hQLeExp2 hqEstimate2
  choose t hScalarCondition hIndexBound15 htv using fun i => exists_element_with_place_sizes (F := (V.X o).F) (V.coeffMem2 o i)
  have hNonneg60 : (0 : ℝ) ≤ V.transferCost * ((discr (V.X o).F).natAbs : ℝ) ^ V.transferCost := by positivity
  have hLogQ2 := log_le_of_le_exp hNonneg60 (by positivity) (V.transferCost_discr_le_exp o)
  obtain ⟨U, hU3, hNormBound5, hUSpec13⟩ := (V.C o).exists_uniform_matrix_denominator (V.admissible o) hT (V.reduced o)
  choose hInitialData5 hLocalCondition6 using hUSpec13
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.chartDegree2 * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.chartDegree2 * s.β.d : ℕ) := Nat.cast_nonneg _
    refine hNormBound5.trans ?_
    calc Real.log (s.σ.chartDegree2 * s.β.d).factorial + (s.σ.chartDegree2 * s.β.d : ℕ) *
          (Real.log (V.transferCost * ((discr (V.X o).F).natAbs : ℝ) ^ V.transferCost) + d * (V.X o).size)
        ≤ Real.log (s.σ.chartDegree2 * s.β.d).factorial * (V.X o).size + (s.σ.chartDegree2 * s.β.d : ℕ) *
          ((2 * V.transferCost + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have hUExpBound : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast hU3)]
    exact hUc
  have hInfinitePlaces : ∀ v : InfinitePlace (V.X o).F, ∃ T : TraceMatrixPattern s, (V.C o).InfinitePlaceMatrixBounds (V.f o) T
      (T.scale_transfer_props A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have hvAux : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).exists_pattern_pivot_bound hT (V.reduced o) hScalarCondition (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.coeffMem2 o _) ?_
    · rw [inv_pow, map_inv₀, hvAux, inv_mul_le_iff₀ (pow_pos hqPos2 _), mul_one]
      exact (hLamBound i).trans hProduct
    · rw [map_mul, hvAux, v.map_natCast]
      have hd := hDual _ _ hNonneg60 hs (V.transferCost_discr_le_exp o)
      have hp := V.coeffMem2 o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact two_fifty_six_le_exp_six.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.scaledTraceBound (V.transferCost * ((discr (V.X o).F).natAbs : ℝ) ^ V.transferCost)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose inverse_bounded_of_mul_eq_one hFinalEstimate5 using hInfinitePlaces
  refine ⟨{
      q := q
      U := U
      t := t
      initialData6 := hInitialData5
      parameterData := inverse_bounded_of_mul_eq_one
      q_pos := hqLower
      uCondition := hU3
      single_one_ne_zero2 := hScalarCondition
      eventually_log_q_le_log_J_mul := ?_
      log_U_le := ?_
      indexCondition := fun i => ?_
      globalCondition := ?_
      archimedean_assembly_bound := fun v a => ?_
      localCondition := fun l => hLocalCondition6 l _ _ _ _
      finalEstimate := hFinalEstimate5 }⟩
  · have hAuxBound : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, pivot⟩ := hQLeExp2
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul two_fifty_six_le_exp_six (hLamBound _)
            (V.coeffMem2 o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos hqPos2 8) hAuxBound
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.valuePos o i
    have h3 : V.patchState * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := hIndexBound15 i
    nlinarith
  · linarith
  · have hWitness := (htv ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hqPos2 _)]
    linarith [hmax a]

end ArithmeticCore.FrobeniusProjectiveFiltration
