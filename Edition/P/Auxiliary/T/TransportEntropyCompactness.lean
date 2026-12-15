/- Reading edition
Uses compactness and maximal row entropy to obtain a limiting transport with unit row sums
and convergence of scaled column sums and entropy differences.
-/

module

public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeTransport
variable {ρ κ α : Type} [Fintype ρ] [Fintype κ]

structure IsProbabilityTransport (v : Matrix ρ κ ℤ) (π : ρ → κ → ℝ) : Prop where
  nonneg : ∀ r i, 0 ≤ π r i
  supp : ∀ r i, v r i = 0 → π r i = 0
  total : ∑ r, ∑ i, π r i = 1

def rowEntropy (π : ρ → κ → ℝ) : ℝ := ∑ r, Real.negMulLog (∑ i, π r i)

variable {v : Matrix ρ κ ℤ} {π : ρ → κ → ℝ}

theorem IsProbabilityTransport.row_sum_nonneg (h : IsProbabilityTransport v π) (r : ρ) : 0 ≤ ∑ i, π r i :=
    sum_nonneg fun i _ => h.nonneg r i

theorem IsProbabilityTransport.row_sum_le_one (h : IsProbabilityTransport v π) (r : ρ) : ∑ i, π r i ≤ 1 :=
  h.total ▸ single_le_sum (f := fun r => ∑ i, π r i) (fun r _ => h.row_sum_nonneg r) (mem_univ r)

theorem IsProbabilityTransport.entry_le_one (h : IsProbabilityTransport v π) (r : ρ) (i : κ) : π r i ≤ 1 :=
  (single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans (h.row_sum_le_one r)

theorem IsProbabilityTransport.weighted_col_sum_le_sum_abs (h : IsProbabilityTransport v π) (β : κ → ℝ) : ∑ i,
    (∑ r, π r i) * β i ≤ ∑ i, |β i| := by
  refine sum_le_sum fun i _ => ?_
  have h0 (i : κ) : 0 ≤ ∑ r, π r i := sum_nonneg fun r _ => h.nonneg r i
  have h1 : ∑ r, π r i ≤ 1 := by
    rw [← h.total, sum_comm]
    exact single_le_sum (f := fun i => ∑ r, π r i) (fun i _ => h0 i) (mem_univ i)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (h0 i)).trans (mul_le_of_le_one_left (abs_nonneg _) h1)

theorem IsProbabilityTransport.entropy_sub_rowEntropy_le (h : IsProbabilityTransport v π) :
    transportEntropy v π - rowEntropy π ≤ ∑ r, ∑ i, (abs (Real.log |(v r i : ℝ)|) + 1) := by
  have h1 : 0 ≤ rowEntropy π := sum_nonneg fun r _ => Real.negMulLog_nonneg (h.row_sum_nonneg r) (h.row_sum_le_one r)
  refine (sub_le_self _ h1).trans (sum_le_sum fun r _ => sum_le_sum fun i _ => add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (h.nonneg r i)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (h.entry_le_one r i))
  · linarith [Real.negMulLog_le_one_sub_self (h.nonneg r i), h.nonneg r i]

theorem uniform_of_max_entropy {ν : ρ → ℝ} (h0 : ∀ r, 0 ≤ ν r) (h1 : ∑ r, ν r = 1)
    (h : Real.log (Fintype.card ρ) ≤ ∑ r, Real.negMulLog (ν r)) (r : ρ) : Fintype.card ρ * ν r = 1 := by
  have hb : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos_iff.2 ⟨r⟩
  set b : ℝ := (Fintype.card ρ : ℝ) with hbDef
  by_contra hr
  have hlt : ∑ r, Real.negMulLog (b * ν r) < ∑ r, (1 - b * ν r) :=
    sum_lt_sum (fun r _ => Real.negMulLog_le_one_sub_self (mul_nonneg hb.le (h0 r)))
      ⟨r, mem_univ r, Real.negMulLog_lt_one_sub_self (mul_nonneg hb.le (h0 r)) hr⟩
  simp only [Real.negMulLog_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h1, sum_const, card_univ,
    nsmul_eq_mul, ← hbDef] at hlt
  rw [Real.negMulLog] at hlt
  nlinarith [mul_le_mul_of_nonneg_left h hb.le]

theorem transportEntropy_scale (h : IsProbabilityTransport v π) (b : ℝ) :
    transportEntropy v (fun r i => b * π r i) = b * (transportEntropy v π - Real.log b) := by
  have h1 : ∑ r, ∑ i, π r i * Real.negMulLog b = Real.negMulLog b := by
    simp only [← sum_mul, h.total, one_mul]
  simp only [transportEntropy, Real.negMulLog_mul, sum_add_distrib, h1, mul_assoc, ← mul_sum]
  rw [Real.negMulLog]
  ring

theorem continuous_rowEntropy : Continuous (rowEntropy : (ρ → κ → ℝ) → ℝ) := by
  unfold rowEntropy
  fun_prop

theorem continuous_transport_entropy (v : Matrix ρ κ ℤ) : Continuous fun π : ρ → κ → ℝ => transportEntropy v π := by
  unfold transportEntropy
  fun_prop

theorem exists_probabilityTransport_limit (u : Ultrafilter α) {π : α → ρ → κ → ℝ} (h : ∀ᶠ p in u, IsProbabilityTransport v (π p)) :
    ∃ π₀, IsProbabilityTransport v π₀ ∧ Tendsto π u (𝓝 π₀) := by
  obtain ⟨π₀, -, hπ⟩ := (isCompact_Icc (a := (0 : ρ → κ → ℝ)) (b := 1)).ultrafilter_le_nhds (u.map π)
    (le_principal_iff.2 (h.mono fun p hp => ⟨fun r i => hp.nonneg r i, fun r i => hp.entry_le_one r i⟩))
  have hπ' : Tendsto π u (𝓝 π₀) := hπ
  have he (r : ρ) (i : κ) : Tendsto (fun p => π p r i) u (𝓝 (π₀ r i)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ' r) i
  refine ⟨π₀, ⟨fun r i => ge_of_tendsto (he r i) (h.mono fun p hp => hp.nonneg r i), fun r i hWitness => ?_, ?_⟩, hπ'⟩
  · exact tendsto_nhds_unique (he r i) (tendsto_const_nhds.congr' (h.mono fun p hp => (hp.supp r i hWitness).symm))
  · exact tendsto_nhds_unique (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun i _ => he r i)
      (tendsto_const_nhds.congr' (h.mono fun p hp => hp.total.symm))

theorem exists_transport_of_entropy_gap (u : Ultrafilter α) {π : α → ρ → κ → ℝ} {L : α → ℝ} (hL : Tendsto L u atTop) {K : ℝ}
    (h : ∀ᶠ p in u, IsProbabilityTransport v (π p) ∧ L p * (Real.log (Fintype.card ρ) - rowEntropy (π p)) ≤ K) :
    ∃ w : Matrix ρ κ ℝ, IsTransport v (fun i => ∑ r, w r i) w ∧
      (∀ i, Tendsto (fun p => (Fintype.card ρ : ℝ) * ∑ r, π p r i) u (𝓝 (∑ r, w r i))) ∧
      Tendsto (fun p => Fintype.card ρ * (transportEntropy v (π p) - rowEntropy (π p))) u (𝓝 (transportEntropy v w)) := by
  obtain ⟨π₀, h₀, hπ⟩ := exists_probabilityTransport_limit u (h.mono fun p hp => hp.1)
  have hH : Tendsto (fun p => rowEntropy (π p)) u (𝓝 (rowEntropy π₀)) := (continuous_rowEntropy.tendsto π₀).comp hπ
  have hLogCardLe : Real.log (Fintype.card ρ) ≤ rowEntropy π₀ := by
    have hK : Tendsto (fun p => K / L p) u (𝓝 0) := tendsto_const_nhds.div_atTop hL
    refine sub_nonpos.1 (le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hH) hK ?_)
    filter_upwards [h, hL.eventually_gt_atTop 0] with p hp hp0
    exact (le_div_iff₀' hp0).2 hp.2
  have hu := uniform_of_max_entropy h₀.row_sum_nonneg h₀.total hLogCardLe
  have hLogCardEq : rowEntropy π₀ = Real.log (Fintype.card ρ) := by
    have (r : ρ) : Real.negMulLog (∑ i, π₀ r i) = (∑ i, π₀ r i) * Real.log (Fintype.card ρ) := by
      rw [Real.negMulLog, eq_inv_of_mul_eq_one_right (hu r), Real.log_inv]
      ring
    simp only [rowEntropy, this, ← sum_mul, h₀.total, one_mul]
  refine ⟨fun r i => Fintype.card ρ * π₀ r i, ⟨fun r i => mul_nonneg (Nat.cast_nonneg _) (h₀.nonneg r i),
    fun r i hWitness => by rw [h₀.supp r i hWitness, mul_zero], fun r => by rw [← mul_sum, hu r], fun _ => rfl⟩, fun i => ?_, ?_⟩
  · rw [← mul_sum]
    exact (tendsto_finsetSum _ fun r _ => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ r) i).const_mul _
  · rw [transportEntropy_scale h₀, ← hLogCardEq]
    exact ((((continuous_transport_entropy v).tendsto π₀).comp hπ).sub hH).const_mul _

end AuxiliaryTheory.PlanarValuation.SchemeTransport
