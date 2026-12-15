/- Reading edition
Derives finite dimension sums for integer step filtrations, proves integrability of
centered step functions, and identifies the truncated local pairing of a constant family.
-/

module

public import P.Auxiliary.G.GenericAndLocalFiltrationPairingBounds
import P.Auxiliary.F.FiltrationGramIntegralLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace PairingEstimates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem gram_indicator_add_eq_dim_sum {z : M.F} {R : ℕ} (h : IsIntegerStep z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    pairing2 (Filtration2.indicator2 S) z + (n - R) * FiniteRankModel.size2 S = ∑ i ∈ Finset.range n,
        FiniteRankModel.size2 (M := M) (S ⊓ z.step (R - i)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← h.inner_indicator_add_eq_step_sum]
    push_cast
    ring
  | succ n hn ih =>
    have hn' : (2 * R : ℝ) ≤ n := by exact_mod_cast hn
    have top : z.step (R - n) = ⊤ := top_unique (h.2.1.ge.trans (z.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring

theorem sum_prefix_eq_weighted_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n + 1 : ℕ) - j : ℝ) * a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem le_const_top (𝔟 : SaturatedFamily M) : 𝔟 ≤ SaturatedFamily.const ⊤ := SaturatedFamily.le_iff_pointwise.2 fun e =>
    le_top.trans (SaturatedFamily.const_top_apply e).ge
theorem const_bot_le (𝔟 : SaturatedFamily M) : SaturatedFamily.const ⊥ ≤ 𝔟 := SaturatedFamily.le_iff_pointwise.2 fun e =>
    (SaturatedFamily.const_bot_apply e).le.trans bot_le

private theorem ite_nonpos_ae_eq_ite_neg (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show a ≠ 0 from ha, or_false]

theorem integrable_centered_step (c : SaturatedFiltration M) (χ : SaturatedFamily M → ℝ) (h₀ : χ (SaturatedFamily.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (SaturatedFamily.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have := integrable_comp_of_eventually_const c.anti c.fin (fun a ha => (le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (const_bot_le _)) χ h₀
  exact this.congr (EventuallyEq.rfl.sub (h₁ ▸ ite_nonpos_ae_eq_ite_neg _))

theorem inner_eq_integral_centered_step {L : Type*} [CompleteValuedLattice L] (x y : Filtration2 L) :
    Integrable (fun a => pairing2 (Filtration2.indicator2 (x.step a)) y - if a < 0 then y.mean2 else 0) ∧
      pairing2 x y = ∫ a, (pairing2 (Filtration2.indicator2 (x.step a)) y - if a < 0 then y.mean2 else 0) :=
  ⟨(x.integrable_centered_inner_step y).congr (EventuallyEq.rfl.sub (ite_nonpos_ae_eq_ite_neg _)),
    (x.inner_eq_integral_centered_step y).trans (integral_congr_ae (EventuallyEq.rfl.sub (ite_nonpos_ae_eq_ite_neg _)))⟩

theorem truncated_local_pairing_const {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStep z R)
    (S : M.Sub Unit) : (SaturatedFamily.const S).truncatedLocalPairing g z R = pairing2 (Filtration2.indicator2 S) z := by
  rw [← SaturatedFamily.localPairing_eq_truncated hg _ hz, SaturatedFamily.localPairing_const hg]

theorem generic_inner_comm (c c' : SaturatedFiltration M) : c.genericInner c' = c'.genericInner c := by simp only
    [SaturatedFiltration.genericInner, inner_comm]

theorem sqrt_le_of_le_mul_sqrt {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! lt
  have pos : 0 < √x := hC.trans_lt lt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 pos).le]

end PairingEstimates
end LocalModels
end AuxiliaryTheory
