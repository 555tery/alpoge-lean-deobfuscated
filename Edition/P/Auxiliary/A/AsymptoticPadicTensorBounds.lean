/- Reading edition
Uses subadditivity and entrywise p-adic lower bounds to establish convergence of
normalized tensor-power costs and derive a logarithmic bound for finite sums.
-/

module

public import P.Auxiliary.P.PadicTensorDecompositionBounds
import P.Auxiliary.L.LagrangeCoefficientExtraction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s a : ℝ} (hGPos3 : 0 < G)
include hGPos3

set_option linter.unusedSectionVars false

private theorem neg_padic_val_le_cost {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ padicDecompositionCost F ℓ G S y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hr => (of_infVal_lt hGPos3 (Function.ne_iff.2 ⟨x, hx⟩) hr).neg_padicValRat_le hGPos3 hx

private theorem neg_padic_val_le_normalized_cost {x : ∀ v, X v} (hx : S x ≠ 0) {n : ℕ} (hn : 0 < n) :
    -(padicValRat ℓ (S x) : ℝ) ≤ padicDecompositionCost F ℓ G (scale2 n S) y / n := by
  have hp : (scale2 n S fun v _ => x v) = S x ^ n := by simp [scale2]
  have := neg_padic_val_le_cost (F := F) (ℓ := ℓ) (y := y) hGPos3 (hp ▸ pow_ne_zero n hx : (scale2 n S fun v _ => x v) ≠ 0)
  rw [hp, padicValRat.pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  push_cast at this
  linarith

private theorem tensor_pow_cost_subadditive (h0 : S ≠ 0) : Subadditive fun n => padicDecompositionCost F ℓ G
    (scale2 n S) y := fun m n => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := of_infVal_lt (F := F) (ℓ := ℓ) (y := y) hGPos3 (tensorPow_ne_zero h0 m) (lt_add_of_pos_right _ (half_pos hε))
  have hn := of_infVal_lt (F := F) (ℓ := ℓ) (y := y) hGPos3 (tensorPow_ne_zero h0 n) (lt_add_of_pos_right _ (half_pos hε))
  linarith [((hm.tensor2 hGPos3 hn).of_intRestricts hGPos3 (tensorPow_add S m n).1).infVal_le hGPos3 (tensorPow_ne_zero h0 _)]

private theorem tendsto_normalized_tensor_pow_cost (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => padicDecompositionCost F ℓ G (scale2 n S) y / n) atTop (𝓝 (asymptoticValuation F ℓ G S y)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hb : BddBelow (Set.range fun n : ℕ => padicDecompositionCost F ℓ G (scale2 n S) y / n) := by
    refine ⟨min 0 (-(padicValRat ℓ (S x) : ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (min_le_right _ _).trans (neg_padic_val_le_normalized_cost hGPos3 hx hn)
  convert (tensor_pow_cost_subadditive hGPos3 h0).tendsto_lim hb
  rw [asymptoticValuation, Subadditive.lim]
  congr 1
  ext r
  exact ⟨fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩, fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩⟩

theorem eventually_tensor_pow_decomposition (h0 : S ≠ 0) (h : asymptoticValuation F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, PadicDecompBound F ℓ G y (scale2 n S) (n * a) := by
  filter_upwards [(tendsto_normalized_tensor_pow_cost hGPos3 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn hnNonneg
  exact of_infVal_lt hGPos3 (tensorPow_ne_zero h0 n) ((div_lt_iff₀' (by exact_mod_cast hnNonneg)).1 hn)

theorem exists_tensor_pow_decomposition (h0 : S ≠ 0) (h : asymptoticValuation F ℓ G S y < a) : ∃ n : ℕ, 0 < n ∧
    PadicDecompBound F ℓ G y (scale2 n S) (n * a) :=
  ((eventually_gt_atTop 0).and (eventually_tensor_pow_decomposition hGPos3 h0 h)).exists

theorem PadicDecompBound.mul_asymptotic_cost_le {n : ℕ} (h : PadicDecompBound F ℓ G y (scale2 n S) r) (h0 :
    S ≠ 0) : n * asymptoticValuation F ℓ G S y ≤ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [scale2] using h.neg_padicValRat_le hGPos3 (x := fun _ => Fin.elim0) (by simp [scale2])
  rw [← le_div_iff₀' (by exact_mod_cast hn)]
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩ ⟨n, hn, rfl⟩ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact neg_padic_val_le_normalized_cost hGPos3 hx hk
  · exact div_le_div_of_nonneg_right (h.infVal_le hGPos3 (tensorPow_ne_zero h0 n)) n.cast_nonneg

theorem PadicDecompBound.asymptotic_cost_le {n : ℕ} (h : PadicDecompBound F ℓ G y (scale2 n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    asymptoticValuation F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.mul_asymptotic_cost_le hGPos3 h0) (by exact_mod_cast hn)

private theorem exists_uniform_additive_bound (h : ∀ᶠ n : ℕ in atTop, PadicDecompBound F ℓ G y (scale2 n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, PadicDecompBound F ℓ G y (scale2 n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose r hr using fun n : ℕ => PadicDecompBound.exists_bound (F := F) (ℓ := ℓ) (G := G) (y := y) (scale2 n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun n : Fin N => r n - n * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hr n).mono hGPos3 (by linarith [hK ⟨n, hn⟩, le_max_left K 0])
  · exact (hN n hn).mono hGPos3 (by linarith [le_max_right K 0])

private theorem big_tensor_decomposition_of_pow {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ} {K : ι → ℝ}
    (h : ∀ i (n : ℕ), PadicDecompBound F ℓ G y (scale2 n (T i)) (n * a + K i)) {n : ℕ} (u : Fin n → ι) :
    PadicDecompBound F ℓ G y (bigTensor fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e (i : ι) := Fintype.equivFin {k // u k = i}
  have hcard : ∑ i, Fintype.card {k // u k = i} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv u), Fintype.card_fin]
  have h1 := PadicDecompBound.bigTensor hGPos3 fun i => h i (Fintype.card {k // u k = i})
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hcard] at h1
  refine h1.of_intRestricts hGPos3 (IntRestricts.sub' (fun v x i j => x ((e i).symm j)) fun x => ?_)
  rw [bigTensor, bigTensor, ← Fintype.prod_fiberwise u]
  refine prod_congr rfl fun i _ => ?_
  rw [scale2, ← (e i).symm.prod_comp]
  exact prod_congr rfl fun j _ => by rw [((e i).symm j).2]

theorem asymptotic_cost_sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (h : ∀ i, T i ≠ 0 → asymptoticValuation F ℓ G (T i) y ≤ s)
    (h0 : ∑ i, T i ≠ 0) : asymptoticValuation F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hEventuallyTensor (i : ι) : ∀ᶠ n : ℕ in atTop, PadicDecompBound F ℓ G y (scale2 n (T i)) (n * (s + ε)) := by
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show scale2 n (T i) = 0 from funext fun _ => by simp [scale2, hi, hn.ne']]
      exact PadicDecompBound.topPath _
    · exact eventually_tensor_pow_decomposition hGPos3 hi ((h i hi).trans_lt (lt_add_of_pos_right _ hε))
  choose K hK using fun i => exists_uniform_additive_bound hGPos3 (hEventuallyTensor i)
  refine TensorDegeneration.le_of_linear_const_bound (c := ∑ i, K i) fun n => PadicDecompBound.mul_asymptotic_cost_le hGPos3 ?_ h0
  rw [show scale2 n (∑ i, T i) = ∑ u : Fin n → ι, bigTensor fun k => T (u k) from
    funext fun z => by simp only [scale2, bigTensor, Finset.sum_apply, Fintype.prod_sum]]
  refine PadicDecompBound.sum2 (fun u => big_tensor_decomposition_of_pow hGPos3 hK u) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← Real.exp_log (pow_pos hc n), ← Real.exp_add, Real.log_pow]
  congr 1
  field_simp
  ring

end AuxiliaryTheory.PlanarValuation
