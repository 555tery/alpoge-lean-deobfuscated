/- Reading edition
Combines generic fiber distance estimates with shrinking error dimensions to bound how far
binomial substitution shifts filtration steps when the initial measure is atomless.
-/

module

public import P.PrimeCoordinates.A.AffineGradingBinomialDefectBounds
public import P.Auxiliary.F.FiltrationApproximationAndMerging
public import P.Auxiliary.F.FiltrationFirstMomentIntegrals

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
open LocalModels FiniteRankModel MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem dist_translate_one (x : M.F) : dist (x.translate2 1) x = √M.mass2 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self,
      Filtration2.inner_translate_left, Filtration2.inner_translate_right,
    Filtration2.inner_translate_left, Filtration2.degree_translate]
  congr 1
  rw [show AuxiliaryTheory.mass2 (M.Sub Unit) = M.mass2 from rfl]
  ring

theorem eventually_dist_normalize_trunc_le (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (normalizeTrunc R z) z ≤ √M.mass2 + 1 := by
  filter_upwards [(Filtration2.tendsto_dist_truncate z).eventually_le_const one_pos] with R hR
  refine (dist_triangle_left _ _ (z.truncate2 R)).trans (add_le_add ?_ (by rwa [dist_comm]))
  exact (Filtration2.dist_discretize_le one_pos _).trans_eq (one_mul _)

theorem half_norm_sq_sub_le_of_dist_bounds {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (norm2 x ^ 2 - norm2 y ^ 2) / 2 ≤ 4 * c * (norm2 z + 2 * c) := by
  have h₁ : norm2 x ≤ dist x z + norm2 z := dist_triangle x z 0
  have h₂ : norm2 y ≤ dist y z + norm2 z := dist_triangle y z 0
  have h₃ : norm2 z ≤ dist y z + norm2 y := dist_comm y z ▸ dist_triangle z y 0
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h₄ : (norm2 x - norm2 y) * (norm2 x + norm2 y) ≤ 4 * c * (2 * norm2 z + 4 * c) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (normOf_nonneg x) (normOf_nonneg y)) (by positivity)
  linarith

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem M)

theorem dim_upperTail_inf_lower_le {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    size2 (S.G.upperTail H ⊓ S.Lower θ H) ≤ size2 (S.L₀.step (H * S.h)) - size2 (S.L₀.step (H * S.h + θ)) := by
  have h := dim_sup_add_dim_inf (S.G.upperTail H ⊓ S.Lower θ H) (S.L₀.step (H * S.h + θ))
  have bot : S.G.upperTail H ⊓ S.Lower θ H ⊓ S.L₀.step (H * S.h + θ) = ⊥ := by
    rw [inf_assoc, inf_comm (S.Lower θ H), Lower, (S.compl _).inf_eq_bot, inf_bot_eq]
  have le : S.G.upperTail H ⊓ S.Lower θ H ⊔ S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) :=
    sup_le (inf_le_left.trans (S.ge H).le) (S.L₀.anti (by linarith))
  rw [bot, dim_bot] at h
  linarith [dim_mono le]

theorem eventually_dim_errorSubspace_le (hh : 0 < S.h) (ha : ∀ a, S.L₀.extendedGroupLaw {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → size2 (errorSubspace S.G (S.Lower θ) N) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₀, h'⟩ := (((Filtration2.tendsto_val_step_atTop S.L₀).eventually_le_const h3).and
    ((Filtration2.tendsto_val_step_atTop S.L').eventually_le_const h3)).exists
  obtain ⟨N, hN⟩ := exists_nat_ge (n / S.h)
  have hN : (n : ℝ) ≤ N * S.h := (div_le_iff₀ hh).1 hN
  have lim : Tendsto (fun θ : ℝ => ∑ H ∈ Finset.Ico (-N : ℤ) N,
      (size2 (S.L₀.step (H * S.h)) - size2 (S.L₀.step (H * S.h + θ)))) (𝓝 0) (𝓝 (∑ _H ∈ Finset.Ico (-N : ℤ) N, 0)) := by
    refine tendsto_finsetSum _ fun H _ => ?_
    have : Tendsto (fun θ : ℝ => H * S.h + θ) (𝓝 0) (𝓝 (H * S.h)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (H * S.h)
    have := ((S.L₀.continuousAt_val_step_of_no_atom (ha _)).tendsto.comp this).const_sub (val (S.L₀.step (H * S.h)))
    rwa [sub_self] at this
  rw [Finset.sum_const_zero] at lim
  refine ⟨N, (lim.eventually_le_const h3).mono fun θ hθ h => (dim_errorSubspace_le _).trans ?_⟩
  have t₀ : size2 (S.G.upperTail N) ≤ ε / 3 := by
    rw [S.ge]; exact (dim_mono (S.L₀.anti (by simpa using hN))).trans h₀
  have t' : size2 (S.G.lowerTail (-N)) ≤ ε / 3 := by
    rw [S.lt]; exact (dim_mono (S.L'.anti (by simpa using hN))).trans h'
  linarith [Finset.sum_le_sum fun H (_ : H ∈ Finset.Ico (-N : ℤ) N) => S.dim_upperTail_inf_lower_le h H]

variable [Infinite K]

def GenericFiberDistBound (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : FiltrationConfiguration M,
    dist (T.exists_geometric_base_change.supportFiltration.eval2 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem eventually_half_norm_sq_loss_le (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ →
    S.GenericFiberDistBound v Λ → ∀ᶠ R in atTop,
    (norm2 (S.component2 hΛ R).x₁ ^ 2 - norm2 ((S.component2 hΛ R).exists_geometric_base_change.supportFiltration.eval2
        v) ^ 2) / 2 ≤ E * Λ := by
  set c : ℝ := 2 * √M.mass2 + 1 with hc
  have μ := Real.sqrt_nonneg M.mass2
  refine ⟨4 * c * (norm2 S.L₁ + 2 * c), fun Λ hΛ h₁ hfix => ?_⟩
  filter_upwards [eventually_dist_normalize_trunc_le (Λ • S.L₀), eventually_dist_normalize_trunc_le (Λ • S.L₁),
    eventually_dist_normalize_trunc_le ((Λ • S.L').translate2 1)] with R d₀ d₁ d'
  have d'' := dist_triangle (normalizeTrunc R ((Λ • S.L').translate2 1)) ((Λ • S.L').translate2 1) (Λ • S.L')
  rw [dist_translate_one] at d''
  have hx : dist (S.component2 hΛ R).x₁ (Λ • S.L₁) ≤ c := d₁.trans (by linarith)
  have hy : dist ((S.component2 hΛ R).exists_geometric_base_change.supportFiltration.eval2 v) (Λ • S.L₁) ≤ 3 * c :=
    (hfix _).trans ((add_le_add (add_le_add d₀ d₁) d'').trans (by linarith))
  refine (half_norm_sq_sub_le_of_dist_bounds hx hy).trans ?_
  have : (1 : ℝ) ≤ Λ := h₁
  rw [normOf_smul, mul_assoc (4 * c)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem rel_binomial_image_le_dim_error {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (hWitness : v ≠ 0) (hfix : ∀ e,
    S.GenericFiberDistBound v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    ValuedLattice.rel ((S.L₁.step β).mapEnd (S.G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ size2 (errorSubspace S.G (S.Lower (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := S.eventually_half_norm_sq_loss_le v
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b + size2 (errorSubspace S.G (S.Lower (1 / p ^ (j + a))) N)) atTop
      (𝓝 (0 + _)) := ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (S.rel_binomial_map_le_norm_defect p hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ hWitness).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

theorem localPairScore {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.extendedGroupLaw {a} = 0) {v : K × K} (hWitness : v ≠ 0)
    (hfix : ∀ e, S.GenericFiberDistBound v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).mapEnd (S.G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => ValuedLattice.le_of_rel_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.eventually_dim_errorSubspace_le (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (ValuedLattice.rel_anti_right _ (S.L₁.anti (by linarith))).trans
    ((S.rel_binomial_image_le_dim_error p hh hWitness hfix n a β N).trans (h₁ (by positivity)))

end AffineWeightedSystem
end AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
