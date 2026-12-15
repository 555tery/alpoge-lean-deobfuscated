/- Reading edition
Constructs local point representatives with disjoint supports, obtains limits and bounds
for adjusted degrees, and derives a four-point inequality for scaled heights.
-/

module

public import P.Auxiliary.T.TripleNormUltralimitContinuity
import P.Auxiliary.F.FinitePlaceWeightedDistance
import P.Auxiliary.F.FourPointAbcAuxiliaryFiltration
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
private theorem local_radius_nonneg_of_pos (τ : S.exists_geometric_base_change.LocalPointData) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.tendsto_log_div.2 dist_nonneg).trans (τ.hNeBot4 ⟨0, hm⟩)

private theorem local_point_bound_nonneg (τ : S.exists_geometric_base_change.LocalPointData) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [HeightModel.LocalPointData.bound, hm]
  · exact mul_nonneg (by positivity) (S.local_radius_nonneg_of_pos τ hm)

private theorem exists_disjoint_local_representatives (τ : S.exists_geometric_base_change.LocalPointData) :
    ∃ (g : ProjectiveVarieties2) (I : Fin τ.m → ℕ → Finset CoordSlot) (n : Fin τ.m → S.LocalSequence),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.IsBoundedVolumeZeroFamily (τ.u k) (n k) ∧
        S.point2 (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ supportFunction (τ.u k i), ∀ h ∈ diagonal_equalizer_stable (agreeOn (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.exists_fixed_representative (τ.ok k)
    (fun i => (diagonal_equalizer_stable (agreeOn (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n rowSchedule e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨rowSchedule k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh

theorem exists_adjusted_degree_approximation (τ : S.exists_geometric_base_change.LocalPointData) : ∃ ν : ℕ → ArithmeticModel.LocalPointData S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.DegreeCompatible y x.1 → Tendsto (fun i => S.d.adjustedD (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.auxiliary_structure_of_components x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧
      LocalModels.IsIntegerStep (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ MetricCone.norm2 (y i).center2 ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.adjustedD (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [DegreeTheory.adjustedD_triv, HeightModel.LocalPointData.auxiliary_structure_of_components] using (IsAdmissibleExtension.tendsto_height_and_nonneg hy.1).1
    · filter_upwards [hy, S.eventually_pos_lam_sq_mul_J] with i hi pos
      simp only [DegreeTheory.adjustedD_triv, HeightModel.LocalPointData.bound, hm]
      have := S.d.D_nonneg hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.exists_disjoint_local_representatives τ
  choose ν matrixBlock mem periodPoints2 sum using fun i =>
    exists_local_data_of_coprime_blocks hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (mem_support_iff_mem_primeFactors.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have wittAdditionPullback : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.hDisjoint7 h
    have lim := (IsAdmissibleExtension.tendsto_height_and_nonneg hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.tendsto_normalized_busemann_sum (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [wittAdditionPullback] with i hi
    rw [DegreeTheory.adjustedD, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.local_radius_nonneg_of_pos τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.weighted_dist_sum_le (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.hNeBot4 k).trans_lt ha)
    filter_upwards [hy, size, S.eventually_scale_bounds2, S.eventually_radius_log_le_height_scale (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, hIndexJ, _⟩ err
    have hSignSq := S.hA.disjointBlock τ.m (fun k => I k i) (g i) (ν i) (matrixBlock i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => periodPoints2 i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [periodPoints2 i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1

theorem hSignSq (τ : S.exists_geometric_base_change.LocalPointData) (x : S.X) : -S.D x + τ.auxiliary_structure_of_components x ≤ τ.bound * norm2 x := by
  obtain ⟨ν, -, lim, bound⟩ := S.exists_adjusted_degree_approximation τ
  obtain ⟨y, hy, least⟩ := S.exists_rep_ht_eq_D x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.eventually_mul_rpow_le_mul_rpow K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.eventually_scale_bounds2] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.auxiliary_structure_of_components x) ≤ τ.bound * (norm2 x + ε) + ε := fun ε hε => by
    have norm := S.eventually_le_mul_lambda_of_tendsto hy.tendsto_scaled_norm.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (norm2 x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.eventually_pos_lam_sq_mul_J] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (norm2 x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith

private theorem constantLift_bounded_of_le {a c : ℕ → ℕ} (hc : R.ExpBounded (constantLift c)) (h : ∀ i, a i ≤ c i) : R.ExpBounded (constantLift a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i

theorem span_le2 {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.ExpBounded (constantLift c)) : ∀ (τ : S.exists_geometric_base_change.LocalPointData) (A₀ A₁ : ℝ≥0) (z₀ z₁ zLast y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.boundedStepPoints A₀ → z₁ ∈ S.boundedStepPoints A₀ → zLast ∈ S.boundedStepPoints A₀ → y ∈ S.boundedStepPoints A₁ →
    -S.D y + τ.auxiliary_structure_of_components y + S.normalizedPairLimit a y z₀ + S.normalizedPairLimit b y z₁ + S.normalizedPairLimit c y zLast + S.logRatioPairing a c y z₀ ≤
      (Place2.fin c).depth R * (norm2 y * (S.tripleNormLimit z₀ z₁ zLast + norm2 y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.auxiliary_structure_of_components z₀) + (S.D z₁ - τ.auxiliary_structure_of_components z₁) + (S.D zLast - τ.auxiliary_structure_of_components zLast)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ zLast y wittAdditionPullback b₀ b₁ bi hYBound23
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.exists_adjusted_degree_approximation τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.exists_integerStep_rep_ht_eq_D b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.exists_integerStep_rep_ht_eq_D b₁
  obtain ⟨residue_partition_sum_mem, relIndex_ne_zero3, chartData4, ii⟩ := S.exists_integerStep_rep_ht_eq_D bi
  obtain ⟨w, rw, hEvalSingle, hPairIndep⟩ := S.exists_integerStep_rep_ht_eq_D hYBound23
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.tendsto_normalized_rounded_radius A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.tendsto_normalized_rounded_radius A₁
  have int : ∀ i v, LocalModels.IsIntegerStep (![x₀ i, x₁ i, residue_partition_sum_mem i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (hPairIndep i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.isFiniteBasic (![x₀ i, x₁ i, residue_partition_sum_mem i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, relIndex_ne_zero3.1.fin i, rw.1.fin i]
  choose h' hRelFinite boundedBy_dual hNormSq4 hOffBound using fun i =>
    exists_four_point_auxiliary S.hA.fourPointAbc (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 wittAdditionPullback] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.tendsto_laurent_correction_limit hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.eventually_le_mul_lambda_of_tendsto l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.eventually_le_mul_lambda_of_tendsto l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendsto_finitePair_limit (constantLift_bounded_of_le hc fun i => (hac i).2) rw r₀)).add
    (S.tendsto_finitePair_limit (constantLift_bounded_of_le hc hbc) rw r₁)).add (S.tendsto_finitePair_limit hc rw relIndex_ne_zero3)).add real
  have right := (hc.tendsto_log_div.1.mul ((rw.tendsto_scaled_norm.2.1.mul ((S.tendsto_tripleNormLimit r₀ r₁ relIndex_ne_zero3).add rw.tendsto_scaled_norm.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim zLast residue_partition_sum_mem relIndex_ne_zero3))
  rw [e₀, e₁, chartData4] at right
  rw [hEvalSingle] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.eventually_le_mul_lambda_of_tendsto total (lt_add_of_pos_right _ hε)
    have hSignSq := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.eventually_scale_bounds2,
        R.eventually_mul_rpow_le_mul_rpow (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ hIndexJ
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨hRelFinite i, boundedBy_dual i, by linarith, (hNormSq4 i).trans hi⟩)
    filter_upwards [hSignSq, off, range, S.eventually_cubic_log_le_height_scale (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.eventually_scale_bounds2]
      with i hSignSq off range err ⟨hl, hIndexJ, _⟩
    have := hOffBound i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [degree_blockSum_ge]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.local_point_bound_nonneg τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.budget (fun i => Real.log (c i)) * (MetricCone.norm2 y.1 * (_ + MetricCone.norm2 y.1) + _) + _ + _
  linarith

end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
