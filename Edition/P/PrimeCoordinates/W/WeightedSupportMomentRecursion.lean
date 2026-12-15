/- Reading edition
Combines mixed moment identities for sums omitting one coordinate with norm estimates to
derive Gaussian moment bounds for weighted support sums when p ≥ 3.
-/

module

public import P.PrimeCoordinates.W.WeightedSupportTailFactorization

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W)
namespace WeightedSupportSystem
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, isAdmissibleWeight p (γ α))
  {E : σ → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Filtration2.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.fibre_interp_indicator_eq_box_add (γ α) (E α)))
include rep

omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem rep_sum_except (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.weightedSupportSum (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : ∀ ω, ∑ i, X i ω - X j ω = ∑ i : {i // i ≠ j}, X i ω := fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_sub_cancel_left]
  simpa only [e, weightedSupportSum] using rep_finset_box_sum (Φ := Φ) Finset.univ fun i : {i // i ≠ j} => rep i

private theorem has_all_moments_sum_except (j : σ) : HasAllMoments ν fun ω => ∑ i, X i ω - X j ω :=
  have hSupportRepFamily := fun α => D.weighted_support_rep_has_all_moments (hγ α) (hE.one2 α) (rep α)
  (HasAllMoments.sum2 _ fun α _ => hSupportRepFamily α).sub2 (hSupportRepFamily j)

private theorem integral_mul_sum_sub_pow_eq_zero (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have hIndepExceptJ := hE.reindex3 (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.fixed_weighted_support_sum (fun i : {i // i ≠ j} => hγ i) hIndepExceptJ
  have hSupportAtJ := D.gram_weighted_support_eq_zero (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integral_weighted_rep_mul_eq_zero (hγ j) (hE.one2 j) hIndepExceptJ.1 fix fix hSupportAtJ hSupportAtJ (rep j)
      (D.rep_sum_except rep j)
    (D.rep_sum_except rep j) (F := fun q => q.1 ^ n) (by fun_prop)
    ((D.weighted_support_rep_has_all_moments (hγ j) (hE.one2 j) (rep j)).mul ((D.has_all_moments_sum_except
        hγ hE rep j).pow n)).integrable2

private theorem integral_sq_mul_sum_sub_pow (hp : 3 ≤ p) (j : σ) (n : ℕ) : ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    norm2 (D.fibre_interp_indicator_eq_box_add (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have others := (D.has_all_moments_sum_except hγ hE rep j).pow n
  exact Filtration2.Flat.integral_sq_mul_of_constant_tail_ratio (rep j) (D.rep_sum_except rep j) (fun a =>
      D.weighted_tail_eq_val_mul_sq_norm (fun i : {i // i ≠ j} => hγ i)
    (hE.reindex3 (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) (F := fun t => t ^ n) (by fun_prop)
    (((D.weighted_support_rep_has_all_moments (hγ j) (hE.one2 j) (rep j)).pow 2).mul others).integrable2 others.integrable2

private theorem even_moment_sum_le_with_error (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, norm2 (D.fibre_interp_indicator_eq_box_add (γ j) (E j)) ^ 2) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ t, t ^ (2 * m + 2) ∂(D.fibre_interp_indicator_eq_box_add (γ j) (E j)).extendedGroupLaw) := by
  simp only [fun j => Filtration2.Flat.integral_law_eq_integral_comp (rep j) (F := fun t => t ^ (2 * m + 2)) (by fun_prop)]
  exact integral_even_pow_sum_le (fun α => D.weighted_support_rep_has_all_moments (hγ α) (hE.one2 α) (rep α)) (fun _ => sq_nonneg _) hδ m
    (D.integral_mul_sum_sub_pow_eq_zero hγ hE rep) fun j => D.integral_sq_mul_sum_sub_pow hγ hE rep hp j _
end Flat

theorem integrable_pow_support_sum (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.weightedSupportSum γ E).extendedGroupLaw := by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_coordinate_representation hE id γ hγ
  exact (Filtration2.Flat.integrable_law_iff (rep_finset_box_sum _ rep) (by fun_prop)).2
    ((HasAllMoments.sum2 _ fun α _ => D.weighted_support_rep_has_all_moments (hγ α) (hE.one2 α) (rep α)).pow n).integrable2

theorem sum_sq_norm_le_sq_norm_support_sum : ∑ α, norm2 (D.fibre_interp_indicator_eq_box_add (γ α) (E α)) ^ 2 ≤
    norm2 (D.weightedSupportSum γ E) ^ 2 := by
  rw [← inner_self (D.weightedSupportSum γ E)]
  refine (Finset.sum_le_sum fun α _ => ?_).trans (sum_inner_le_inner_finset_box_sum _ _ _)
  rw [inner_comm, ← inner_self]
  refine le_trans ?_ (sum_inner_le_inner_finset_box_sum _ _ _)
  exact Finset.single_le_sum (f := fun β => pairing2 (D.fibre_interp_indicator_eq_box_add (γ α) (E α))
      (D.fibre_interp_indicator_eq_box_add (γ β) (E β))) (fun β _ =>
    gram_nonneg_of_le_self (D.symmetric2 (hγ α)) (D.le (hγ α) (hγ α) fun _ _ => le_rfl) (hE.one2 α)
        ((D.weighted_support_fixed_by_stabilizer (hγ β) hE β).fixed_by_finite_coord_stabilizer hE.1))
    (Finset.mem_univ α)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem weighted_support_law_eq (α : σ) {e e' : SampleDomain → ZMod p} (he : Uniform2 e) (hOneLeE4 : Uniform2 e') :
    (D.fibre_interp_indicator_eq_box_add (γ α) e).extendedGroupLaw = (D.fibre_interp_indicator_eq_box_add (γ α) e').extendedGroupLaw := by
  obtain ⟨g, rfl⟩ := conj' he.1 hOneLeE4.1 fun c => (he.2 c).trans (hOneLeE4.2 c).symm
  rw [← D.eqv _ (hγ α) g e he, (smul_preserves_law_moment g _).1]

theorem even_moment_le_prime_power_error (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.weightedSupportSum γ E).extendedGroupLaw ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, norm2 (D.fibre_interp_indicator_eq_box_add (γ α) (E α)) ^ 2) * ∫ s,
          s ^ (2 * m) ∂(D.weightedSupportSum γ E).extendedGroupLaw) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw) := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have tpos : 0 < t := by rw [ht]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * (2 * N)) := ⟨_, rfl⟩
  have hTFourthMulQ : (t ^ 2) ^ 2 * q = 1 := by
    rw [ht, hq, ← pow_mul, inv_pow, ← pow_mul, Nat.cast_pow, show N * (2 * 2) = 2 * (2 * N) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = t ^ 2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, eq_inv_of_mul_eq_one_right hTFourthMulQ, Real.sqrt_inv,
      Real.sqrt_sq (sq_nonneg t), inv_inv]
  obtain ⟨E', hIndepCopies⟩ := exists_nondegenerate_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power2 (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE hIndepCopies
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_coordinate_representation hIndepCopies id (fun j => γ j.1) fun j => hγ j.1
  have left : FiniteRankModel.mapFiltration φ hφ (coneSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.weightedSupportSum γ E := by
    rw [map_filtration_box_sum]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, t ^ 2 * ∑ l, ω ⟨α, l⟩)
      (FiniteRankModel.mapFiltration ψ hψ (coneSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [map_filtration_box_sum]
    refine rep_finset_box_sum _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.weighted_support_comp_even_power (hγ α) (hIndepCopies.one2 _) hq, ← root]
    exact Φ.smul _ (rep_finset_box_sum _ fun l => rep ⟨α, l⟩)
  have moment : ∀ n : ℕ, ∫ s, s ^ n ∂(D.weightedSupportSum γ E).extendedGroupLaw = (t ^ 2) ^ n * ∫ ω, (∑ j, ω j) ^ n ∂ν := fun n => by
    rw [← left, isoTransfer_preserves_total, ← isoTransfer_preserves_total ψ hψ,
        Filtration2.Flat.integral_law_eq_integral_comp right (by fun_prop), ← integral_const_mul]
    simp only [← Finset.mul_sum, mul_pow, Fintype.sum_sigma]
  have hExtendedLawEq : ∀ j : Σ _ : σ, Fin q, (D.fibre_interp_indicator_eq_box_add (γ j.1) (E' j)).extendedGroupLaw =
      (D.fibre_interp_indicator_eq_box_add (γ j.1) (E j.1)).extendedGroupLaw := fun j =>
    D.weighted_support_law_eq hγ j.1 (hIndepCopies.one2 j) (hE.one2 j.1)
  have main := D.even_moment_sum_le_with_error (fun j => hγ j.1) hIndepCopies rep hp tpos m
  simp only [Filtration2.norm_sq_eq_integral_sq, hExtendedLawEq, Fintype.sum_sigma (fun j : Σ _ : σ, Fin q =>
      ∫ s, _ ∂(D.fibre_interp_indicator_eq_box_add (γ j.1) (E j.1)).extendedGroupLaw),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  rw [moment, moment]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_
  have split : t ^ 2 + t = t ^ 2 * (1 + t⁻¹) := by field_simp
  simp only [Filtration2.norm_sq_eq_integral_sq, split, mul_pow (t ^ 2), pow_add (t ^ 2)]
  linear_combination (2 * m + 1) * (t ^ 2) ^ (2 * m) * ((1 + t) ^ (2 * m) *
    ((∑ α, ∫ s, s ^ 2 ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw) * ∫ ω, (∑ j, ω j) ^ (2 * m) ∂ν) +
      (1 + t⁻¹) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw) * hTFourthMulQ

theorem even_moment_recursion (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.weightedSupportSum γ E).extendedGroupLaw ≤
    (2 * m + 1) * (norm2 (D.weightedSupportSum γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.weightedSupportSum γ E).extendedGroupLaw) := by
  set c := ∑ α, norm2 (D.fibre_interp_indicator_eq_box_add (γ α) (E α)) ^ 2
  set M := ∫ s, s ^ (2 * m) ∂(D.weightedSupportSum γ E).extendedGroupLaw
  set R := ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have cont : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * (c * M) + (t ^ 2 + t) ^ (2 * m) * R) := by
    fun_prop
  have le := ge_of_tendsto' ((cont.tendsto 0).comp small) fun N => D.even_moment_le_prime_power_error hγ hE hp m N rfl
  have hM : 0 ≤ M := integral_nonneg fun s => (even_two_mul m).pow_nonneg s
  simp only [add_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero hm), zero_mul] at le
  exact le.trans (by gcongr; exact D.sum_sq_norm_le_sq_norm_support_sum hγ hE)

theorem support_sum_has_gaussian_moments (hp : 3 ≤ p) : HasGaussianMoments (D.weightedSupportSum γ E) := fun k => by
  refine ⟨D.integrable_pow_support_sum hγ hE _, ?_⟩
  induction k with
  | zero => simpa using ((Filtration2.distribution_univ (D.weightedSupportSum γ E)).trans W.mass).le
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [Filtration2.norm_sq_eq_integral_sq]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (D.even_moment_recursion hγ hE hp hm).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by positivity)).trans_eq ?_)
    rw [show 2 * (n + 1 + 1) - 1 = 2 * n + 1 + 2 by omega, show 2 * n.succ - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    ring
end WeightedSupportSystem

end AuxiliaryTheory.PrimeCoordinates
