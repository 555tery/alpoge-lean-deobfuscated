/- Reading edition
Establishes combination laws, Gaussianity, cone representations and distance bounds for
weighted generator sums, then identifies scheme tensors with sums using weighted window
indicators.
-/

module
public import P.CoordinateModels.S.SchemeGeneratorConesAndComplements
public import P.CoordinateModels.G.GaussianWeightedSupportFiltrations
public import P.CoordinateModels.G.GaussianLawsFromMatchedCombinations
import P.CoordinateModels.W.WeightedLineFamiliesAndGramFormulas
import P.Auxiliary.S.ScaleParametersAndPatchWeights

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}
namespace Scheme2
variable (S : Scheme2 D)

def trivial_of_quartic_vanish (γ : ℝ → ℝ≥0) (n : ℕ) : EffectiveMixedShimuraModelForm.PrimePowerCombination W n := fun E a =>
  coneSum Finset.univ fun α => coneSum Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → SampleDomain → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem comb_eq_sum_lineFamily (γ : ℝ → ℝ≥0) (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.trivial_of_quartic_vanish γ n E a = coneSum Finset.univ fun α => S.joinedRays γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem trivial_unit_eq_joinedRays (γ : ℝ → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.trivial_of_quartic_vanish γ n (fun _ : Unit => E) a = S.joinedRays γ n (fun j => a ((), j)) E := by
  rw [comb_eq_sum_lineFamily, Finset.univ_unique, finsetBoxSum_singleton]

omit [W.IsDense] [DecidableEq σ] in
private theorem weighted_sum_smul (γ : ℝ → ℝ≥0) (E : σ → SampleDomain → ZMod (p ^ n)) (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) :
    S.trivial_of_quartic_vanish γ n E (t • a) = t • S.trivial_of_quartic_vanish γ n E a := by
  rw [comb_eq_sum_lineFamily, comb_eq_sum_lineFamily, smul_finset_box_sum2]
  exact finsetBoxSum_congr fun α _ => S.line_family_smul γ t _ _

private theorem weightedGeneratorSum_add (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.trivial_of_quartic_vanish γ n E (a + b) = S.trivial_of_quartic_vanish γ n E a ⊞₂ S.trivial_of_quartic_vanish γ n E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  have exists_uniform_multiplier_of_lifts := (nondegenerate_family_iff.1 hE).1
  rw [comb_eq_sum_lineFamily, comb_eq_sum_lineFamily, comb_eq_sum_lineFamily, ← flat.finsetBoxSum_box (fun α _ => mem α _ (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _))
    fun α _ => mem α _ (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _)]
  exact finsetBoxSum_congr fun α _ => S.line_family_add hγ (exists_uniform_multiplier_of_lifts α) _ _

theorem weightedGeneratorSum_single (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.trivial_of_quartic_vanish γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  have exists_uniform_multiplier_of_lifts := (nondegenerate_family_iff.1 hE).1
  rw [comb_eq_sum_lineFamily, flat.finsetBoxSum_eq_single (Finset.mem_univ α) (mem α _ (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _)) fun β _ e => by
    rw [← S.line_family_zero γ (E β)]
    exact congrArg (S.joinedRays γ n · (E β)) (funext fun k => by simp [e]),
    S.line_family_single_support hγ (exists_uniform_multiplier_of_lifts α) j fun k e => by simp [e], Pi.single_eq_same, one_smul]

private theorem gram_trivial_eq_sum (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hE : Uniform2 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    pairing2 (S.trivial_of_quartic_vanish γ n E a) (S.trivial_of_quartic_vanish γ' n E b) = ∑ x, ∑ y, (a x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n (logInner p γ γ') x y * b y := by
  obtain ⟨ℒ, flat, mem, -, hSpec⟩ := S.exists_common_flat_orthogonal_cone hE
  have exists_uniform_multiplier_of_lifts := (nondegenerate_family_iff.1 hE).1
  rw [comb_eq_sum_lineFamily, comb_eq_sum_lineFamily, flat.inner_cone_sum_cone_sum (fun α _ => mem α _ (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _))
    fun α _ => mem α _ (S.line_family_mem_cone hγ' (exists_uniform_multiplier_of_lifts α) _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e =>
    hSpec α β _ _ e.symm (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _) (S.line_family_mem_cone hγ' (exists_uniform_multiplier_of_lifts β) _), S.gram_line_family_line_family hγ hγ' (exists_uniform_multiplier_of_lifts α)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e => by
    simp [EffectiveMixedShimuraModelForm.blockMinGram, e.symm]]
  simp [EffectiveMixedShimuraModelForm.blockMinGram]

private theorem comb_fixedPolar_and_fixed (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    InFixedPolar (S.trivial_of_quartic_vanish γ n E a) ∧ Invariant2 (fun ω α => E α ω) (S.trivial_of_quartic_vanish γ n E a) :=
  let ⟨_, flat, mem, hN, _⟩ := S.exists_common_flat_orthogonal_cone hE
  hN _ (flat.finsetBoxSum_mem fun α _ => mem α _ (S.line_family_mem_cone hγ ((nondegenerate_family_iff.1 hE).1 α) _))

private theorem comb_restrict_of_supported (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.trivial_of_quartic_vanish γ n E a = S.trivial_of_quartic_vanish γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  exact flat.finsetBoxSum_embedding (u := fun α => S.joinedRays γ n (fun j => a (α, j)) (E α)) i
    (fun α => mem α _ (S.line_family_mem_cone hγ ((nondegenerate_family_iff.1 hE).1 α) _)) fun α hα => by
      rw [show (fun j => a (α, j)) = 0 from funext fun j => ha (α, j) hα, line_family_zero]

private theorem comb_split_two_lines (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.trivial_of_quartic_vanish γ n E a = (S.joinedRays γ n (fun j => a (α, j)) (E α) ⊞₂ S.joinedRays γ n (fun j => a (β, j)) (E β)) ⊞₂
      coneSum ((Finset.univ.erase α).erase β) fun δ => S.joinedRays γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.exists_common_flat_orthogonal_cone hE
  flat.finsetBoxSum_split_pair (u := fun δ => S.joinedRays γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.line_family_mem_cone hγ ((nondegenerate_family_iff.1 hE).1 δ) _)

private theorem trivial_update_eq (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, EffectiveMixedShimuraModelForm.level2 (fun j => a (α, j)) m ≤ EffectiveMixedShimuraModelForm.level2 (fun j => a (β, j)) m) :
    S.trivial_of_quartic_vanish γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.trivial_of_quartic_vanish γ n E a := by
  have two := DigitCombination.nondegenerate_fin_two_iff_pair hE e
  rw [S.comb_split_two_lines hγ (DigitCombination.nondegenerate_update_of_injective hE e u χ) e, S.comb_split_two_lines hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, S.line_family_shift_of_bounds hγ χ ha _ _ (by simpa using DigitCombination.nondegenerate_update_unimodular two u 0),
    S.line_family_unit_invariant hγ _ u (nondegenerate_pair_iff.1 two).1]
  refine congrArg _ (finsetBoxSum_congr fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem exists_controlled_digit_approx (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, isAdmissibleWeight p (δ α i)) ∧
      ControlledApprox Ξ (S.trivial_of_quartic_vanish γ n E a) (coneSum Finset.univ fun α => weighted_digit_sum_mem D n (δ α) (E α)) := by
  have exists_uniform_multiplier_of_lifts := (nondegenerate_family_iff.1 hE).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.hScaledBound8
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => DigitCombination.zero_weight_admissible, controlled_approx_zero_iff.2 (finsetBoxSum_congr fun α _ => ?_)⟩
    rw [weighted_digit_sum_mem, Finset.univ_eq_empty, finsetBoxSum_empty, Finset.range_zero, finsetBoxSum_empty]
  | succ m =>
    have one : ∀ α, ratio_scalar_descends ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [ratio_scalar_descends, Matrix.one_apply]
    have hSlotComp : ∀ α i, digitLinearCombination i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = slotCompression p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : slotCompression p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [slotCompression]
      have d₁ : slotCompression p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [slotCompression, ZMod.val_one]
      funext ω
      simp [digitLinearCombination, ratio_scalar_descends, Matrix.one_apply, apply_ite (slotCompression p 0), d₀, d₁]
    choose δ weight3 controlled_approx_of_same_point using fun α => S.exists_digit_sum_control_line_family hγ (exists_uniform_multiplier_of_lifts α) fun j => a (α, j)
    have := chart2 hE 1 isUnit_one δ weight3 (fun α => S.joinedRays γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [one]; exact (S.line_family_symmetric hγ _).eqv.perm_apply_eq_of_fixes_torsion (exists_uniform_multiplier_of_lifts α)) (fun α => by rw [one]; exact controlled_approx_of_same_point α) hp
    simp only [hSlotComp] at this
    exact ⟨_, δ, weight3, this⟩

theorem comb_matchedGenerated (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    MatchedGenerated (S.trivial_of_quartic_vanish γ n E a) := by
  obtain ⟨Ξ, δ, hδ, controlled_approx_of_same_point⟩ := S.exists_controlled_digit_approx hγ hE a
  have digits := DigitCombination.nondegenerate_digit_family hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => slotCompression p q.2 ∘ E q.1) digits
  have hDigits := matchedGenerated_weightedSupportSum D (le_trans (by norm_num) S.hScaledBound8) (E := fun q : σ × Fin n => slotCompression p q.2 ∘ E q.1) digits
    (fun q => δ q.1 q.2) fun q => hδ _ _
  rw [flat.finsetBoxSum_prod fun q => mem _ q (hδ _ _)] at hDigits
  rw [finsetBoxSum_congr (u := fun α => weighted_digit_sum_mem D n (δ α) (E α)) fun α _ =>
    flat.finsetBoxSum_range fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)] at controlled_approx_of_same_point
  rwa [MatchedGenerated, controlled_approx_of_same_point.extendedGroupLaw.1, controlled_approx_of_same_point.extendedGroupLaw.2.1]

theorem scheme_tensor_admissible (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) : EffectiveMixedShimuraModelForm.PrimePowerCombinationLaws (S.trivial_of_quartic_vanish γ n) (logInner p γ γ) (logIntegral p γ) lam where
  add _ a b hE := S.weightedGeneratorSum_add hγ hE a b
  smul E t a _ := S.weighted_sum_smul γ E t a
  gram _ a b hE := S.gram_trivial_eq_sum hγ hγ hE a b
  sub _ i _ hE ha := S.comb_restrict_of_supported hγ hE i ha
  hEquivariant E a g hE := by
    rw [comb_eq_sum_lineFamily, smul_finset_box_sum]
    exact finsetBoxSum_congr fun α _ => (S.line_family_symmetric hγ _).eqv g _ ((nondegenerate_family_iff.1 hE).1 α)
  shearMatrix E a α β u χ e hu hE ha := by
    obtain ⟨u, rfl⟩ := hu
    exact S.trivial_update_eq hγ hE a e u χ ha
  independent_shift E Z f a hE ind ha := by
    rw [trivial_unit_eq_joinedRays, trivial_unit_eq_joinedRays]
    have eqv := (S.line_family_symmetric hγ fun j => a ((), j)).eqv
    exact shift_eq_of_le_partition eqv ((S.line_family_le_smul_partition hγ le _).mono_partition_scale eqv (mul_le_of_le_one_right' ha)) hE ind f
  mod E E' a hE hRenamed := by
    rw [trivial_unit_eq_joinedRays, trivial_unit_eq_joinedRays]
    simpa using AsympMonotone (S.line_family_symmetric hγ _).eqv (app_le_app_iff.1 (S.line_family_le_smul_partition hγ le fun j => a ((), j))) hE hRenamed
  independentZeta E Z a hE ind := by
    have mem := S.line_family_mem_cone hγ hE fun j => a ((), j)
    have sub := (S.generator_cone_flat_polar_fixed hE).2
    have prod := indep_product_formulas ind (sub _ mem).1 (polar_partitionElement hE.1) (sub _ (mem.box (S.top_mem2 E))).1 (sub _ mem).2
      (partitionElement_fixedByStabilizer hE.1) (stabilizer_fixed_closed_subcone Z).1.zero (partitionElement_fixedByStabilizer ind.2.1)
    rw [EffectiveMixedShimuraModelForm.component2, one_smul, trivial_unit_eq_joinedRays, ← S.gram_line_family_partition hγ hE]
    refine (congrArg _ (partitionElement_pair_of_indep ind).1).trans ?_
    simpa using prod.2.1
  combination_mem _ _ _ _ := EquivariantModel.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' :=
    (indep_product_formulas ind (S.comb_fixedPolar_and_fixed hγ hE a).1 (S.comb_fixedPolar_and_fixed hγ hE b).1 (S.weightedGeneratorSum_add hγ hE a b ▸ (S.comb_fixedPolar_and_fixed hγ hE _).1)
      (S.comb_fixedPolar_and_fixed hγ hE a).2 (S.comb_fixedPolar_and_fixed hγ hE b).2 hy.2 hy'.2).1
  mean _ a hE := (S.comb_fixedPolar_and_fixed hγ hE a).1.mean2
  tail _ a A hE := by
    obtain ⟨int, bound⟩ := (S.comb_matchedGenerated hγ hE a).gaussian_moments_and_box 2
    refine (EffectiveMixedShimuraModelForm.ElementaryShear.dist_truncate_sq_le_moment _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem exists_comb_of_mem_generator_cone (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.trivial_of_quartic_vanish γ n E a := by
  have zero : 0 = S.trivial_of_quartic_vanish γ n E 0 := (finsetBoxSum_zero fun α _ => S.line_family_zero γ (E α)).symm
  induction hx with
  | gen h =>
    obtain ⟨α, _ | j, hj, rfl⟩ := h
    · exact ⟨0, (S.generator_zero_level hγ ((nondegenerate_family_iff.1 hE).1 α)).trans zero⟩
    · exact ⟨_, (S.weightedGeneratorSum_single hγ hE α ⟨j, hj⟩).symm⟩
  | zero => exact ⟨0, zero⟩
  | box _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ih'
    exact ⟨a + b, (S.weightedGeneratorSum_add hγ hE a b).symm⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih
    exact ⟨c • a, (S.weighted_sum_smul γ E c a).symm⟩

omit [Fintype σ] in
private theorem blockMinGram_le_level_mul {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) : EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y ≤ n * κ := by
  rw [EffectiveMixedShimuraModelForm.blockMinGram]
  split_ifs
  · have : min (x.2 : ℕ) y.2 + 1 ≤ n := (min_le_left _ _).trans_lt x.2.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hκ
  · positivity

theorem dist_sq_comb_le (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.trivial_of_quartic_vanish γ n E a) (S.trivial_of_quartic_vanish γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * logDistSq p γ γ' := by
  have nonneg : 0 ≤ logDistSq p γ γ' := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have gram : ∀ x y, EffectiveMixedShimuraModelForm.blockMinGram σ n (logDistSq p γ γ') x y =
      EffectiveMixedShimuraModelForm.blockMinGram σ n (logInner p γ γ) x y + EffectiveMixedShimuraModelForm.blockMinGram σ n (logInner p γ' γ') x y - 2 * EffectiveMixedShimuraModelForm.blockMinGram σ n (logInner p γ γ') x y := fun x y => by
    simp only [EffectiveMixedShimuraModelForm.blockMinGram, logDistSq_eq hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.trivial_of_quartic_vanish γ n E a) (S.trivial_of_quartic_vanish γ' n E a) ^ 2
      = ∑ x, ∑ y, (a x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n (logDistSq p γ γ') x y * a y := by
        rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, S.gram_trivial_eq_sum hγ hγ hE, S.gram_trivial_eq_sum hγ' hγ' hE, S.gram_trivial_eq_sum hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (a x : ℝ) * (n * logDistSq p γ γ') * a y := by
        gcongr with x _ y _
        exact blockMinGram_le_level_mul nonneg x y
    _ = n * (∑ q, (a q : ℝ)) ^ 2 * logDistSq p γ γ' := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private theorem comb_eq_sum_window_generators {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) (𝒥 : CombinationSystem W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, Uniform2 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E)
    (hE : Uniform2 fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = coneSum Finset.univ fun q => w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
  classical
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  have single : ∀ (q : σ × Λ × Fin n) (t : ℝ≥0),
      𝒥.comb E (Pi.single q t) = t • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := fun ⟨α, l, j⟩ t => by
    rw [← h l j _ ((nondegenerate_family_iff.1 hE).1 α), show Pi.single (α, l, j) t = t • (Pi.single (α, l, j) 1 : _ → ℝ≥0) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], 𝒥.weighted_sum_smul E t _ hE,
      𝒥.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => Pi.single_eq_of_ne
        (fun e => hq ⟨(), (congrArg Prod.fst e).symm⟩) _]
    congr 2
    funext q
    change (Pi.single (α, l, j) 1 : σ × Λ × Fin n → ℝ≥0) (α, q.2) = _
    simp [Pi.single_apply]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, Pi.single q (w q)) =
      coneSum s fun q => w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.weighted_sum_smul E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.weightedGeneratorSum_add E _ _ hE, ih, single, finset_box_sum_insert_of_flat flat hq fun q _ =>
        mem q.1 _ (S.cone_smul_stepLevel_succ (isWindowWeight_windowIndicator (hΛ _ q.2.1.2)) _ _ _)]
  rw [← part, Finset.univ_sum_single]

theorem schemeTensor_eq_window_comb {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) (𝒥 : CombinationSystem W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, Uniform2 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E)
    (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    EffectiveMixedShimuraModelForm.schemeTensor 𝒥 E a = S.trivial_of_quartic_vanish (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) n E a := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  have exists_uniform_multiplier_of_lifts := (nondegenerate_family_iff.1 hE).1
  have pf : ∀ l : Λ, isWindowWeight p (windowIndicator η l) := fun l => isWindowWeight_windowIndicator (hΛ l l.2)
  have term : ∀ α (l : Λ) (j : Fin n) (t : ℝ≥0), t • S.G (windowIndicator η l) n (j + 1) (E α) ∈ ℒ := fun α l j t =>
    mem α _ (S.cone_smul_stepLevel_succ (pf l) t j _)
  rw [EffectiveMixedShimuraModelForm.schemeTensor, S.comb_eq_sum_window_generators hΛ 𝒥 h hE, flat.finsetBoxSum_prod fun q : σ × Λ × Fin n => term q.1 q.2.1 q.2.2 _, trivial_of_quartic_vanish]
  refine finsetBoxSum_congr fun α _ => ?_
  rw [flat.finsetBoxSum_prod fun q : Λ × Fin n => term α q.1 q.2 _, flat.cone_sum_comm fun l _ j _ => term α l j _]
  refine finsetBoxSum_congr fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, S.generator_finset_sum (fun (l : Λ) _ => (pf l).smul _) j.2 (exists_uniform_multiplier_of_lifts α), smul_finset_box_sum2]
  exact finsetBoxSum_congr fun l _ => by rw [S.generator_smul_weight (pf l) _ j.2 (exists_uniform_multiplier_of_lifts α), mul_smul]

end Scheme2
end AuxiliaryTheory.CoordinateModels
