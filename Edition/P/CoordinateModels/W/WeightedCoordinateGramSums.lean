/- Reading edition
Computes Gram pairings of finite box sums and combines coordinate shift invariance with
divisibility conditions to bound pairings against nondegenerate linear combinations.
-/

module
public import P.CoordinateModels.G.GeneratorLevelReductionAndProjection
import P.PrimeCoordinates.D.DigitPartitionsAndUniformity
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts
import P.PrimeCoordinates.S.SimpleApproximationOfBoundedProfiles

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WeightedCoordinateSums
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {γ γ' : ℝ → ℝ≥0}

theorem finite_bddAbove (h : isWindowWeight p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, hLamLowerBound⟩ := h.1.exists_uniform_bound
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ admissibleWindow p
  · have pos : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    exact hLamLowerBound μ ⟨by linarith [hμ.1], by linarith [hμ.2, hμ.1]⟩
  · exact (h.2 μ hμ).trans_le zero_le

theorem zero_shift_invariant_finset_sum {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (SampleDomain → Γ) →
    W.M.F} {Z : SampleDomain → Δ} {y : W.M.F}
    {s : Finset σ} {f : σ → Δ → Γ} (h : ∀ l ∈ s, ApproxShiftInvariant 0 x Z (f l) y) :
    ApproxShiftInvariant 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun E _ _ => by simp
  | insert a s ha ih =>
    intro E hE ind
    obtain ⟨hShiftNondegenerate, hShiftIndep⟩ := EquivariantIndependence.shift hE ind fun z => ∑ l ∈ s, f l z
    have first := dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) E hE ind)
    have second := dist_le_zero.1 (h a (Finset.mem_insert_self a s) _ hShiftNondegenerate hShiftIndep)
    simp only [Finset.sum_insert ha, add_comm (f a _), ← add_assoc]
    rw [second, first, dist_self]

variable (S : Scheme2 D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → SampleDomain → ZMod (p ^ n)}
  {j j' : σ → ℕ}

omit [W.IsDense] in
theorem cone_generators_stepLevel (hγ : isWindowWeight p γ) (hi : i ≤ n) (E : SampleDomain → ZMod (p ^ n)) :
    Cone (S.coneGenerators n E) (S.G γ n i E) :=
  .gen (.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem partition_element_mem_cone (E : SampleDomain → ZMod (p ^ n)) : Cone (S.coneGenerators n E) (partitionValue W E) :=
    .gen (.inr (.inr rfl))

variable (hDataZ : Uniform2 fun ω l => Z l ω)
include hDataZ

theorem gram_box_sums_eq_sum {x y : σ → W.M.F} (hx : ∀ l, Cone (S.coneGenerators n (Z l)) (x l)) (hy : ∀ l,
    Cone (S.coneGenerators n (Z l)) (y l)) :
    pairing2 (coneSum Finset.univ x) (coneSum Finset.univ y) = ∑ l, pairing2 (x l) (y l) := by
  obtain ⟨ℒ, flat, mem, -, hFlatCondition⟩ := S.exists_common_flat_orthogonal_cone hDataZ
  rw [flat.inner_cone_sum_cone_sum (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ e => hFlatCondition l k _ _ e.symm (hx l) (hy k)) (by simp)

theorem gram_weighted_box_sums (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    pairing2 (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) (coneSum Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      logInner p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [gram_box_sums_eq_sum S hDataZ (fun l => cone_generators_stepLevel S hγ (hj l) _) fun l =>
      cone_generators_stepLevel S hγ' (hj' l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.gram _ _ _ _ _ _ hγ hγ' (hj l) (hj' l) ((nondegenerate_family_iff.1 hDataZ).1 l)

theorem gram_partition_weighted_box_sum (hγ : isWindowWeight p γ) (hj : ∀ l, j l ≤ n) :
    pairing2 (partitionValue W fun ω l => Z l ω) (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) =
        logIntegral p γ * ∑ l, (j l : ℝ) := by
  rw [partitionElement_eq_boxSum hDataZ Finset.univ fun _ _ => by simp [funext_iff],
    gram_box_sums_eq_sum S hDataZ (fun l => partition_element_mem_cone S _) fun l =>
        cone_generators_stepLevel S hγ (hj l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.gram_partition_generator hγ (hj l) ((nondegenerate_family_iff.1 hDataZ).1 l)

theorem weighted_box_sum_polar_and_fixed (hγ : isWindowWeight p γ) (hj : ∀ l, j l ≤ n) :
    InFixedPolar (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
    Invariant2 (fun ω l => Z l ω) (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) :=
  let ⟨_, flat, mem, hN, _⟩ := S.exists_common_flat_orthogonal_cone hDataZ
  hN _ (flat.finsetBoxSum_mem fun l _ => mem l _ (cone_generators_stepLevel S hγ (hj l) _))

theorem weighted_box_sum_reindex_embedding (hγ : isWindowWeight p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      coneSum Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) :=
  let ⟨_, flat, mem, _⟩ := S.exists_common_flat_orthogonal_cone hDataZ
  flat.finsetBoxSum_embedding e (fun l => mem l _ (cone_generators_stepLevel S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.generator_zero_level hγ ((nondegenerate_family_iff.1 hDataZ).1 l)]

theorem shift_invariant_dvd_coordinate (hγ : isWindowWeight p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : ApproxShiftInvariant 0 (S.G γ n i) (fun ω l => Z l ω) (fun z => c * z l)
      (coneSum Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.exists_common_flat_orthogonal_cone hDataZ
  have mem' : ∀ k, S.G γ n (j k) (Z k) ∈ ℒ := fun k => mem k _ (cone_generators_stepLevel S hγ (hj k) _)
  obtain ⟨χ, rfl⟩ := hc
  rw [← Finset.insert_erase (Finset.mem_univ l), finset_box_sum_insert_of_flat flat (Finset.notMem_erase l _) fun k _ => mem' k]
  refine ApproxShiftInvariant.box (S.up_symmetric hγ hi) (hN _ (mem' l)).2 (hN _ (flat.finsetBoxSum_mem fun k _ => mem' k)).2
    fun E hE ind => dist_le_zero.2 ?_
  exact S.generator_digit_relation_pow_mul hγ hi (hj l) (by omega) χ E (Z l) (nondegenerate_pair_iff.2 ⟨hE,
      (nondegenerate_family_iff.1 hDataZ).1 l,
    ind.mono (EquivariantIndependence.factors_through_self E) fun _ _ e => congrFun e l⟩)

theorem linear_combination_gram_lower_bound (hγ : isWindowWeight p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : Uniform2 fun ω => ∑ l, c l * Z l ω) :
    i * logInner p γ γ ≤ pairing2 (S.G γ n i fun ω => ∑ l, c l * Z l ω) (coneSum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, hLamLowerBound⟩ := finite_bddAbove hγ
  have key := gram_lower_of_approx_shift (S.up_symmetric hγ hi) (S.generator_le_smul_partition hγ hLamLowerBound
      hi) hDataZ.1 (f := fun z => ∑ l, c l * z l) hA
    (weighted_box_sum_polar_and_fixed S hDataZ hγ hj).2 (zero_shift_invariant_finset_sum fun l _ =>
        shift_invariant_dvd_coordinate S hDataZ hγ hj hi l (hc l))
  have norm := S.gram _ _ _ _ _ _ hγ hγ hi hi hA
  rw [min_self, inner_self] at norm
  rw [zero_mul, sub_zero] at key
  exact norm.ge.trans key

end AuxiliaryTheory.CoordinateModels.WeightedCoordinateSums
