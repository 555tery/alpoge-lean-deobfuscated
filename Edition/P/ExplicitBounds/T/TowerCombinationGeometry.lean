/- Reading edition
Derives entropy bounds for changing modular approximations, exact distance and Gram
formulas for tower combinations, a coefficient distance bound, and renaming equivariance.
-/

import P.ExplicitBounds.P.PrimeBlockTowerApproximation
import P.ExplicitBounds.M.ModularReductionApproximationLaws

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

section Points

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
  {κ κ₁ : ℝ} {l : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem nondegenerate_coordinate {q : ℕ} [NeZero q] {E : σ → SampleDomain → ZMod q}
    (h : Uniform2 fun ω α => E α ω) (β : σ) : Uniform2 (E β) :=
  h.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β)
    fun c => ⟨fun _ => c, rfl⟩)

private theorem dist_restricted_comb_le_entropy_sum (hz : PrimePowerCombinationLaws ζ κ κ₁ l) (E E' : σ → SampleDomain → ZMod (p ^ n))
    (a : σ × Fin n → ℝ≥0) (hE : Uniform2 fun ω α => E α ω) (hRenamed : Uniform2 fun ω α => E' α ω)
    (s : Finset σ) :
    dist (ζ E fun x => if x.1 ∈ s then a x else 0) (ζ E' fun x => if x.1 ∈ s then a x else 0) ≤
      ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(PrimeCoordinates.H fun ω => E α ω - E' α ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
    let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
    rw [hz.sub E i _ hE fun _ _ => rfl, hz.sub E' i _ hRenamed fun _ _ => rfl,
      Subsingleton.elim (E ∘ i) (E' ∘ i), dist_self]
  | insert β s hβ ih =>
    let i : Unit ↪ σ := ⟨fun _ => β, fun _ _ _ => rfl⟩
    have hsplit : (fun x : σ × Fin n => if x.1 ∈ insert β s then a x else 0) =
        (fun x => if x.1 = β then a x else 0) + fun x => if x.1 ∈ s then a x else 0 := by
      funext x
      by_cases h : x.1 = β <;> simp [h, hβ]
    have hFamilyAux : ∀ F : σ → SampleDomain → ZMod (p ^ n), (Uniform2 fun ω α => F α ω) →
        ζ F (fun x => if x.1 = β then a x else 0) = ζ (F ∘ i) fun x => a (β, x.2) := fun F hF => by
      rw [hz.sub F i _ hF fun x hx => ite_eq_right_iff.2 fun h => (hx ⟨(), h.symm⟩).elim]
      congr 1
      funext x
      exact ite_eq_left rfl
    rw [hsplit, hz.add E _ _ hE, hz.add E' _ _ hRenamed, Finset.sum_insert hβ, hFamilyAux E hE,
      hFamilyAux E' hRenamed]
    refine (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ ih)
    exact hz.mod (E β) (E' β) _ (nondegenerate_coordinate hE β) (nondegenerate_coordinate hRenamed β)

end Points

def towerEntropyBound : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (P : Nat.Primes) (E E' : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (p p' : ℝ)
      (a : σ × Fin n → ℝ≥0),
    P ∈ S.primeDivisors → NondegenerateModApprox ((P : ℕ) ^ n) Z E p → NondegenerateModApprox ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.spanningFamily P E a) (S.spanningFamily P E' a) ≤ (∑ x, (a x : ℝ)) * S.entropyErrorBound (p + p')

theorem tower_entropy_bound : towerEntropyBound := by
  intro A d n S σ _ _ Z P E E' p p' a hP hE hRenamed hpp
  have hp : 0 ≤ p + p' :=
    add_nonneg (MeasureTheory.measureReal_nonneg.trans hE.2)
      (MeasureTheory.measureReal_nonneg.trans hRenamed.2)
  have hLogPowBound : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.width2 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hSecond P hP).2 n.cast_nonneg
  have hH (α : σ) : PrimeCoordinates.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.width2) :=
    (mod_approx_entropy_bound _ Z E E' p p' hE hRenamed hpp α).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLogPowBound hp))
  have h := dist_restricted_comb_le_entropy_sum (S.hDependent P hP) E E' a hE.1 hRenamed.1 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  refine h.trans ?_
  rw [PrimeFrameData.entropyErrorBound, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [NNReal.coe_sum, show ∀ x y z : ℝ, 4 * (x * y) * z = y * (4 * x * z) by
    intros; ring]
  gcongr
  exact hH α

def towerMetricIdentities : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.primeDivisors → Uniform2 (fun ω α => E α ω) →
    dist (S.spanningFamily P E a) (S.spanningFamily P E b) = coefficientDistance S a b ∧ norm2 (S.spanningFamily P E a) =
        coefficientDistance S a 0 ∧
      pairing2 (S.spanningFamily P E a) (S.spanningFamily P E b) = blockGramForm S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

section SupportingLemmas2

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem coeff_gram_sub_self (S : PrimeFrameData d n) (u v : σ × Fin n → ℝ) :
    blockGramForm S (fun x => u x - v x) (fun x => u x - v x) =
      blockGramForm S u u - blockGramForm S u v - blockGramForm S v u + blockGramForm S v v := by
  simp only [blockGramForm, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem coeff_gram_le_row_sum_sq (S : PrimeFrameData d n) (c : σ × Fin n → ℝ) :
    blockGramForm S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.hKNonneg7
  simp only [blockGramForm, blockMinGram, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  calc _ ≤ |c (α, j) * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * c (α, k)| := le_abs_self _
    _ = |c (α, j)| * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * |c (α, k)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    _ ≤ |c (α, j)| * (n * S.κ) * |c (α, k)| := by
      gcongr
      exact_mod_cast (min_le_left _ _).trans_lt j.isLt
    _ = _ := by ring

end SupportingLemmas2

theorem tower_metric_identities : towerMetricIdentities := by
  intro A d n S σ _ _ P E a b hP hU
  have hip (u v : σ × Fin n → ℝ≥0) : pairing2 (S.spanningFamily P E u) (S.spanningFamily P E v) =
      blockGramForm S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    (S.hDependent P hP).gram E u v hU
  have hNormSqEq (u : σ × Fin n → ℝ≥0) : norm2 (S.spanningFamily P E u) ^ 2 =
      blockGramForm S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    rw [← hip, MetricCone.pairing2, dist_self]
    ring
  have hdist : dist (S.spanningFamily P E a) (S.spanningFamily P E b) ^ 2 =
      blockGramForm S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [coeff_gram_sub_self, ← hip, ← hip, ← hip, ← hip, MetricCone.pairing2, MetricCone.pairing2,
        MetricCone.pairing2, MetricCone.pairing2,
      dist_self, dist_self, dist_comm (S.spanningFamily P E b)]
    ring
  refine ⟨?_, ?_, hip a b⟩
  · rw [coefficientDistance, ← hdist, Real.sqrt_sq dist_nonneg]
  · simp only [coefficientDistance, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [← hNormSqEq]
    exact (Real.sqrt_sq dist_nonneg).symm

def coeffDistanceSqBound : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    coefficientDistance S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

theorem coeff_distance_sq_bound : coeffDistanceSqBound := by
  intro A d n S σ _ _ a b
  have := S.hKNonneg7
  rw [coefficientDistance, Real.sq_sqrt']
  exact max_le (coeff_gram_le_row_sum_sq S _) (by positivity)

def towerFrameEquivariance : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), renamingEquivariant S (fun P E => S.spanningFamily P E a) ∧
      renamingEquivariant S fun P E => S.frame2 P E a

theorem tower_frame_equivariance : towerFrameEquivariance := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.hDependent P hP).hEquivariant E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨_, _, hz⟩ := (S.isExact P hP).zeta
  exact hz.hEquivariant E a g hU

end ArithBounds.TowerApproximation2
