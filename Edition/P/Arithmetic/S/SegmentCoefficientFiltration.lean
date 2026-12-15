/- Reading edition
Extends the evaluated Witt filtration coefficientwise to polynomials and uses weighted
homogeneous evaluation to bound coefficients of affine Witt segments.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework
import P.Arithmetic.U.UniversalWittRootCoordinates

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace SegmentCoefficientFiltrationBound

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem eval_space_monotone {r r' : ℝ} (h : r ≤ r') : evalSpace p K n w r ≤ evalSpace p K n w r' :=
  Submodule.map_mono fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem one_mem_degree_zero : (1 : S) ∈ evalSpace p K n w 0 := by
  have h := pow_mem_weight_le (Submodule.zero_mem (weightAtMost p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem mul_mem_filtration {r r' : ℝ} {y z : S} (hy : y ∈ evalSpace p K n w r) (hz : z ∈ evalSpace p K n w r') :
    y * z ∈ evalSpace p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_weightAtMost hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def coefficientFiltration2 (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ evalSpace p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem coefficientFiltration_mono {r r' : ℝ} (h : r ≤ r') : coefficientFiltration2 p K n w σ r ≤ coefficientFiltration2 p K n w σ r' :=
  fun _ hg I => eval_space_monotone h (hg I)

theorem one_mem_coefficientFiltration : (1 : MvPolynomial σ S) ∈ coefficientFiltration2 p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact one_mem_degree_zero
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem constant_mem_coefficientFiltration {r : ℝ} {s : S} (hs : s ∈ evalSpace p K n w r) : (C s : MvPolynomial σ S) ∈ coefficientFiltration2 p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem variable_mem_coefficientFiltration (v : σ) : (X v : MvPolynomial σ S) ∈ coefficientFiltration2 p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact one_mem_degree_zero
  · exact Submodule.zero_mem _

theorem mul_mem_coefficientFiltration {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ coefficientFiltration2 p K n w σ r)
    (hh : h ∈ coefficientFiltration2 p K n w σ r') : g * h ∈ coefficientFiltration2 p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mul_mem_filtration (hg x.1) (hh x.2)

theorem pow_mem_coefficientFiltration {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ coefficientFiltration2 p K n w σ r) (k : ℕ) :
    g ^ k ∈ coefficientFiltration2 p K n w σ (k * r) := by
  induction k with
  | zero => simpa using one_mem_coefficientFiltration
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_coefficientFiltration ih hg

theorem prod_mem_coefficientFiltration {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ coefficientFiltration2 p K n w σ (r i)) : ∏ i ∈ s, g i ∈ coefficientFiltration2 p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_coefficientFiltration
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_coefficientFiltration (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem weighted_aeval_mem_coeff_filtration {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S) (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D) (hf : ∀ v ∈ F.vars, f v ∈ coefficientFiltration2 p K n w σ (wt v * t)) :
    aeval f F ∈ coefficientFiltration2 p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have hProdMem10 := prod_mem_coefficientFiltration a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => pow_mem_coefficientFiltration (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine coefficientFiltration_mono (le_of_eq ?_) hProdMem10
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def OrderedLevels (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ coefficientFiltration2 p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem OrderedLevels.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : OrderedLevels p K n w σ N c t A)
    (hB : OrderedLevels p K n w σ N c t B) : OrderedLevels p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine weighted_aeval_mem_coeff_filtration _ _ _ t (ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.is_weighted_homogeneous_witt_add p c j) ?_
  rintro ⟨b, i⟩ hWitness
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittAdd_vars p j hWitness)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.wittPairWeight] using hA i hi
  · simpa [ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.wittPairWeight] using hB i hi

theorem OrderedLevels.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : OrderedLevels p K n w σ N c t A)
    (hB : OrderedLevels p K n w σ N 0 t B) : OrderedLevels p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.witt_mul_weighted_homogeneous p c 0 j
  rw [add_zero] at h
  refine weighted_aeval_mem_coeff_filtration _ _ _ t h ?_
  rintro ⟨b, i⟩ hWitness
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittMul_vars p j hWitness)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.wittPairWeight] using hA i hi
  · simpa [ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.wittPairWeight] using hB i hi

theorem OrderedLevels.sum2 {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι) (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, OrderedLevels p K n w σ N c t (A i)) : OrderedLevels p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end SegmentCoefficientFiltrationBound

open SegmentCoefficientFiltrationBound in
theorem segment_coefficient_filtration_bound : SegmentCoefficientFiltrationBound := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have hMapEq12 : ∀ (a : WittVector p S) (c' : ℕ), WittWeightBound p K (m + 1) w c' a →
      OrderedLevels p K (m + 1) w (CoordIndex fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact constant_mem_coefficientFiltration (ha j hj)
  have huni : ∀ k, OrderedLevels p K (m + 1) w (CoordIndex fun _ : κ => m + 1) (m + 1) 0 t (wittVariables p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using variable_mem_coefficientFiltration (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, OrderedLevels p K (m + 1) w (CoordIndex fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * wittVariables p (fun _ : κ => m + 1) S k) := fun l =>
    (hMapEq12 _ _ (hx l)).add (OrderedLevels.sum2 _ _ fun k _ => (hMapEq12 _ _ (hν l k)).mul (huni k))
  suffices h : segmentPoint p m x ν Q ∈ coefficientFiltration2 p K (m + 1) w (CoordIndex fun _ : κ => m + 1) ((c * d : ℕ) : ℝ) from h I
  unfold segmentPoint ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have hProdMem10 := prod_mem_coefficientFiltration a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => pow_mem_coefficientFiltration (hX v.1.1 v.1.2 v.2) (a v)
  refine coefficientFiltration_mono ?_ hProdMem10
  have hdeg := mem_weightAtMost_iff.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * indexWeight p 1 a := by
        rw [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [coordWeight, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end ArithmeticCore.FixedDegree2
