/- Reading edition
Develops identities for graded projections and proves that lower weight bounds on operator
polynomial coefficients behave predictably under sums, products, powers and differences.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2

open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 respectsWeights coordinatesOverSlots)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (WittMultiIndex CoordIndex CoordPolynomial dualIndexWeight indicatorWeight2)

noncomputable section
namespace ArithmeticCore.PrimeBounds.GradedOperators

section Grading
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {κ : Type} (G : respectsWeights M κ)

theorem set_proj_empty : G.prob ∅ = 0 := by simp [respectsWeights.prob]

open Classical in
theorem set_proj_mul_proj (s : Set κ) (t : κ) :
    G.prob s * G.π t = if t ∈ s then G.π t else 0 := by
  rw [← G.setProj_singleton t, G.setProj_mul_setProj]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.inter_singleton_eq_empty.2 h, set_proj_empty]

open Classical in
theorem proj_mul_proj2 (t' t : κ) : G.π t' * G.π t = if t' = t then G.π t else 0 := by
  split_ifs with h
  · rw [h, G.idem]
  · exact G.trace_zero_on_real_span _ _ h

theorem sum_support_proj_eq_one : ∑ u ∈ G.π.support, G.π u = 1 := G.total

theorem set_proj_finset_eq_sum (s : Finset κ) : G.prob ↑s = ∑ u ∈ s, G.π u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [set_proj_empty]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, G.setProj_union_of_disjoint (by simpa using ha), G.setProj_singleton, ih,
      Finset.sum_insert ha]

theorem block_mul_eq_sum2 (x y : M.toSubmoduleModel.endomorphismAlgebra) (t t'' : κ) : G.π t'' * (x * y) * G.π t =
    ∑ u ∈ G.π.support, G.π t'' * x * G.π u * (G.π u * y * G.π t) := by
  calc G.π t'' * (x * y) * G.π t = G.π t'' * (x * (∑ u ∈ G.π.support, G.π u) * y) * G.π t := by
        rw [sum_support_proj_eq_one, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc G.π t'' * (x * G.π u * y) * G.π t = G.π t'' * x * (G.π u * G.π u) * y * G.π t := by
              rw [G.idem]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]

theorem mul_proj_eq_zero_of_blocks_zero {x : M.toSubmoduleModel.endomorphismAlgebra} {t : κ} (h : ∀ t', G.π t' * x * G.π t = 0) :
    x * G.π t = 0 := by
  calc x * G.π t = (∑ u ∈ G.π.support, G.π u) * x * G.π t := by rw [sum_support_proj_eq_one, one_mul]
    _ = 0 := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_eq_zero fun u _ => h u

theorem eq_zero_of_blocks_zero {x : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ t t', G.π t' * x * G.π t = 0) :
    x = 0 := by
  calc x = x * ∑ u ∈ G.π.support, G.π u := by rw [sum_support_proj_eq_one, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun u _ => mul_proj_eq_zero_of_blocks_zero G (h u)

theorem mem_sub_iff_set_proj_fixed {s : Set κ} {x : Unit → M.toSubmoduleModel.W} :
    x ∈ (G.sub2 s).1 ↔ ∀ i, (G.prob s).1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  have e := congrArg (fun f : M.toSubmoduleModel.endomorphismAlgebra => f.1 (y i)) (G.setProj_mul_setProj s s)
  simpa [Set.inter_self] using e

def ConjugationLimitExt [Add κ] (f : M.toSubmoduleModel.endomorphismAlgebra) (δ : κ) : Prop := ∀ t, f * G.π t = G.π (t + δ) * f

theorem set_proj_mul_of_shift [Add κ] {f : M.toSubmoduleModel.endomorphismAlgebra} {δ : κ} (hf : ConjugationLimitExt G f δ)
    (s : Set κ) : G.prob s * f = f * G.prob {t | t + δ ∈ s} := by
  classical
  calc G.prob s * f = ∑ u ∈ G.π.support, G.prob s * (f * G.π u) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_support_proj_eq_one, mul_one]
    _ = ∑ u ∈ G.π.support, f * (if u + δ ∈ s then G.π u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf u, ← mul_assoc, set_proj_mul_proj]
        split_ifs
        · exact (hf u).symm
        · simp
    _ = f * G.prob {t | t + δ ∈ s} := by
        rw [← Finset.mul_sum]; simp [respectsWeights.prob, Finsupp.sum]

theorem commute_set_proj_of_shift_invariant [Add κ] {f : M.toSubmoduleModel.endomorphismAlgebra} {δ : κ} (hf : ConjugationLimitExt G f δ)
    {s : Set κ} (hs : ∀ t, t + δ ∈ s ↔ t ∈ s) : Commute f (G.prob s) := by
  rw [Commute, SemiconjBy, set_proj_mul_of_shift G hf, show {t | t + δ ∈ s} = s from Set.ext hs]

theorem ConjugationLimitExt.mul [AddSemigroup κ] {f g : M.toSubmoduleModel.endomorphismAlgebra} {δ δ' : κ} (hf : ConjugationLimitExt G f δ)
    (hg : ConjugationLimitExt G g δ') : ConjugationLimitExt G (f * g) (δ' + δ) := fun t => by
  rw [mul_assoc, hg t, ← mul_assoc, hf, mul_assoc, add_assoc]

theorem ConjugationLimitExt.pow [AddMonoid κ] {f : M.toSubmoduleModel.endomorphismAlgebra} {δ : κ} (hf : ConjugationLimitExt G f δ) (n : ℕ) :
    ConjugationLimitExt G (f ^ n) (n • δ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul G hf

theorem mem_bot_iff_eq_zero {x : Unit → M.toSubmoduleModel.W} : x ∈ (⊥ : M.Sub Unit).1 ↔ x = 0 := by
  rw [Sub.val_bot2, Submodule.mem_bot]

theorem mul_apply3 (f g : M.toSubmoduleModel.endomorphismAlgebra) (w : M.toSubmoduleModel.W) : (f * g).1 w = f.1 (g.1 w) := rfl
end Grading

section HasWeightLowerBound
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} {dep : ι → ℕ} (G : respectsWeights M (CoordIndex dep → ℕ))
  {V : Type} [AddCommGroup V] [PartialOrder V] (wt : CoordIndex dep → V)

def HasWeightLowerBound (c c' : (CoordIndex dep → ℕ) → V) (F : AddMonoidAlgebra M.toSubmoduleModel.endomorphismAlgebra (WittMultiIndex dep))
    (w : V) : Prop :=
  ∀ a t t', G.π t' * F.coeff a * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt a + c' t'

variable {G wt} {c c' c'' : (CoordIndex dep → ℕ) → V} {F F' : AddMonoidAlgebra M.toSubmoduleModel.endomorphismAlgebra (WittMultiIndex dep)}
  {w w' : V}

theorem HasWeightLowerBound.mono [IsOrderedAddMonoid V] (h : HasWeightLowerBound G wt c c' F w) (hw : w' ≤ w) :
    HasWeightLowerBound G wt c c' F w' :=
  fun a t t' hNonzero => (add_le_add_right hw _).trans (h a t t' hNonzero)

theorem weight_lower_bound_zero : HasWeightLowerBound G wt c c' 0 w := fun a t t' hNonzero => by simp at hNonzero

theorem HasWeightLowerBound.add (h : HasWeightLowerBound G wt c c' F w) (h' : HasWeightLowerBound G wt c c' F' w) :
    HasWeightLowerBound G wt c c' (F + F') w := by
  intro a t t' hNonzero
  by_contra hlt
  apply hNonzero
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), add_zero]

theorem HasWeightLowerBound.sub2 (h : HasWeightLowerBound G wt c c' F w) (h' : HasWeightLowerBound G wt c c' F' w) :
    HasWeightLowerBound G wt c c' (F - F') w := by
  intro a t t' hNonzero
  by_contra hlt
  apply hNonzero
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, sub_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), sub_zero]

theorem weight_lower_bound_sum {κ : Type} (s : Finset κ)
    {F : κ → AddMonoidAlgebra M.toSubmoduleModel.endomorphismAlgebra (WittMultiIndex dep)} (h : ∀ k ∈ s, HasWeightLowerBound G wt c c' (F k) w) :
    HasWeightLowerBound G wt c c' (∑ k ∈ s, F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weight_lower_bound_zero : HasWeightLowerBound G wt c c' 0 w)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem weight_lower_bound_single {m : WittMultiIndex dep} {f : M.toSubmoduleModel.endomorphismAlgebra}
    (h : ∀ t t', G.π t' * f * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt m + c' t') :
    HasWeightLowerBound G wt c c' (AddMonoidAlgebra.single m f) w := by
  classical
  intro a t t' hNonzero
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hNonzero
  split_ifs at hNonzero with ha
  · subst ha; exact h t t' hNonzero
  · simp at hNonzero

theorem HasWeightLowerBound.mul [IsOrderedAddMonoid V] (h' : HasWeightLowerBound G wt c' c'' F' w')
    (h : HasWeightLowerBound G wt c c' F w) : HasWeightLowerBound G wt c c'' (F' * F) (w + w') := by
  classical
  intro a t t'' hNonzero
  by_contra hlt
  apply hNonzero
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
  split_ifs with ha
  · rw [block_mul_eq_sum2]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    have h₁ := h' a₁ u t'' (left_ne_zero_of_mul hu)
    have h₂ := h a₂ t u (right_ne_zero_of_mul hu)
    apply hlt
    rw [← ha, map_add]
    calc c t + (w + w') = c t + w + w' := (add_assoc _ _ _).symm
      _ ≤ Finsupp.weight wt a₂ + c' u + w' := by gcongr
      _ = Finsupp.weight wt a₂ + (c' u + w') := add_assoc _ _ _
      _ ≤ Finsupp.weight wt a₂ + (Finsupp.weight wt a₁ + c'' t'') := by gcongr
      _ = Finsupp.weight wt a₁ + Finsupp.weight wt a₂ + c'' t'' := by abel
  · simp

theorem weight_lower_bound_one (hc : ∀ t, c t ≤ c' t) : HasWeightLowerBound G wt c c' 1 0 := by
  rw [AddMonoidAlgebra.one_def]
  refine weight_lower_bound_single fun t t' hNonzero => ?_
  rw [mul_one, proj_mul_proj2] at hNonzero
  split_ifs at hNonzero with ht
  · subst ht; simpa using hc t'
  · exact absurd rfl hNonzero

theorem HasWeightLowerBound.pow [IsOrderedAddMonoid V] (h : HasWeightLowerBound G wt c c F w) (n : ℕ) :
    HasWeightLowerBound G wt c c (F ^ n) (n • w) := by
  induction n with
  | zero => simpa using (weight_lower_bound_one fun _ => le_rfl : HasWeightLowerBound G wt c c 1 0)
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul h

theorem HasWeightLowerBound.pow_sub_pow3 [IsOrderedAddMonoid V]
    {A B : AddMonoidAlgebra M.toSubmoduleModel.endomorphismAlgebra (WittMultiIndex dep)} {x : V} (hA : HasWeightLowerBound G wt c c A x)
    (hB : HasWeightLowerBound G wt c c B x) (hAB : HasWeightLowerBound G wt c c (A - B) (x + x)) (v : ℕ) :
    HasWeightLowerBound G wt c c (A ^ v - B ^ v) ((v + 1) • x) := by
  induction v with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact weight_lower_bound_zero
  | succ v ih =>
    have e : A ^ (v + 1) - B ^ (v + 1) = A * (A ^ v - B ^ v) + (A - B) * B ^ v := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    refine ((hA.mul ih).mono (le_of_eq ?_)).add (((hAB.mul (hB.pow v))).mono (le_of_eq ?_))
    · rw [succ_nsmul _ (v + 1)]
    · simp only [add_smul, one_smul, add_assoc]

theorem weight_lower_bound_of_shift {f : M.toSubmoduleModel.endomorphismAlgebra} {δ : CoordIndex dep → ℕ} (hf : ConjugationLimitExt G f δ)
    (h : ∀ t, c t + w ≤ c' (t + δ)) : HasWeightLowerBound G wt c c' (AddMonoidAlgebra.single 0 f) w := by
  refine weight_lower_bound_single fun t t' hNonzero => ?_
  rw [mul_assoc, hf t, ← mul_assoc, proj_mul_proj2] at hNonzero
  split_ifs at hNonzero with ht
  · subst ht; simpa using h t
  · simp at hNonzero

theorem weight_lower_bound_set_proj {s : Set (CoordIndex dep → ℕ)} (h : ∀ t ∈ s, c t + w ≤ c' t) :
    HasWeightLowerBound G wt c c' (AddMonoidAlgebra.single 0 (G.prob s)) w := by
  refine weight_lower_bound_single fun t t' hNonzero => ?_
  rw [mul_assoc, set_proj_mul_proj] at hNonzero
  split_ifs at hNonzero with hs
  · rw [proj_mul_proj2] at hNonzero
    split_ifs at hNonzero with ht
    · subst ht; simpa using h _ hs
    · simp at hNonzero
  · simp at hNonzero

theorem weight_lower_bound_variable [IsOrderedAddMonoid V] (β : CoordIndex dep) :
    HasWeightLowerBound G wt c c (AddMonoidAlgebra.single (Finsupp.single β 1) 1) (wt β) := by
  refine weight_lower_bound_single fun t t' hNonzero => ?_
  rw [mul_one, proj_mul_proj2] at hNonzero
  split_ifs at hNonzero with ht
  · subst ht
    rw [Finsupp.weight_single, one_smul, add_comm]
  · simp at hNonzero

theorem weight_lower_bound_of_nonneg [IsOrderedAddMonoid V] (hw : ∀ a : WittMultiIndex dep, 0 ≤ Finsupp.weight wt a)
    (hc : ∀ t, 0 ≤ c' t) (F : AddMonoidAlgebra M.toSubmoduleModel.endomorphismAlgebra (WittMultiIndex dep)) :
    HasWeightLowerBound G wt (fun _ => 0) c' F 0 :=
  fun a _ t' _ => by simpa using add_nonneg (hw a) (hc t')
end HasWeightLowerBound

section Weight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {V : Type} [AddCommGroup V] (wt : CoordIndex dep → V)

def remainingWeight (S : Finset (CoordIndex dep)) (t : CoordIndex dep → ℕ) : V := ∑ β ∈ Sᶜ, t β • wt β

theorem remaining_weight_univ (t : CoordIndex dep → ℕ) : remainingWeight wt Finset.univ t = 0 := by
  simp [remainingWeight]

theorem remaining_weight_add_single_of_mem {S : Finset (CoordIndex dep)} {β : CoordIndex dep} (hβ : β ∈ S) (n : ℕ)
    (t : CoordIndex dep → ℕ) : remainingWeight wt S (t + Pi.single β n) = remainingWeight wt S t := by
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have : γ ≠ β := fun e => (Finset.mem_compl.1 hγ) (e ▸ hβ)
  simp [this]

theorem remaining_weight_insert {S : Finset (CoordIndex dep)} {β : CoordIndex dep} (hβ : β ∉ S)
    (t : CoordIndex dep → ℕ) : remainingWeight wt (insert β S) t = remainingWeight wt S t - t β • wt β := by
  rw [remainingWeight, remainingWeight, Finset.compl_insert, Finset.sum_erase_eq_sub (Finset.mem_compl.2 hβ)]

theorem remaining_weight_add_finsupp {S : Finset (CoordIndex dep)} (s : WittMultiIndex dep)
    (hs : ∀ γ ∈ s.support, γ ∉ S) (t : CoordIndex dep → ℕ) :
    remainingWeight wt S (t + s) = remainingWeight wt S t + Finsupp.weight wt s := by
  rw [Finsupp.weight_eq_sum, remainingWeight, remainingWeight]
  rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun γ _ hγ => ?_]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_smul]
  · have : γ ∉ s.support := fun h => hs γ h (by simpa using hγ)
    simp [Finsupp.notMem_support_iff.1 this]
end Weight

end ArithmeticCore.PrimeBounds.GradedOperators
