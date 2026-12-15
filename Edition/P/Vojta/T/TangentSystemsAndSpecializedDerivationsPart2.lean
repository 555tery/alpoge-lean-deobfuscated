/- Reading edition
Establishes a chain rule after specialization, uniqueness of normalized tangent vectors,
and regularity criteria for systems with separate dependent coordinates.
-/

import P.Vojta.E.EndpointWeightAndGermBasicsPart2
import P.Vojta.E.EffectiveTangentAndRadicalBoundTargets

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.ExceptionalSplitStatement
open MvPolynomial ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst)

theorem derivation_aeval_eq_sum_pderiv9 {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
    (d : Derivation ℚ L L) (x : ι → L) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

theorem val_derivation_aeval_sum {K F ι : Type} [Field K] [CharZero K] [Field F] [Fintype ι]
    [DecidableEq ι] (z : ArithmeticCore.V.RationalPoint2 K F) (D : Derivation ℚ K K) (c : ι → K) (hc : ∀ l, c l ∈ z.A)
    (hD : ∀ l, D (c l) ∈ z.A) (q : MvPolynomial ι ℤ) :
    z.val (D (aeval c q)) = ∑ l, z.val (D (c l)) * aeval (z.val ∘ c) (pderiv l q) := by
  have hp : ∀ l, aeval c (pderiv l q) ∈ z.A := fun l => (aeval_mem_and_val_aeval12 z c hc _).1
  rw [derivation_aeval_eq_sum_pderiv9, (sum_mem_and_val_sum5 z _ _ fun l _ => z.A.mul_mem (hp l) (hD l)).2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mem_and_val_mul z (hp l) (hD l), (aeval_mem_and_val_aeval12 z c hc _).2, mul_comm]

theorem eq_tangent_of_normalized_solution {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (h : IsTangentData ρ x v) (s : σ) (w : σ ⊕ ν → F) (hw : ∀ t, w (.inl t) = if s = t then 1 else 0)
    (hρ : ∀ i, ∑ l, w l * aeval x (pderiv l (ρ i)) = 0) : w = v s := by
  obtain ⟨-, hRankEq3, hWitness, hJac⟩ := h
  have hu : Matrix.mulVec (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))
      (fun j => w (.inr j) - v s (.inr j)) = 0 := by
    funext i
    have e1 := hρ i
    have e2 := hJac s i
    rw [Fintype.sum_sum_type] at e1 e2
    have hSumInl : ∑ t, w (.inl t) * aeval x (pderiv (.inl t) (ρ i)) =
        ∑ t, v s (.inl t) * aeval x (pderiv (.inl t) (ρ i)) :=
      Finset.sum_congr rfl fun t _ => by rw [hw, hWitness]
    have hSumInr : ∑ j, aeval x (pderiv (.inr j) (ρ i)) * (w (.inr j) - v s (.inr j)) =
        ∑ j, w (.inr j) * aeval x (pderiv (.inr j) (ρ i)) -
          ∑ j, v s (.inr j) * aeval x (pderiv (.inr j) (ρ i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [hSumInr]
    linear_combination e1 - e2 - hSumInl
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hRankEq3 hu
  funext l
  cases l with
  | inl t => rw [hw, hWitness]
  | inr j => exact sub_eq_zero.mp (congrFun h0 j)

def equations {π σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (i : σ ⊕ ν) :
    MvPolynomial (π ⊕ (σ ⊕ ν)) ℤ :=
  i.elim (fun _ => 0) fun l => rename Sum.inr (ρ l)

theorem subst_rename_inr2 {π ι F : Type} [CommRing F] (p : π → F) (q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr q) = map (algebraMap ℤ F) q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem regular_equations_of_tangent {π σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (h : IsTangentData ρ x v) (p : π → F) :
    IsRegularSystemAt (Finset.univ.image Sum.inl) (fun i => subst p (equations ρ i)) x := by
  obtain ⟨hz, hRankEq3, -, -⟩ := h
  have hmem : ∀ t : σ, (Sum.inl t : σ ⊕ ν) ∈ Finset.univ.image Sum.inl := fun t =>
    Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have hU : ∀ i, i ∉ Finset.univ.image (Sum.inl : σ → σ ⊕ ν) → ∃ l, i = .inr l := by
    rintro (t | l) hi
    · exact absurd (hmem t) hi
    · exact ⟨l, rfl⟩
  have he : ∀ l, subst p (equations (π := π) ρ (.inr l)) = map (algebraMap ℤ F) (ρ l) := fun l =>
    subst_rename_inr2 p (ρ l)
  refine ⟨fun i hi => ?_, fun w hw hWProp => ?_⟩
  · obtain ⟨l, rfl⟩ := hU i hi
    show aeval x (subst p (equations ρ (.inr l))) = 0
    rw [he, aeval_map_algebraMap]
    exact hz l
  · have hu : Matrix.mulVec (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))) (fun j => w (.inr j)) = 0 := by
      funext l
      have e1 := hWProp (.inr l) (by simp)
      simp only [he, pderiv_map, aeval_map_algebraMap] at e1
      rw [Fintype.sum_sum_type] at e1
      have e2 : ∑ t, w (.inl t) * aeval x (pderiv (.inl t) (ρ l)) = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [hw _ (hmem t), zero_mul]
      rw [e2, zero_add] at e1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← e1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hRankEq3 hu
    funext k
    cases k with
    | inl t => exact hw _ (hmem t)
    | inr j => exact congrFun h0 j

theorem option_coord_embedding_injective {σ ν : Type} (l : ν) :
    Function.Injective fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl := by
  rintro (_ | a) (_ | b) h <;> simp_all

theorem pderiv_dependent_eq_rename {σ ν : Type} [DecidableEq σ] [DecidableEq ν]
    (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) :
    pderiv (.inr l) (off_lines_criterion R l) = rename (fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) :=
  pderiv_rename (option_coord_embedding_injective l) none (R l)

theorem pderiv_inr_eq_zero_of_ne {σ ν : Type} [DecidableEq σ] [DecidableEq ν]
    (R : ν → MvPolynomial (Option σ) ℤ) {l k : ν} (h : k ≠ l) : pderiv (.inr k) (off_lines_criterion R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hk
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hk)
  cases o <;> simp_all

theorem tangent_of_simple_coordinate_roots {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hz : ∀ l, aeval x (off_lines_criterion R l) = 0)
    (hPderivNeZero2 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0)
    (hWitness : ∀ s t, v s (.inl t) = if s = t then 1 else 0)
    (hKernel15 : ∀ s l, ∑ k, v s k * aeval x (pderiv k (off_lines_criterion R l)) = 0) : IsTangentData (off_lines_criterion R) x v := by
  refine ⟨hz, ?_, hWitness, hKernel15⟩
  have hM : (Matrix.of fun l k => aeval x (pderiv (.inr k) (off_lines_criterion R l))) =
      Matrix.diagonal fun l => aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) := by
    ext l k
    rw [Matrix.of_apply]
    by_cases h : l = k
    · subst h
      rw [Matrix.diagonal_apply_eq, pderiv_dependent_eq_rename, aeval_rename]
    · rw [Matrix.diagonal_apply_ne _ h, pderiv_inr_eq_zero_of_ne R (Ne.symm h), map_zero]
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun l _ => hPderivNeZero2 l

end ArithmeticCore.V.AtlasAssembly.ExceptionalSplitStatement
