/- Reading edition
Develops weight bounds for products, differences, binary polynomial evaluations and
Frobenius lifts, then combines them to control products involving Witt vector relations.
-/

import P.ExplicitBounds.W.WittRelationCertificateFramework
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2.WeightFiltration
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem mem_weight_at_most_of_le4 {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤
    y) : Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem weight_at_most_mono5 {x y : ℝ} (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y := fun _ hQ =>
    mem_weight_at_most_of_le4 hQ h

theorem one_mem_weight_zero3 : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

theorem constant_mem_weight_at_most {x : ℝ} (hx : 0 ≤ x) (c : K) : (C c : CoordPolynomial K dep) ∈ weightAtMost p dep K ω x := by
  rw [← mul_one (C c : CoordPolynomial K dep), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_weight_at_most_of_le4 one_mem_weight_zero3 hx)

theorem weight_at_most_mul_le_add3 (x y : ℝ) : weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb

theorem mem_submodule_mul_of_le2 {M M' N N' : Submodule K (CoordPolynomial K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoordPolynomial K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mul_mem_submodule_mul_weight_right2 (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (hQ : Q ∈ weightAtMost p dep K ω y) : P * Q ∈ M * weightAtMost p dep K ω (x +
        y) := by
  have h1 : P * Q ∈ M * weightAtMost p dep K ω x * weightAtMost p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_submodule_mul_of_le2 le_rfl (weight_at_most_mul_le_add3 x y) h1

theorem mul_mem_submodule_mul_weight_left2 (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ weightAtMost p dep K ω x) (hQ : Q ∈ M * weightAtMost p dep K ω y) : P * Q ∈ M * weightAtMost p dep K ω (y +
        x) := by
  rw [mul_comm P Q]; exact mul_mem_submodule_mul_weight_right2 M hQ hP

theorem mul_mem_mul_submodules_mul_weight2 (A B : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ A * weightAtMost p dep K ω x) (hQ : Q ∈ B * weightAtMost p dep K ω y) : P * Q ∈ (A *
        B) * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weightAtMost p dep K ω x * (B * weightAtMost p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_submodule_mul_of_le2 le_rfl (weight_at_most_mul_le_add3 x y) h1

theorem mem_submodule_mul_weight_of_le (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P :
    CoordPolynomial K dep} (hP : P ∈ M * weightAtMost p
    dep K ω x)
    (h : x ≤ y) : P ∈ M * weightAtMost p dep K ω y :=
  mem_submodule_mul_of_le2 le_rfl (weight_at_most_mono5 h) hP

theorem mem_submodule_mul_weight_of_mem (M : Submodule K (CoordPolynomial K dep)) {x : ℝ} (hx : 0 ≤ x) {P : CoordPolynomial K dep} (hP : P
    ∈ M) :
    P ∈ M * weightAtMost p dep K ω x := by
  simpa using Submodule.mul_mem_mul hP (mem_weight_at_most_of_le4 (one_mem_weight_zero3 (p := p) (ω := ω)) hx)

theorem prod_mem_weight_at_most_sum4 {α : Type} (S : Finset α) (f : α → CoordPolynomial K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_zero3
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem
        hi))

theorem prod_weight_bound_and_mem_sup {α : Type} [DecidableEq α] (M : Submodule K (CoordPolynomial K dep)) (A : α → Submodule K
    (CoordPolynomial K dep))
    (y : α → CoordPolynomial K dep) {a b c e β : ℝ} (hSumLe18 : e + a ≤ β) (hbLe : b ≤ β) (hcLe4 : c ≤ β)
    (hA : ∀ i, A i ≤ weightAtMost p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weightAtMost p dep K ω a ⊔ M * weightAtMost p dep K ω b) (hc : ∀ i, y i ∈ weightAtMost p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weightAtMost p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weightAtMost p dep K ω (S.card * a) ⊔ M * weightAtMost p dep K ω (S.card *
        β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_weight_zero3
    · have h1 : (1 : CoordPolynomial K dep) ∈ (1 : Submodule K (CoordPolynomial K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_mem_weight_zero3 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨ihx, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => mem_weight_at_most_of_le4 (mul_mem_weightAtMost (hA j hx) (ihx hz)) (by
        push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hySum⟩ := Submodule.mem_sup.1 (hy j)
    have hx1Weight : x1 ∈ weightAtMost p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hWitness => mul_mem_weightAtMost (ihx hu) hWitness) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + y j * x2 := by rw [← hySum]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right
        ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_submodule_mul_weight_of_le _ (mul_mem_mul_submodules_mul_weight2 _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_submodule_mul_weight_of_le _ (mul_mem_submodule_mul_weight_right2 M hy2 hx1Weight)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hSumLe18 hn])
    · exact mem_submodule_mul_weight_of_le _ (mul_mem_submodule_mul_weight_left2 M (hc j) hx2) (by push_cast; nlinarith)

theorem prod_sub_prod_mem_submodule_mul_weight {α : Type} [DecidableEq α] (M : Submodule K (CoordPolynomial K dep))
    (x y : α → CoordPolynomial K dep)
    (b : ℝ) (c : α → ℝ) (S : Finset α) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hxy : ∀ i ∈ S, x i - y i ∈ M * weightAtMost p dep K ω (b + c i))
    (hx : ∀ i ∈ S, x i ∈ weightAtMost p dep K ω (c i)) (hy : ∀ i ∈ S, y i ∈ weightAtMost p dep K ω (c i)) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ∈ M * weightAtMost p dep K ω (b + ∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have hJMem : j ∈ insert j S := Finset.mem_insert_self _ _
    have ih' := ih (fun i hi => hc i (hS i hi)) (fun i hi => hxy i (hS i hi)) (fun i hi => hx i
        (hS i hi))
      (fun i hi => hy i (hS i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e1 : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e1]
    refine add_mem ?_ ?_
    · exact mem_submodule_mul_weight_of_le _ (mul_mem_submodule_mul_weight_left2 M (hx j hJMem) ih') (by linarith)
    · exact mem_submodule_mul_weight_of_le _ (mul_mem_submodule_mul_weight_right2 M (hxy j hJMem)
        (prod_mem_weight_at_most_sum4 S y c fun i hi => hy i (hS i hi))) (by linarith)

theorem pow_sub_pow_mem_submodule_mul_weight2 (M : Submodule K (CoordPolynomial K dep)) {x y : CoordPolynomial K dep}
    {b c : ℝ} (hc0 : 0 ≤ c)
    (hxy : x - y ∈ M * weightAtMost p dep K ω b) (hx : x ∈ weightAtMost p dep K ω c) (hy : y ∈ weightAtMost p dep K ω c) (n :
        ℕ) :
    x ^ n - y ^ n ∈ M * weightAtMost p dep K ω (b + n * c) := by
  have key := prod_sub_prod_mem_submodule_mul_weight M (fun _ : ℕ => x) (fun _ => y) b (fun _ => c) (Finset.range n)
    (fun _ _ => hc0) (fun _ _ => mem_submodule_mul_weight_of_le M hxy (by linarith)) (fun _ _ => hx) (fun _ _
        => hy)
  simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using key

end degrees

section forms2
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aeval_sub_aeval_mem_submodule_mul_weight2 (M : Submodule K (CoordPolynomial K dep)) (x y : Fin 2 →
    CoordPolynomial K dep) {b c : ℝ} (hc : 0
    ≤ c)
    (hxy : ∀ j, x j - y j ∈ M * weightAtMost p dep K ω b) (hx : ∀ j, x j ∈ weightAtMost p dep K ω c)
    (hy : ∀ j, y j ∈ weightAtMost p dep K ω c) (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤
        δ) :
    aeval x h - aeval y h ∈ M * weightAtMost p dep K ω (b + δ * c) := by
  classical
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have key := prod_sub_prod_mem_submodule_mul_weight M (fun j => x j ^ s j) (fun j => y j ^ s j) b (fun j => (s j : ℝ)
      * c)
    Finset.univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) hc)
    (fun j _ => pow_sub_pow_mem_submodule_mul_weight2 M hc (hxy j) (hx j) (hy j) (s j)) (fun j _ => pow_mem_weight_le (hx j) (s j))
    (fun j _ => pow_mem_weight_le (hy j) (s j))
  refine mem_submodule_mul_weight_of_le M key ?_
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem aeval_mul_of_is_homogeneous2 {S : Type} [CommRing S] [Algebra K S] {h : MvPolynomial (Fin 2)
    K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (g : S) (v : Fin 2 → S) : aeval (fun j => g * v
        j) h = g ^ δ * aeval v h := by
  classical
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hh (mem_support_iff.1 hs)
  have h2 : ∑ j, s j = δ := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [h2]
  ring

def shearSecondVariable (j : K) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - C j * X 0] h

theorem aeval_shear_second_variable {S : Type} [CommRing S] [Algebra K S] (j : K) (h : MvPolynomial (Fin 2)
    K) (v : Fin 2 → S) :
    aeval v (shearSecondVariable j h) = aeval ![v 0, v 1 - algebraMap K S j * v 0] h := by
  rw [shearSecondVariable, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i => aeval v ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
      ![v 0, v 1 - algebraMap K S j * v 0] := by
    funext i
    fin_cases i <;> simp [Algebra.smul_def]
  rw [e]

theorem shear_second_variable_ne_zero (j : K) {h : MvPolynomial (Fin 2) K} (hh : h ≠
    0) : shearSecondVariable j h ≠ 0 := by
  intro h0
  apply hh
  have e := congrArg (aeval (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)) h0
  rw [aeval_shear_second_variable, map_zero] at e
  have e2 : (![(![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0,
      (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 1 -
        algebraMap K (MvPolynomial (Fin 2) K) j * (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial
            (Fin 2) K) 0] :
        Fin 2 → MvPolynomial (Fin 2) K) = X := by
    funext i
    fin_cases i <;> simp [algebraMap_eq]
  rw [e2, aeval_X_left, AlgHom.id_apply] at e
  exact e

theorem is_homogeneous_shear_second_variable (j : K) {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous
    δ) :
    (shearSecondVariable j h).IsHomogeneous δ := by
  have hg : ∀ i, ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)
      i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · simpa using isHomogeneous_X K (0 : Fin 2)
    · have h1 : (C j * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) j).mul (isHomogeneous_X K (0 : Fin 2))
      simpa [sub_eq_add_neg] using (isHomogeneous_X K (1 : Fin 2)).add h1.neg
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) _ (fun r => isHomogeneous_C (Fin 2) r) hg
  rw [one_mul] at this
  rw [shearSecondVariable, aeval_def]
  exact this

end forms2

section replicate2
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem frobenius_lift_x_mem_weight_one3 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l : κ) :
    wittFrobeniusSubstitution p (fun _ : κ => n + 1) K (X l) ∈ weightAtMost p (fun _ : κ => n + 1) K 1 1 := by
  simpa using SevenSlotEmbedding.exactWeight_implies_upper_bound (homogeneous_lift_exactWeight (p := p) (K :=
      K) (dep := fun _ : κ => n + 1)
    (fun _ => by omega) (isHomogeneous_X K l))

theorem frobenius_lift_x_pow_mem_weight {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l :
    κ)
    (e : ℕ) : wittFrobeniusSubstitution p (fun _ : κ => n + 1) K (X l) ^ e ∈ weightAtMost p (fun _ : κ => n + 1) K 1 e := by
  simpa using pow_mem_weight_le (frobenius_lift_x_mem_weight_one3 (p := p) (K := K) n l) e

theorem ev_mem_weight_of_exact_weight (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => importedKappa10 N q t + 1} {γ :
        ℝ} (hP : P ∈ exactWeight p _ _ 1 γ) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
        (wittRowCombination p N q d t (importedKappa10 N q t + 1) i
        a) P ∈
      weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  have hz : ∀ j, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
      (PrimeCoordinates.PrimeFieldClosure p)
      (importedKappa10 N q t + 1) Finset.univ) 1 (importedKappa10 N q t) (wittRowCombination p N q d t
          (importedKappa10 N q t + 1) i a j) := by
    intro j
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun b _ => ?_
    have h1 : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p)
        (importedKappa10 N q t + 1) Finset.univ) 0 (importedKappa10 N q t)
        (WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
          fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (a b)) := fun j' _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact SevenSlotEmbedding.algebraMap_mem_weightFiltration_zero _
    have h2 := genericWitt_degreeBound (p := p) (K := PrimeCoordinates.PrimeFieldClosure p)
      (dep := fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (n := importedKappa10 N q t +
          1) Finset.univ
      (MultiIndexPresentationVariable.y b j, i) (importedKappa10 N q t)
    exact (h1.mul h2).of_eq2 (by simp)
  simpa using SevenSlotEmbedding.ev_mem_degreeSubmodule (fun _ => le_rfl) hz (SevenSlotEmbedding.exactWeight_implies_upper_bound hP)

theorem mem_weight_kappa_add_of_exact_weight (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => importedKappa10 N q t + 1} {γ :
        ℝ} (hP : P ∈ exactWeight p _ _ 1 γ) :
    energyScaledEvaluation p N q d t (importedKappa10 N q t + 1) i a P ∈
      weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (importedKappa12 N q d
              t + γ) :=
  mul_mem_weightAtMost (frobenius_lift_x_pow_mem_weight (importedKappa10 N q t) _ _) (ev_mem_weight_of_exact_weight i a hP)

end replicate2

section product
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem auxiliary_product_mem_relation_mul_weight (hd : 1 ≤ d) (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (c : Fin d → Fin N → ℝ) (h' : ℝ) {degreeParam : ℝ} (hDs : 0 ≤ degreeParam)
    (hKappaLower : (d : ℝ) * evaluationWeightBound N q d t ≤ importedKappa22 N q d t u)
    (hWeightSumLe5 : (d : ℝ) * (importedKappa12 N q d t + evaluationWeightBound N q d t) ≤ importedKappa22 N q d t u)
    (x r : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
    (hr1 : ∀ i, r i ∈ weightAtMost p _ _ 1 (evaluationWeightBound N q d t))
    (hWeightBound16 : ∀ i, r i ∈ weightAtMost p _ _ (fun x => multiIndexVariableWeight N q d t c h' x.1)
        (multiIndexStageWeightBound N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) *
              weightAtMost p _ _ 1 (evaluationWeightBound N q d t))
    (hxd : ∀ i, x i ∈ (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p _
        (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.squareInterp, i))
        ^ importedKappa12 N q d t} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) *
              weightAtMost p _ _ 1 (evaluationWeightBound N q d t))
    (hxg : ∀ i, x i ∈ weightAtMost p _ _ 1 (importedKappa12 N q d t + degreeParam)) :
    ∏ i, x i ∈ (specializedNullSpace p N q d (importedKappa5 N t) σ (importedKappa10 N q t + 1)
        (importedKappa22 N q d t u) (specializedRelations N q d t R B matrixIndex
        M M₀ shiftCoeff2 j₁ j₂)
          (multiIndexVariableWeight N q d t c h') (multiIndexStageWeightBound N q d t u h') (multiIndexExponentSequence N q d t u) 1 ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) *
        weightAtMost p _ _ 1 (d * (importedKappa12 N q d t + degreeParam + evaluationWeightBound N q d t)) := by
  classical
  have hNonneg : (0 : ℝ) ≤ importedKappa12 N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ evaluationWeightBound N q d t := Nat.cast_nonneg _
  have hDNe : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
      {wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.squareInterp, i)) ^ importedKappa12 N q d t} ≤
        weightAtMost p _ _ 1 (importedKappa12 N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact frobenius_lift_x_pow_mem_weight (importedKappa10 N q t) _ (importedKappa12 N q d t)
  have hy : ∀ i, r i ∈ Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
      {wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.squareInterp, i)) ^ importedKappa12 N q d t} *
        weightAtMost p _ _ 1 (evaluationWeightBound N q d t : ℝ) ⊔ (relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
            (importedKappa10 N q t + 1) (importedKappa22 N q d t
                u) (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t +
                    1))) * weightAtMost p _ _ 1 (evaluationWeightBound N q
                    d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (prod_weight_bound_and_mem_sup (relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
      (importedKappa10 N q t + 1) (importedKappa22 N q d t u) (wittRelationFamily p N
      q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) _ r (a :=
          (evaluationWeightBound N q d t : ℝ)) (b := (evaluationWeightBound N q
          d t : ℝ)) (c := (evaluationWeightBound N q d t : ℝ)) (e := (importedKappa12 N q d t : ℝ)) (β := (importedKappa12 N q d t : ℝ) +
              (evaluationWeightBound N q d t : ℝ)) le_rfl
    (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have hProdMem : ∏ i, r i ∈ specializedNullSpace p N q d (importedKappa5 N t) σ (importedKappa10 N q t + 1)
      (importedKappa22 N q d t u) (specializedRelations N q d t
      R B matrixIndex M M₀ shiftCoeff2 j₁ j₂)
          (multiIndexVariableWeight N q d t c h') (multiIndexStageWeightBound N q d t u h') (multiIndexExponentSequence N q d t u) 1 := by
    simp only [specializedNullSpace, null, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact mem_weight_at_most_of_le4 (prod_mem_weight_at_most_sum4 _ _ (fun _ => (evaluationWeightBound N q d t :
        ℝ)) fun i _ => hr1 i) (by
        simpa using hKappaLower)
    · refine mem_weight_at_most_of_le4 (prod_mem_weight_at_most_sum4 _ _ (fun _ =>
        multiIndexStageWeightBound N q d t u h' 0 / d) fun i _ => hWeightBound16 i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v hWitness =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (weight_at_most_mono5 hKappaLower hWitness))
        (Submodule.mul_le.2 fun u hu v hWitness =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (weight_at_most_mono5 hWeightSumLe5 hWitness))) key
  have hdiff := prod_sub_prod_mem_submodule_mul_weight (relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
      (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
      (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) x r 0 (fun _ =>
          (importedKappa12 N q d t : ℝ)
          + degreeParam + (evaluationWeightBound N q d t : ℝ)) Finset.univ (fun _ _ => by linarith)
    (fun i _ => mem_submodule_mul_weight_of_le _ (hxr i) (by linarith)) (fun i _ => mem_weight_at_most_of_le4 (hxg i) (by
        linarith))
    (fun i _ => mem_weight_at_most_of_le4 (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact mem_submodule_mul_of_le2 le_sup_right (weight_at_most_mono5 (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact mem_submodule_mul_weight_of_mem _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (Submodule.mem_sup_left hProdMem)

end product

section binary
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {d : ℕ}

theorem exists_forms_prod_mem_submodule_mul_weight {Chart : Type} (V : Submodule K (CoordPolynomial K dep)) (adm : Chart →
    Prop) (ψ : Fin d → CoordPolynomial K
    dep)
    (x : Fin d → Chart → CoordPolynomial K dep) (Good : Fin d → Set (MvPolynomial (Fin 2) K))
    (form : Fin d → MvPolynomial (Fin 2) K → CoordPolynomial K dep) {δ₀ b : ℝ}
    (h0 : ∀ ch : Fin d → Chart, (∀ i, adm (ch i)) → ∏ i, ψ i * x i (ch i) ∈ V * weightAtMost p dep K 1 δ₀)
    (hNonzero : ∃ c, adm c) (hAvoid6 : ∀ i (commonSpan : Submodule K (CoordPolynomial K dep)), (∀ c, adm c → x i c ∈ commonSpan) →
      ∃ h ∈ Good i, form i h ∈ commonSpan * weightAtMost p dep K 1 b) :
    ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i, h i ∈ Good i) ∧
      ∏ i, ψ i * form i (h i) ∈ V * weightAtMost p dep K 1 (δ₀ + d * b) := by
  classical
  have key : ∀ s : Finset (Fin d), ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i ∈ s, h i ∈ Good i) ∧
      ∀ ch : Fin d → Chart, (∀ i, adm (ch i)) →
        ∏ i, ψ i * (if i ∈ s then form i (h i) else x i (ch i)) ∈ V * weightAtMost p dep K 1 (δ₀ + s.card *
            b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, fun ch hch => by simpa using h0 ch hch⟩
    | insert j s hj ih =>
      obtain ⟨h, hg, hh⟩ := ih
      let f : (Fin d → Chart) → Fin d → CoordPolynomial K dep := fun ch i => if i ∈ s then form i (h
          i) else x i (ch i)
      let coef : (Fin d → Chart) → CoordPolynomial K dep := fun ch => ψ j * ∏ i ∈ Finset.univ.erase j, ψ i * f ch i
      have hsplit : ∀ (ch : Fin d → Chart) (z : CoordPolynomial K dep) (g : Fin d → CoordPolynomial K dep),
          (∀ i, i ≠ j → g i = f ch i) → g j = z → ∏ i, ψ i * g i = coef ch * z := by
        intro ch z g hgi hProdEq
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hProdEq]
        have e : ∏ i ∈ Finset.univ.erase j, ψ i * g i = ∏ i ∈ Finset.univ.erase j, ψ i * f ch i :=
          Finset.prod_congr rfl fun i hi => by rw [hgi i (Finset.ne_of_mem_erase hi)]
        rw [e]
        simp only [coef]
        ring
      let commonSpan : Submodule K (CoordPolynomial K dep) := ⨅ (ch : Fin d → Chart) (_ : ∀ i, adm (ch i)),
        (V * weightAtMost p dep K 1 (δ₀ + s.card * b)).comap (LinearMap.mulLeft K (coef ch))
      have hNN : ∀ c, adm c → x j c ∈ commonSpan := by
        intro c hc
        refine Submodule.mem_iInf _ |>.2 fun ch => Submodule.mem_iInf _ |>.2 fun hch => ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 := hh (Function.update ch j c) fun i => by
          by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact hch i
        rwa [hsplit ch (x j c) (fun i => if i ∈ s then form i (h i) else x i (Function.update ch j
            c i))
          (fun i hi => by simp only [f, Function.update_of_ne hi]) (by simp [hj])] at h1
      obtain ⟨newValue, hNewVal, hjm⟩ := hAvoid6 j commonSpan hNN
      refine ⟨Function.update h j newValue, fun i hi => ?_, fun ch hch => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using hNewVal
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne hij]; exact hg i hi
      · rw [hsplit ch (form j newValue) _ (fun i hi => by
            by_cases his : i ∈ s
            · simp [f, his, Function.update_of_ne hi]
            · simp [f, his, hi]) (by simp)]
        have hle : commonSpan * weightAtMost p dep K 1 b ≤
            (V * weightAtMost p dep K 1 (δ₀ + (insert j s).card * b)).comap (LinearMap.mulLeft K (coef
                ch)) := by
          refine Submodule.mul_le.2 fun n hn w hw => ?_
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          have hn' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn ch) hch
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hn'
          refine mem_submodule_mul_weight_of_le _ (mul_mem_submodule_mul_weight_right2 V hn' hw) ?_
          rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        exact hle hjm
  obtain ⟨h, hg, hh⟩ := key Finset.univ
  refine ⟨h, fun i => hg i (Finset.mem_univ i), ?_⟩
  obtain ⟨c0, hc0⟩ := hNonzero
  simpa using hh (fun _ => c0) fun _ => hc0
end binary

section pair
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aeval_mem_weight_of_total_degree_le2 (x : Fin 2 → CoordPolynomial K dep) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j,
    x j ∈ weightAtMost p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) : aeval x h ∈ weightAtMost p dep K ω (δ *
        c) := by
  classical
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le4 (prod_mem_weight_at_most_sum4 _ _ (fun j => (s j : ℝ) * c)
    fun j _ => pow_mem_weight_le (hx j) (s j)) ?_)
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem frobenius_lift_minor_mem_weight [Fintype ι] [DecidableEq ι] (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (j :
    Fin N) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y j) ∈ weightAtMost p (fun _ : ι => m + 1) K 1 ((N - 1 : ℕ) :
            ℝ) := by
  have e : wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y j) = (-1) ^ (j : ℕ) *
      (Matrix.of fun b i : Fin (N - 1) => wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X (y b (skipColumn j
          i)))).det := by
    simp only [signedMinorPoly, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
    congr 2
  rw [e]
  have h1 : ((-1) ^ (j : ℕ) : CoordPolynomial K fun _ : ι => m + 1) ∈ weightAtMost p _ K 1 0 := by
    simpa using pow_mem_weight_le (neg_mem (one_mem_weight_zero3 (p := p) (ω := (1 : ι → ℝ)) (dep := fun _ : ι => m +
        1)
      (K := K))) (j : ℕ)
  have h2 : (Matrix.of fun b i : Fin (N - 1) => wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X (y b (skipColumn j
      i)))).det ∈
      weightAtMost p _ K 1 ((N - 1 : ℕ) : ℝ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := prod_mem_weight_at_most_sum4 (p := p) (ω := 1) Finset.univ
      (fun i : Fin (N - 1) => (Matrix.of fun b i : Fin (N - 1) =>
        wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X (y b (skipColumn j i)))) (s i) i) (fun _ => 1)
      (fun i _ => frobenius_lift_x_mem_weight_one3 (p := p) (K := K) m _)
    simpa using this
  simpa using mul_mem_weightAtMost h1 h2

end pair

end ArithBounds.SubspaceTheorem2.WeightFiltration
