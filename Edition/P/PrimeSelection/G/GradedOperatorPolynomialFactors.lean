/- Reading edition
Constructs corrected and plain operator polynomial factors, establishes their commutation
and projection formulas, and derives weight bounds for their ordered products.
-/

import P.PrimeSelection.G.GradedProjectionWeightCalculusPart2

open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 respectsWeights coordinatesOverSlots)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (WittMultiIndex CoordIndex CoordPolynomial dualIndexWeight indicatorWeight2)

noncomputable section
namespace ArithmeticCore.PrimeBounds.GradedOperators

section Reduction2
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : GradedWittAction p dep) (h : ℕ)

abbrev OperatorPolynomial : Type := AddMonoidAlgebra Z.N.toSubmoduleModel.endomorphismAlgebra (WittMultiIndex dep)

abbrev constantEmbedding : Z.N.toSubmoduleModel.endomorphismAlgebra →+* OperatorPolynomial Z := AddMonoidAlgebra.singleZeroRingHom

theorem constant_embedding_eq_single (f : Z.N.toSubmoduleModel.endomorphismAlgebra) :
    constantEmbedding Z f = AddMonoidAlgebra.single 0 f := rfl

def operatorVariable (β : CoordIndex dep) : OperatorPolynomial Z := AddMonoidAlgebra.single (Finsupp.single β 1) 1

def remainderOperator (β : CoordIndex dep) : Z.N.toSubmoduleModel.endomorphismAlgebra := ∑ s ∈ (Z.r β).support, Z.r β s

def slice (β : CoordIndex dep) (v : ℕ) : Z.N.toSubmoduleModel.endomorphismAlgebra := Z.G.prob {t | t β = v}

def exponentCutoff (p h : ℕ) (β : CoordIndex dep) : ℕ := p ^ β.1.2 * h

def correctedFactor (β : CoordIndex dep) : OperatorPolynomial Z :=
  ∑ v ∈ Finset.range (exponentCutoff p h β + 1), (operatorVariable Z β - constantEmbedding Z (remainderOperator Z β)) ^ v *
    constantEmbedding Z (Z.ν β ^ (exponentCutoff p h β - v) * slice Z β v)

def plainFactor (β : CoordIndex dep) : OperatorPolynomial Z :=
  ∑ v ∈ Finset.range (exponentCutoff p h β + 1), operatorVariable Z β ^ v *
    constantEmbedding Z (Z.ν β ^ (exponentCutoff p h β - v) * slice Z β v)

def reverseProduct (F : CoordIndex dep → OperatorPolynomial Z) : List (CoordIndex dep) → OperatorPolynomial Z
  | [] => 1
  | β :: l => reverseProduct F l * F β

theorem generator_eq_nu_add_remainder (β : CoordIndex dep) : Z.ϱ (MvPolynomial.X β) = Z.ν β + remainderOperator Z β := by
  rw [Z.generator β, remainderOperator, Finsupp.sum]

theorem level_lt_of_mem_remainder_support {β : CoordIndex dep} {s : WittMultiIndex dep} (hs : s ∈ (Z.r β).support) {γ : CoordIndex dep}
    (hγ : γ ∈ s.support) : β.1.2 < γ.1.2 :=
  ((Z.hChain3 β s hs).1 γ hγ).2

theorem remainder_exponent_zero_of_level_le {β j : CoordIndex dep} (hj : j.1.2 ≤ β.1.2) {s : WittMultiIndex dep}
    (hs : s ∈ (Z.r β).support) : s j = 0 :=
  Finsupp.notMem_support_iff.1 fun hjs => absurd hj (not_le.2 (level_lt_of_mem_remainder_support Z hs hjs))

theorem nu_pow_shifts_grade (β : CoordIndex dep) (n : ℕ) : ConjugationLimitExt Z.G (Z.ν β ^ n) (Pi.single β n) := by
  have e : n • (Pi.single β 1 : CoordIndex dep → ℕ) = Pi.single β n := by
    ext γ; by_cases hγ : γ = β <;> simp [hγ]
  simpa [e] using ConjugationLimitExt.pow Z.G (Z.exists_uniform_gram_eq β) n

theorem nu_pow_commute_slice {j k : CoordIndex dep} (hjk : j ≠ k) (n v : ℕ) :
    Commute (Z.ν k ^ n) (slice Z j v) :=
  commute_set_proj_of_shift_invariant Z.G (nu_pow_shifts_grade Z k n) fun t => by simp [hjk]

theorem remainder_term_commute_slice (k : CoordIndex dep) {s : WittMultiIndex dep} {j : CoordIndex dep} (hsj : s j = 0) (v : ℕ) :
    Commute (Z.r k s) (slice Z j v) :=
  commute_set_proj_of_shift_invariant Z.G (Z.hCommute k s) fun t => by simp [hsj]

theorem remainder_commute_slice {k j : CoordIndex dep} (hj : j.1.2 ≤ k.1.2) (v : ℕ) :
    Commute (remainderOperator Z k) (slice Z j v) :=
  Commute.sum_left _ _ _ fun _ hs => remainder_term_commute_slice Z k (remainder_exponent_zero_of_level_le Z hj hs) v

theorem remainder_commute_nu_pow (k j : CoordIndex dep) (n : ℕ) : Commute (remainderOperator Z k) (Z.ν j ^ n) :=
  Commute.sum_left _ _ _ fun s _ => ((Z.commute j k 0 s).2.1.symm).pow_right n

theorem remainder_commute_remainder (k j : CoordIndex dep) : Commute (remainderOperator Z k) (remainderOperator Z j) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun s' _ => (Z.commute k j s s').2.2

theorem operator_variable_commute (β : CoordIndex dep) (F : OperatorPolynomial Z) : Commute (operatorVariable Z β) F :=
  AddMonoidAlgebra.single_commute (fun _ => AddCommute.all _ _) (fun _ => Commute.one_left _) F

theorem corrected_factor_commute_generator {j k : CoordIndex dep} (hjk : j ≠ k) (hj : j.1.2 ≤ k.1.2) :
    Commute (correctedFactor Z h j) (constantEmbedding Z (Z.ϱ (MvPolynomial.X k))) := by
  rw [generator_eq_nu_add_remainder]
  refine Commute.sum_left _ _ _ fun v _ => Commute.mul_left ?_ ((Commute.mul_left ?_ ?_).map _)
  · refine Commute.pow_left (Commute.sub_left (operator_variable_commute Z j _) (Commute.map ?_ _)) v
    exact Commute.add_right (by simpa using remainder_commute_nu_pow Z j k 1) (remainder_commute_remainder Z j k)
  · exact Commute.add_right ((Z.commute j k 0 0).1.pow_left _) (remainder_commute_nu_pow Z k j _).symm
  · exact Commute.add_right (by simpa using (nu_pow_commute_slice Z hjk 1 v).symm)
      (remainder_commute_slice Z hj v).symm

theorem slice_mul_nu (β : CoordIndex dep) (v : ℕ) :
    slice Z β v * Z.ν β = Z.ν β * Z.G.prob {t | t β + 1 = v} := by
  rw [slice, set_proj_mul_of_shift Z.G (Z.exists_uniform_gram_eq β)]
  congr 2
  ext t; simp

theorem corrected_factor_mul_generator (β : CoordIndex dep) :
    correctedFactor Z h β * constantEmbedding Z (Z.ϱ (MvPolynomial.X β)) = operatorVariable Z β * correctedFactor Z h β -
      (operatorVariable Z β - constantEmbedding Z (remainderOperator Z β)) ^ (exponentCutoff p h β + 1) *
        constantEmbedding Z (slice Z β (exponentCutoff p h β)) := by
  set A := operatorVariable Z β - constantEmbedding Z (remainderOperator Z β) with hA
  set T := exponentCutoff p h β
  have hCommute13 : Commute (constantEmbedding Z (remainderOperator Z β)) (correctedFactor Z h β) := by
    refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ((Commute.mul_right ?_ ?_).map _)
    · exact Commute.pow_right (Commute.sub_right (operator_variable_commute Z β _).symm (Commute.refl _)) v
    · exact remainder_commute_nu_pow Z β β _
    · exact remainder_commute_slice Z le_rfl v
  have hMulEq : correctedFactor Z h β * constantEmbedding Z (Z.ν β) =
      A * correctedFactor Z h β - A ^ (T + 1) * constantEmbedding Z (slice Z β T) := by
    simp only [correctedFactor, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : A ^ 0 * constantEmbedding Z (Z.ν β ^ (T - 0) * slice Z β 0) * constantEmbedding Z (Z.ν β) = 0 := by
      rw [mul_assoc, ← map_mul, mul_assoc, slice_mul_nu]
      simp [set_proj_empty]
    have hT : A * (A ^ T * constantEmbedding Z (Z.ν β ^ (T - T) * slice Z β T)) =
        A ^ (T + 1) * constantEmbedding Z (slice Z β T) := by
      rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    rw [h0, add_zero, hT, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun u hu => ?_
    have e : T - (u + 1) + 1 = T - u := by have := Finset.mem_range.1 hu; omega
    calc A ^ (u + 1) * constantEmbedding Z (Z.ν β ^ (T - (u + 1)) * slice Z β (u + 1)) *
          constantEmbedding Z (Z.ν β)
        = A ^ (u + 1) * constantEmbedding Z (Z.ν β ^ (T - (u + 1)) * (slice Z β (u + 1) * Z.ν β)) := by
          rw [mul_assoc, ← map_mul, mul_assoc]
      _ = A ^ (u + 1) * constantEmbedding Z (Z.ν β ^ (T - u) * slice Z β u) := by
          rw [slice_mul_nu, ← mul_assoc, ← pow_succ, e, slice]
          simp
      _ = A * (A ^ u * constantEmbedding Z (Z.ν β ^ (T - u) * slice Z β u)) := by
          rw [pow_succ', mul_assoc]
  rw [generator_eq_nu_add_remainder, map_add, mul_add, hMulEq, ← hCommute13.eq, hA]
  noncomm_ring

theorem reverse_product_append (F : CoordIndex dep → OperatorPolynomial Z) (l₁ l₂ : List (CoordIndex dep)) :
    reverseProduct Z F (l₁ ++ l₂) = reverseProduct Z F l₂ * reverseProduct Z F l₁ := by
  induction l₁ with
  | nil => simp [reverseProduct]
  | cons β l ih => simp [reverseProduct, ih, mul_assoc]

theorem reverse_product_commute (F : CoordIndex dep → OperatorPolynomial Z) (x : OperatorPolynomial Z) (l : List (CoordIndex dep))
    (hl : ∀ j ∈ l, Commute (F j) x) : Commute (reverseProduct Z F l) x := by
  induction l with
  | nil => exact Commute.one_left x
  | cons β l ih => exact (ih fun j hj => hl j (by simp [hj])).mul_left (hl β (by simp))

def nuProduct (l : List (CoordIndex dep)) (x : CoordIndex dep → ℕ) : Z.N.toSubmoduleModel.endomorphismAlgebra :=
  (l.map fun β => Z.ν β ^ x β).prod

def listMultiIndex (l : List (CoordIndex dep)) (x : CoordIndex dep → ℕ) : WittMultiIndex dep :=
  (l.map fun β => Finsupp.single β (x β)).sum

theorem nu_pow_commute_nu_pow (β γ : CoordIndex dep) (m n : ℕ) : Commute (Z.ν β ^ m) (Z.ν γ ^ n) :=
  ((Z.commute β γ 0 0).1.pow_left m).pow_right n

theorem nu_product_add (l : List (CoordIndex dep)) (x y : CoordIndex dep → ℕ) :
    nuProduct Z l (x + y) = nuProduct Z l x * nuProduct Z l y := by
  induction l with
  | nil => simp [nuProduct]
  | cons β l ih =>
    simp only [nuProduct, List.map_cons, List.prod_cons] at ih ⊢
    have hc : Commute (Z.ν β ^ y β) (l.map fun γ => Z.ν γ ^ x γ).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hg
        exact nu_pow_commute_nu_pow Z β γ _ _
    rw [ih, Pi.add_apply, pow_add, mul_assoc, ← mul_assoc (Z.ν β ^ y β), hc.eq]
    simp only [mul_assoc]

theorem nu_product_perm {l₁ l₂ : List (CoordIndex dep)} (hl : l₁.Perm l₂) (x : CoordIndex dep → ℕ) :
    nuProduct Z l₁ x = nuProduct Z l₂ x :=
  (hl.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun β γ =>
    nu_pow_commute_nu_pow Z β γ _ _))

theorem nu_product_shifts_grade (l : List (CoordIndex dep)) (x : CoordIndex dep → ℕ) :
    ∃ δ, ConjugationLimitExt Z.G (nuProduct Z l x) δ := by
  induction l with
  | nil => exact ⟨0, fun t => by simp [nuProduct]⟩
  | cons β l ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ + Pi.single β (x β), show ConjugationLimitExt Z.G (Z.ν β ^ x β * nuProduct Z l x) _ from
      (nu_pow_shifts_grade Z β (x β)).mul Z.G hδ⟩

theorem single_nu_pow_commute_plain_factor {β γ : CoordIndex dep} (hBetaNeGamma : β ≠ γ) (m : WittMultiIndex dep) (k : ℕ) :
    Commute (AddMonoidAlgebra.single m (Z.ν β ^ k)) (plainFactor Z h γ) := by
  refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ?_
  · exact ((operator_variable_commute Z γ _).symm).pow_right v
  · rw [constant_embedding_eq_single]
    exact AddMonoidAlgebra.single_commute_single (AddCommute.all _ _)
      ((nu_pow_commute_nu_pow Z β γ _ _).mul_right (nu_pow_commute_slice Z hBetaNeGamma.symm k v))

theorem plain_factor_mul_proj (β : CoordIndex dep) (u : CoordIndex dep → ℕ) :
    plainFactor Z h β * constantEmbedding Z (Z.G.π u) = if u β ≤ exponentCutoff p h β then
      AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (exponentCutoff p h β - u β)) *
        constantEmbedding Z (Z.G.π u) else 0 := by
  classical
  have hTerm : ∀ v, operatorVariable Z β ^ v * constantEmbedding Z (Z.ν β ^ (exponentCutoff p h β - v) * slice Z β v) *
      constantEmbedding Z (Z.G.π u) = if u β = v then AddMonoidAlgebra.single (Finsupp.single β (u β))
        (Z.ν β ^ (exponentCutoff p h β - u β)) * constantEmbedding Z (Z.G.π u) else 0 := by
    intro v
    rw [mul_assoc, ← map_mul, mul_assoc, slice, set_proj_mul_proj]
    by_cases hWitness : u β = v
    · subst hWitness
      simp only [Set.mem_ofPred_eq, ite_true, operatorVariable, AddMonoidAlgebra.single_pow, one_pow,
        constant_embedding_eq_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      simp
    · simp [hWitness]
  rw [plainFactor, Finset.sum_mul]
  simp only [hTerm]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem plain_product_mul_proj (u : CoordIndex dep → ℕ) (l : List (CoordIndex dep)) (hl : l.Nodup) :
    reverseProduct Z (plainFactor Z h) l * constantEmbedding Z (Z.G.π u) =
      if ∀ β ∈ l, u β ≤ exponentCutoff p h β then AddMonoidAlgebra.single (listMultiIndex l u)
        (nuProduct Z l fun β => exponentCutoff p h β - u β) * constantEmbedding Z (Z.G.π u) else 0 := by
  induction l with
  | nil => simp [reverseProduct, listMultiIndex, nuProduct, AddMonoidAlgebra.one_def]
  | cons β l ih =>
    rw [List.nodup_cons] at hl
    rw [reverseProduct, mul_assoc, plain_factor_mul_proj]
    by_cases hβ : u β ≤ exponentCutoff p h β
    · rw [ite_eq_left hβ]
      have hc := reverse_product_commute Z (plainFactor Z h)
        (AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (exponentCutoff p h β - u β))) l
        fun γ hγ => (single_nu_pow_commute_plain_factor Z h (β := β) (γ := γ)
          (fun e => hl.1 (e ▸ hγ)) _ _).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih hl.2]
      by_cases hCommute13 : ∀ γ ∈ l, u γ ≤ exponentCutoff p h γ
      · have hULe : ∀ γ ∈ β :: l, u γ ≤ exponentCutoff p h γ := fun γ hγ => by
          rcases List.mem_cons.1 hγ with rfl | hγ
          exacts [hβ, hCommute13 γ hγ]
        rw [ite_eq_left hCommute13, ite_eq_left hULe, ← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [listMultiIndex, nuProduct]
      · rw [ite_eq_right hCommute13, ite_eq_right fun h' => hCommute13 fun γ hγ => h' γ (by simp [hγ]),
          mul_zero]
    · rw [ite_eq_right hβ, mul_zero, ite_eq_right fun h' => hβ (h' β (by simp))]

variable [Fintype ι]
def flattenFinEquiv (dep : ι → ℕ) : List (CoordIndex dep) :=
  (Finset.univ : Finset (CoordIndex dep)).toList.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)

def flattenedGradedOperator : OperatorPolynomial Z := reverseProduct Z (correctedFactor Z h) (flattenFinEquiv dep)

omit [DecidableEq ι] in
theorem level_order_perm_univ : (flattenFinEquiv dep).Perm (Finset.univ : Finset (CoordIndex dep)).toList :=
  List.mergeSort_perm _ _

omit [DecidableEq ι] in
theorem level_order_nodup : (flattenFinEquiv dep).Nodup := level_order_perm_univ.nodup_iff.2 (Finset.nodup_toList _)

omit [DecidableEq ι] in
theorem mem_level_order (β : CoordIndex dep) : β ∈ flattenFinEquiv dep :=
  level_order_perm_univ.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ _))

omit [DecidableEq ι] in
theorem level_order_pairwise : (flattenFinEquiv dep).Pairwise fun a b => a.1.2 ≤ b.1.2 := by
  have := List.pairwise_mergeSort (le := fun a b : CoordIndex dep => decide (a.1.2 ≤ b.1.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ : Finset (CoordIndex dep)).toList
  unfold flattenFinEquiv
  simpa using this

theorem level_order_to_finset : (flattenFinEquiv dep).toFinset = Finset.univ := by
  ext β; simp [mem_level_order]


def coordinateWeight3 (p : ℕ) (β : CoordIndex dep) : ι → ℝ := fun l => indicatorWeight2 {l} β.1.1 / (p : ℝ) ^ β.1.2

omit [Fintype ι] in
theorem remainder_support_avoids_insert {β : CoordIndex dep} {S : Finset (CoordIndex dep)} (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2)
    {s : WittMultiIndex dep} (hs : s ∈ (Z.r β).support) : ∀ γ ∈ s.support, γ ∉ insert β S := by
  intro γ hγ hmem
  have hlt := level_lt_of_mem_remainder_support Z hs hγ
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact lt_irrefl _ hlt
  · exact absurd (hS γ hmem) (not_le.2 hlt)

section OrderedWeights
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (wt : CoordIndex dep → V)

theorem variable_remaining_weight_bound (β : CoordIndex dep) (S : Finset (CoordIndex dep)) :
    HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt S) (operatorVariable Z β) (wt β) :=
  weight_lower_bound_variable β

theorem remainder_weight_bound {β : CoordIndex dep} {S : Finset (CoordIndex dep)}
    (hS : ∀ s ∈ (Z.r β).support, ∀ γ ∈ s.support, γ ∉ S) {x : V}
    (hx : ∀ s ∈ (Z.r β).support, x ≤ Finsupp.weight wt s) :
    HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt S) (constantEmbedding Z (remainderOperator Z β)) x := by
  rw [remainderOperator, map_sum]
  refine weight_lower_bound_sum _ fun s hs => ?_
  rw [constant_embedding_eq_single]
  refine weight_lower_bound_of_shift (Z.hCommute β s) fun t => ?_
  rw [remaining_weight_add_finsupp wt s (hS s hs)]
  gcongr
  exact hx s hs

theorem nu_pow_slice_weight_bound {β : CoordIndex dep} {S : Finset (CoordIndex dep)} (hβ : β ∉ S) (k v : ℕ) :
    HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S))
      (constantEmbedding Z (Z.ν β ^ k * slice Z β v)) (-(v • wt β)) := by
  rw [map_mul]
  have h₁ : HasWeightLowerBound Z.G wt (remainingWeight wt (insert β S)) (remainingWeight wt (insert β S))
      (constantEmbedding Z (Z.ν β ^ k)) 0 := by
    rw [constant_embedding_eq_single]
    exact weight_lower_bound_of_shift (nu_pow_shifts_grade Z β k) fun t => by
      rw [remaining_weight_add_single_of_mem wt (Finset.mem_insert_self β S), add_zero]
  have h₂ : HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S))
      (constantEmbedding Z (slice Z β v)) (-(v • wt β)) := by
    rw [constant_embedding_eq_single, slice]
    exact weight_lower_bound_set_proj fun t ht => by
      rw [remaining_weight_insert wt hβ, show t β = v from ht, sub_eq_add_neg]
  exact (h₁.mul h₂).mono (le_of_eq (add_zero _).symm)

theorem corrected_factor_weight_bound {β : CoordIndex dep}
    (hwt : ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) {S : Finset (CoordIndex dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (correctedFactor Z h β) 0 := by
  have hA := (variable_remaining_weight_bound Z wt β (insert β S)).sub2
    (remainder_weight_bound Z wt (fun s hs => remainder_support_avoids_insert Z hS hs) hwt)
  refine weight_lower_bound_sum _ fun v _ => ((hA.pow v).mul (nu_pow_slice_weight_bound Z wt hβ _ v)).mono
    (le_of_eq ?_)
  simp

theorem plain_factor_weight_bound (β : CoordIndex dep) {S : Finset (CoordIndex dep)} (hβ : β ∉ S) :
    HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (plainFactor Z h β) 0 :=
  weight_lower_bound_sum _ fun v _ => (((variable_remaining_weight_bound Z wt β (insert β S)).pow v).mul
    (nu_pow_slice_weight_bound Z wt hβ _ v)).mono (le_of_eq (by simp))

theorem factor_difference_weight_bound {β : CoordIndex dep} (hpos : 0 ≤ wt β)
    (hwt : ∀ s ∈ (Z.r β).support, wt β + wt β ≤ Finsupp.weight wt s) {S : Finset (CoordIndex dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S))
      (correctedFactor Z h β - plainFactor Z h β) (wt β) := by
  have hd := fun s hs => remainder_support_avoids_insert Z hS (β := β) (s := s) hs
  have hB := variable_remaining_weight_bound Z wt β (insert β S)
  have hA := hB.sub2 (remainder_weight_bound Z wt hd fun s hs =>
    (le_add_of_nonneg_left hpos).trans (hwt s hs))
  have hAB : HasWeightLowerBound Z.G wt (remainingWeight wt (insert β S)) (remainingWeight wt (insert β S))
      (operatorVariable Z β - constantEmbedding Z (remainderOperator Z β) - operatorVariable Z β) (wt β + wt β) := by
    rw [sub_sub_cancel_left, ← zero_sub]
    exact weight_lower_bound_zero.sub2 (remainder_weight_bound Z wt hd hwt)
  rw [correctedFactor, plainFactor, ← Finset.sum_sub_distrib]
  refine weight_lower_bound_sum _ fun v _ => ?_
  rw [← sub_mul]
  refine ((hA.pow_sub_pow3 hB hAB v).mul (nu_pow_slice_weight_bound Z wt hβ _ v)).mono (le_of_eq ?_)
  rw [add_smul, one_smul]
  abel

theorem reverse_product_weight_bound (F : CoordIndex dep → OperatorPolynomial Z)
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (F β) 0)
    (l : List (CoordIndex dep)) : ∀ S : Finset (CoordIndex dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (S ∪ l.toFinset)) (reverseProduct Z F l) 0 := by
  induction l with
  | nil =>
    intro S _ _ _ _
    simpa [reverseProduct] using (weight_lower_bound_one fun _ => le_rfl :
      HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt S) 1 0)
  | cons β l ih =>
    intro S hnd hS hListOrdered hSetLeList
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hListOrdered
    have hl := ih (insert β S) hnd.2 (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]) hListOrdered.2
      (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [hListOrdered.1 b hb, hSetLeList γ hγ b (List.mem_cons_of_mem _ hb)])
    have hβ := hF β S (hS β (by simp)) fun γ hγ => hSetLeList γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    rw [e] at hl
    simpa [reverseProduct] using hl.mul hβ

theorem reverse_product_difference_bound (F F₀ : CoordIndex dep → OperatorPolynomial Z) {w₁ : V}
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (F β) 0)
    (hF₀ : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (F₀ β) 0)
    (hD : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (F β - F₀ β) w₁)
    (l : List (CoordIndex dep)) : ∀ S : Finset (CoordIndex dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      HasWeightLowerBound Z.G wt (remainingWeight wt S) (remainingWeight wt (S ∪ l.toFinset))
        (reverseProduct Z F l - reverseProduct Z F₀ l) w₁ := by
  induction l with
  | nil => intro S _ _ _ _; simpa [reverseProduct] using weight_lower_bound_zero
  | cons β l ih =>
    intro S hnd hS hListOrdered hSetLeList
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hListOrdered
    have hmem : ∀ γ ∈ l, γ ∉ insert β S := fun γ hγ hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]
    have hSorted : ∀ γ ∈ insert β S, ∀ b ∈ l, γ.1.2 ≤ b.1.2 := fun γ hγ b hb => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [hListOrdered.1 b hb, hSetLeList γ hγ b (List.mem_cons_of_mem _ hb)]
    have hBeta := hS β (by simp)
    have hLeBeta : ∀ γ ∈ S, γ.1.2 ≤ β.1.2 := fun γ hγ => hSetLeList γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    have h₁ := ih (insert β S) hnd.2 hmem hListOrdered.2 hSorted
    have h₂ := reverse_product_weight_bound Z wt F₀ hF₀ l (insert β S) hnd.2 hmem hListOrdered.2 hSorted
    rw [e] at h₁ h₂
    have split : reverseProduct Z F (β :: l) - reverseProduct Z F₀ (β :: l) =
        (reverseProduct Z F l - reverseProduct Z F₀ l) * F β + reverseProduct Z F₀ l * (F β - F₀ β) := by
      simp only [reverseProduct]; noncomm_ring
    rw [split]
    exact ((h₁.mul (hF β S hBeta hLeBeta)).mono (le_of_eq (zero_add _).symm)).add
      ((h₂.mul (hD β S hBeta hLeBeta)).mono (le_of_eq (add_zero _).symm))

theorem corrected_product_weight_bound
    (hwt : ∀ β, ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) :
    HasWeightLowerBound Z.G wt (remainingWeight wt ∅) (remainingWeight wt Finset.univ) (flattenedGradedOperator Z h) 0 := by
  have := reverse_product_weight_bound Z wt (correctedFactor Z h)
    (fun β _ hβ hS => corrected_factor_weight_bound Z h wt (hwt β) hβ hS) (flattenFinEquiv dep) ∅ level_order_nodup
    (by simp) level_order_pairwise (by simp)
  rwa [Finset.empty_union, level_order_to_finset] at this
end OrderedWeights

end Reduction2
end ArithmeticCore.PrimeBounds.GradedOperators
