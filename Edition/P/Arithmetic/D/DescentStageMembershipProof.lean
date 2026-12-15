/- Reading edition
Combines weight estimates for partial stage products, Frobenius coordinates and
coefficient combinations with span absorption lemmas to push products through every
descent stage of the vanishing filtration.
-/

module
public import P.Arithmetic.W.WittDeterminantVanishingSteps
public import P.Arithmetic.W.WeightFiltrationNullLevelLemmas
public import P.CoordinateModels.M.MonomialPowerSubstitution

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure ArithmeticCore.UniformSelection.HasSmallRelation3

namespace DescentStageMembership

section placeEmbedding
variable {p : ℕ} {K : Type} [Field K] {ι : Type}

theorem coeff_zero_wittVariables (m : ℕ) (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : ι => m + 1) := by
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
  try rfl

theorem frobeniusLift_X4 (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : ι => m + 1) ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, coeff_zero_wittVariables, Nat.add_sub_cancel]
  try rfl

variable [Fact p.Prime]

theorem pow_mul_coordWeight_eq (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * coordWeight (dep := fun _ : ι => m + 1) p (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : ι => m + 1)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, Nat.cast_pow, zero_add]
  rw [pow_succ]
  field_simp
  ring

theorem frobeniusLift_mem_weightAtMost5 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K F ∈ weightAtMost p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialElimination.exists_up_of_mem_map_support
    (f := fun l => (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : ι => m + 1)) (e := fun _ => p ^ m)
    (fun l => frobeniusLift_X4 m l) hb
  have hw : indexWeight (dep := fun _ : ι => m + 1) p τ (PolynomialElimination.up (fun l => (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : ι => m + 1))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    PolynomialElimination.weight_up (fun l => pow_mul_coordWeight_eq m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht

theorem frobeniusLift_X_mem_weightAtMost2 (m : ℕ) (ω : ι → ℝ) {t₀ : ℝ} (l : ι) (h0 : 0 ≤ ω l) (hl : ω l ≤ t₀) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p _ K ω t₀ := by
  have h := frobeniusLift_mem_weightAtMost5 (p := p) (K := K) m (X l) ω (ω l) h0 (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rw [totalDegree_X, Nat.cast_one, mul_one] at h
  exact weight_at_most_mono9 hl h
end placeEmbedding

section WittWeights
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prod_mem_weightAtMost {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → CoordPolynomial K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (b i)) : ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weight_at_most7 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem span_mul_weightAtMost_le {M : Submodule K (CoordPolynomial K dep)} {y : CoordPolynomial K dep} {s t : ℝ} (hy : y ∈ M * weightAtMost p dep K 1 s) :
    Submodule.span K {y} * weightAtMost p dep K 1 t ≤ M * weightAtMost p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mul_mem_submodule_mul_weight_at_most6 hy hb)

theorem mem_sup_mul_weight_of_span_absorb {A I S : Submodule K (CoordPolynomial K dep)} {x y : CoordPolynomial K dep} {k c₁ k' : ℕ} (hk : k + c₁ ≤ k')
    (hy : y ∈ (A ⊔ I ⊔ Submodule.span K {x}) * weightAtMost p dep K 1 k) (hx : x ∈ (S ⊔ I) * weightAtMost p dep K 1 c₁) :
    y ∈ (A ⊔ I ⊔ S) * weightAtMost p dep K 1 k' := by
  rw [Submodule.sup_mul] at hy
  refine (show _ ≤ (A ⊔ I ⊔ S) * weightAtMost p dep K 1 k' from sup_le ?_ ?_) hy
  · exact mul_le_mul' le_sup_left (weight_at_most_mono9 (by exact_mod_cast (by omega : k ≤ k')))
  · refine (span_mul_weightAtMost_le hx).trans (mul_le_mul' (sup_le le_sup_right
      ((le_sup_right : I ≤ A ⊔ I).trans le_sup_left)) (weight_at_most_mono9 ?_))
    exact_mod_cast (by omega : c₁ + k ≤ k')

theorem coeff_zero_eq_zero_of_negative_weight {ω : ι → ℝ} {γ : ℝ} (hγ : γ < 0) {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q.coeff 0 = 0 := by
  by_contra h
  have h' := (mem_weightAtMost_iff.1 hQ) 0 (mem_support_iff.2 h)
  rw [indexWeight, map_zero] at h'
  linarith

theorem eq_zero_of_weightAtLeast_one_of_isEmpty [IsEmpty (CoordIndex dep)] {ω : ι → ℝ} {P : CoordPolynomial K dep} (hP : P ∈ weightAtLeast p dep K ω 1) : P = 0 := by
  rw [eq_C_of_isEmpty P]
  by_cases h : P.coeff 0 = 0
  · rw [h, map_zero]
  · have h' := (mem_weightedDegGeOne.1 hP) 0 (mem_support_iff.2 h)
    rw [indexWeight, map_zero] at h'
    linarith
end WittWeights

section Helpers13

theorem sum_ite_lt_le_range_add {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i : Fin d, (if (i : ℕ) < j then f i else x) ≤ ∑ i ∈ Finset.range j, f i + d * x := by
  calc ∑ i : Fin d, (if (i : ℕ) < j then f i else x) = ∑ i ∈ Finset.range d, (if i < j then f i else x) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else x) d
    _ = ∑ i ∈ (Finset.range d).filter (· < j), f i + ∑ i ∈ (Finset.range d).filter (fun i => ¬ i < j), x :=
        Finset.sum_ite _ _
    _ ≤ ∑ i ∈ Finset.range j, f i + d * x := by
        have h1 : (Finset.range d).filter (· < j) = Finset.range j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range d).le
end Helpers13


section frobenius
variable {p : ℕ} [Fact p.Prime]

def iteratedFrobeniusCoeff2 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem iteratedFrobeniusCoeff_apply2 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    iteratedFrobeniusCoeff2 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem frobeniusCoeff_eval_eq_frobeniusLift2 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    iteratedFrobeniusCoeff2 (CoordPolynomial K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => m + 1) K (y l)) P) =
      wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (rename y (map (iteratedFrobeniusCoeff2 K m) P)) := by
  have h : (iteratedFrobeniusCoeff2 (CoordPolynomial K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => wittVariables p (fun _ : ι => m + 1) K (y l)) =
      (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (iteratedFrobeniusCoeff2 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, iteratedFrobeniusCoeff_apply2, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, wittFrobeniusSubstitution, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', iteratedFrobeniusCoeff_apply2, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem totalDegree_map_le3 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)
end frobenius

section forms2
variable {K σ μ : Type} [Field K]

theorem homogeneous_eq_sum_coeff_monomials [Fintype μ] {κ : ℕ} (mon : μ → σ →₀ ℕ) (hMonInj2 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) :
    f = ∑ j, f.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  conv_lhs => rw [as_sum f]
  rw [Finset.sum_subset (s₂ := Finset.univ.image mon) ?_ ?_, Finset.sum_image (fun x _ y _ h => hMonInj2 h)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  · intro x hx
    obtain ⟨j, rfl⟩ := hsurj x (by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.1 hx))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · intro x _ hx
    rw [notMem_support_iff.1 hx, monomial_zero]
end forms2

def auxCoeffCombination (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ} [Fintype μ]
    (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) : JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • wittFrobeniusSubstitution p _ K (X ((.inr (.inr (.inr (b, j, false))) : AuxiliaryRelationVar α β μ), i))

def partialStageProduct {K : Type} [Field K] {n d : ℕ} {ι : Type} (g : JetCoeffIndex K n ι) (h ℓ w : Fin d → JetCoeffIndex K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) : JetCoeffIndex K n ι :=
  g * ∏ i : Fin d, if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

theorem partialStageProduct_mem_weightAtMost {ι : Type} {n : ℕ} (ω : ι → ℝ) (g : JetCoeffIndex K n ι) (h ℓ w : Fin d → JetCoeffIndex K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) {cg ch cs2 logBound11 : ℝ} (hg : g ∈ weightAtMost p _ K ω cg) (hh : ∀ i, h i ∈ weightAtMost p _ K ω ch)
    (hℓ : ∀ i, ℓ i ∈ weightAtMost p _ K ω cs2) (hw : ∀ i, w i ∈ weightAtMost p _ K ω logBound11) :
    partialStageProduct g h ℓ w a G j ∈ weightAtMost p _ K ω (cg + ∑ i : Fin d,
      if (i : ℕ) < j then ((a + G i) * cs2 + G i * (d - 1) * logBound11) else a * ch) := by
  unfold partialStageProduct
  refine mul_mem_weightAtMost hg (prod_mem_weightAtMost _ _ _ fun i _ => ?_)
  split_ifs
  · refine mul_mem_weightAtMost ?_ ?_
    · have h1 := pow_mem_weight_le (hℓ i) (a + G i)
      push_cast at h1
      exact h1
    · have h1 := prod_mem_weightAtMost (Finset.univ.erase i) (fun i' => w i' ^ G i) (fun _ => (G i : ℝ) * logBound11)
        fun i' _ => pow_mem_weight_le (hw i') (G i)
      refine weight_at_most_mono9 (le_of_eq ?_) h1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Fin.pos i)]
      push_cast
      ring
  · exact pow_mem_weight_le (hh i) a
end degrees

section replicate2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α β σ μ : Type} {d m : ℕ}

theorem auxVariableFrobenius_mem_weightAtMost (ω : AuxiliaryRelationVar α β μ × Fin d → ℝ) {t₀ : ℝ} (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (j : Fin 4)
    (i : Fin d) : auxVariableFrobenius (α := α) (β := β) (μ := μ) p K (m + 1) j i ∈ weightAtMost p _ K ω t₀ :=
  frobeniusLift_X_mem_weightAtMost2 m ω _ (hω _).1 (hω _).2

theorem copyDenominatorFrobenius_mem_weightAtMost [CharP K p] (ω : AuxiliaryRelationVar α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ} (hN : ∀ i, (den i).totalDegree ≤ N) (i : Fin d) :
    copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i ∈ weightAtMost p _ K ω (t₀ * N) := by
  have h := frobeniusCoeff_eval_eq_frobeniusLift2 (K := K) m (fun l => (((.inl (.inl l)) : AuxiliaryRelationVar α β μ), i)) (den i)
  rw [iteratedFrobeniusCoeff_apply2] at h
  rw [copyDenominatorFrobenius, Nat.add_sub_cancel, h]
  refine weight_at_most_mono9 (mul_le_mul_of_nonneg_left ?_ ht) (frobeniusLift_mem_weightAtMost5 m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans ((totalDegree_map_le3 _ _).trans (hN i))

theorem denominatorProductPower_mem_weightAtMost [CharP K p] (ω : AuxiliaryRelationVar α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀)
    (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ}
    (hN : ∀ i, (den i).totalDegree ≤ N) (E : ℕ) :
    denominatorProductPower (β := β) (μ := μ) p K (m + 1) den E ∈ weightAtMost p _ K ω (d * (E * (t₀ + t₀ * N))) := by
  have h := prod_mem_weightAtMost Finset.univ
    (fun i => (auxVariableFrobenius (α := α) (β := β) (μ := μ) p K (m + 1) 1 i * copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i) ^ E)
    (fun _ => E * (t₀ + t₀ * N))
    fun i _ => pow_mem_weight_le (mul_mem_weightAtMost (auxVariableFrobenius_mem_weightAtMost ω hω 1 i) (copyDenominatorFrobenius_mem_weightAtMost ω ht (fun q => (hω q).2) den hN i)) E
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem copyFormFrobenius_mem_weightAtMost (ω : AuxiliaryRelationVar α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (e : σ → α) {κ : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) (i : Fin d) :
    copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e f i ∈ weightAtMost p _ K ω (t₀ * κ) := by
  unfold copyFormFrobenius
  refine weight_at_most_mono9 (mul_le_mul_of_nonneg_left ?_ ht) (frobeniusLift_mem_weightAtMost5 m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans hf.totalDegree_le

theorem sum_smul_frobenius_X_mem_weightAtMost [Fintype μ] (ω : AuxiliaryRelationVar α β μ × Fin d → ℝ) {s' : ℝ} (c : μ → K)
    (y : μ → AuxiliaryRelationVar α β μ) (i : Fin d) (h : ∀ j, 0 ≤ ω (y j, i) ∧ ω (y j, i) ≤ s') :
    ∑ j, c j • wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (y j, i)) ∈ weightAtMost p _ K ω s' :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (frobeniusLift_X_mem_weightAtMost2 m ω _ (h j).1 (h j).2)

theorem formCoeffCombination_mem_of_basic_relations [CharP K p] (placeEmbedding : BasicRelationMemberships) [Fintype α] [Fintype β] [Fintype μ] {k a E κ : ℕ} (hk : 1 ≤ k)
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (hMonInj2 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ)
    (b : μ) (i : Fin d) :
    formCoeffCombination (α := α) (β := β) p K (m + 1) mon f b i -
        (wittFrobeniusSubstitution p _ K (X ((.inr (.inr (.inl b)) : AuxiliaryRelationVar α β μ), i)) * copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e f i +
          auxVariableFrobenius (α := α) (β := β) (μ := μ) p K (m + 1) 3 i * auxCoeffCombination p K (m + 1) mon f b i) ∈
      relationSpace p K (m + 1) k (stackedRelationFamily p K (m + 1) den num e u a E mon) := by
  have hrel := (placeEmbedding p K α β σ μ (m + 1) d k a E den num e u mon (Nat.succ_pos m) hk i).2.2.1 b
  have hAuxEq : copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e f i =
      ∑ j, f.coeff (mon j) • copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e (monomial (mon j) (1 : K)) i := by
    conv_lhs => rw [homogeneous_eq_sum_coeff_monomials mon hMonInj2 hsurj hf]
    simp only [copyFormFrobenius, map_sum, map_smul]
  rw [hAuxEq]
  simp only [formCoeffCombination, auxCoeffCombination, Finset.mul_sum, mul_smul_comm, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hrel j)
end replicate2

section slope_one_ingredients
variable {p : ℕ} {K : Type} [Field K] {n : ℕ}

theorem null_one_le_weightAtMost {ι κ φ : Type} {k : ℕ} (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → CoordPolynomial K fun _ : ι => n) : null p K n k r τ γ U 1 ≤ weightAtMost p _ K τ (γ 0) := by
  show null p K n k r τ γ U (0 + 1) ≤ _
  rw [null, null, bot_sup_eq]
  exact inf_le_left.trans inf_le_right

variable {α β σ μ : Type} {d : ℕ}

theorem stageFactor_succ (G : ℕ → ℕ) (j : ℕ) :
    stageFactor (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) () =
      (∏ i, auxVariableFrobenius (α := α) (β := β) (μ := μ) p K n 3 i) ^ G j := by
  simp [stageFactor, auxVariableFrobenius]

variable [Fact p.Prime]

theorem mem_null_stage_of_weight_bounds [Fintype μ] {k' a E : ℕ} {den : Fin d → MvPolynomial α (WittVector p K)}
    {num : Fin d → β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α} {mon : μ → σ →₀ ℕ}
    {τ : AuxiliaryRelationVar α β μ → ℝ} {γ : ℕ → ℝ} {G : ℕ → ℕ} {j : ℕ} {y : JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d)}
    (h1 : y ∈ weightAtMost p _ K 1 k') (h2 : y ∈ weightAtMost p _ K (fun q : AuxiliaryRelationVar α β μ × Fin d => τ q.1) (γ (j + 1)))
    (h3 : y ∈ (Submodule.span K {stageFactor (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) ()} ⊔
      relationSpace p K n k' (stackedRelationFamily p K n den num e u a E mon) ⊔ scaledGermValuation p K n k' den num e u a E mon τ γ G (j + 1)) *
        weightAtMost p _ K 1 k') :
    y ∈ scaledGermValuation p K n k' den num e u a E mon τ γ G (j + 1 + 1) := by
  unfold scaledGermValuation
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
    Submodule.mem_iInf _ |>.2 fun _ => h3⟩)
end slope_one_ingredients

end DescentStageMembership

open DescentStageMembership in
theorem descent_from_product_chain_holds : DescentFromProductChain := by
  intro auxParam placeEmbedding d N n a' κ E c₁ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (E * (N + 1) + a' * κ), fun G => ?_⟩
  obtain ⟨k, hk⟩ := auxParam d a' (d * (E * (N + 1)) + κ + 1) (fun i => G i)
  refine ⟨k + c₁ + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u a mon h τ t s γ hden hMonInj2 hsurj hhom hτ hs hγ
    hstart b => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e0 : vanishingTargetProduct (β := β) p K (m + 1) den mon h a' E G b = 1 := by simp [vanishingTargetProduct, denominatorProductPower]
    have e1 : denominatorProductPower (β := β) (μ := μ) p K (m + 1) den E *
        ∏ i, copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' = 1 := by simp [denominatorProductPower]
    rw [e0]
    by_cases hGammaNonneg22 : 0 ≤ γ 0
    · unfold scaledGermValuation
      rw [null, null, bot_sup_eq]
      refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨one_mem_weight_at_most7 (Nat.cast_nonneg _), one_mem_weight_at_most7 hGammaNonneg22⟩,
        Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
      have hp : stageFactor (α := α) (β := β) (μ := μ) (d := 0) p K (m + 1) G 0 () = 1 := by simp [stageFactor]
      rw [hp]
      exact mem_mul_weightAtMost_of_mem3 (Nat.cast_nonneg _)
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    · exfalso
      rw [e1] at hstart
      have hS : ∀ y ∈ scaledGermValuation p K (m + 1) k' den num e u a E mon τ γ G 1 ⊔
          relationSpace p K (m + 1) k' (stackedRelationFamily p K (m + 1) den num e u a E mon), constantCoeff y = 0 := by
        intro y hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy₂
        have : IsEmpty (CoordIndex fun _ : (β ⊕ Bool ⊕ μ × μ) × Fin 0 => m + 1) := ⟨fun v => v.1.1.2.elim0⟩
        rw [eq_zero_of_weightAtLeast_one_of_isEmpty (Submodule.mem_inf.1 hP).1, map_zero, add_zero, constantCoeff_eq]
        exact coeff_zero_eq_zero_of_negative_weight (lt_of_not_ge hGammaNonneg22) (null_one_le_weightAtMost _ _ _ _ hy₁)
      have h1 : constantCoeff (1 : JetCoeffIndex K (m + 1) (AuxiliaryRelationVar α β μ × Fin 0)) = 0 :=
        Submodule.mul_induction_on hstart (fun y hy z _ => by rw [map_mul, hS y hy, zero_mul])
          (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
      simp at h1
  · have ht : 0 ≤ t := (hτ (.inr (.inl 0))).1.trans (hτ _).2
    have hOneLeK : 1 ≤ k' := by omega
    have hOneBounds : ∀ q : AuxiliaryRelationVar α β μ × Fin d,
        0 ≤ (1 : AuxiliaryRelationVar α β μ × Fin d → ℝ) q ∧ (1 : AuxiliaryRelationVar α β μ × Fin d → ℝ) q ≤ 1 := fun q => by simp
    have hc : (1 : ℝ) ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ d * (E * (N + 1)) + κ + 1)
    have hOneInUnit : ∀ q : AuxiliaryRelationVar α β μ × Fin d, 0 ≤ (1 : AuxiliaryRelationVar α β μ × Fin d → ℝ) q ∧
        (1 : AuxiliaryRelationVar α β μ × Fin d → ℝ) q ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) :=
      fun q => ⟨(hOneBounds q).1, (hOneBounds q).2.trans hc⟩
    let g := denominatorProductPower (β := β) (μ := μ) p K (m + 1) den E
    let hb : Fin d → JetCoeffIndex K (m + 1) (AuxiliaryRelationVar α β μ × Fin d) :=
      fun i => copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e (h i) i
    let ℓ : Fin d → JetCoeffIndex K (m + 1) (AuxiliaryRelationVar α β μ × Fin d) :=
      fun i => formCoeffCombination (β := β) p K (m + 1) mon (h i) (b i) i
    let tb : Fin d → JetCoeffIndex K (m + 1) (AuxiliaryRelationVar α β μ × Fin d) :=
      fun i => wittFrobeniusSubstitution p _ K (X ((.inr (.inr (.inl (b i))) : AuxiliaryRelationVar α β μ), i))
    let stageFamily : Fin d → JetCoeffIndex K (m + 1) (AuxiliaryRelationVar α β μ × Fin d) :=
      fun i => auxVariableFrobenius (α := α) (β := β) (μ := μ) p K (m + 1) 3 i
    let vb : Fin d → JetCoeffIndex K (m + 1) (AuxiliaryRelationVar α β μ × Fin d) :=
      fun i => auxCoeffCombination p K (m + 1) mon (h i) (b i) i
    have hg : g ∈ weightAtMost p _ K 1 ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      refine weight_at_most_mono9 ?_ (denominatorProductPower_mem_weightAtMost 1 zero_le_one hOneBounds den hden E)
      push_cast
      nlinarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    have hStageSucc : ∀ j : Fin d, partialStageProduct g hb ℓ stageFamily a' G (j + 1) ∈ weightAtMost p _ K 1 k ∧
        partialStageProduct g hb ℓ stageFamily a' G (j + 1) ∈ (Submodule.span K {(∏ i, stageFamily i) ^ G j} ⊔
          relationSpace p K (m + 1) k' (stackedRelationFamily p K (m + 1) den num e u a E mon) ⊔
            Submodule.span K {partialStageProduct g hb ℓ stageFamily a' G j}) * weightAtMost p _ K 1 k :=
      hk p K _ (m + 1) (relationSpace p K (m + 1) k' (stackedRelationFamily p K (m + 1) den num e u a E mon)) g hb ℓ tb stageFamily vb hg
        fun i => ⟨weight_at_most_mono9 (by
            push_cast
            have : (0 : ℝ) ≤ d * (E * (N + 1)) := by positivity
            linarith)
            (copyFormFrobenius_mem_weightAtMost 1 zero_le_one (fun q => (hOneBounds q).2) e (hhom i) i),
          sum_smul_frobenius_X_mem_weightAtMost 1 _ _ i fun _ => hOneInUnit _,
          frobeniusLift_X_mem_weightAtMost2 m 1 _ (hOneInUnit _).1 (hOneInUnit _).2,
          auxVariableFrobenius_mem_weightAtMost 1 hOneInUnit 3 i,
          sum_smul_frobenius_X_mem_weightAtMost 1 _ _ i fun _ => hOneInUnit _,
          formCoeffCombination_mem_of_basic_relations placeEmbedding hOneLeK den num e u mon hMonInj2 hsurj (hhom i) (b i) i⟩
    have hStageMem : ∀ j, j < d → partialStageProduct g hb ℓ stageFamily a' G j ∈
        (scaledGermValuation p K (m + 1) k' den num e u a E mon τ γ G (j + 1) ⊔
          relationSpace p K (m + 1) k' (stackedRelationFamily p K (m + 1) den num e u a E mon)) * weightAtMost p _ K 1 c₁ →
        partialStageProduct g hb ℓ stageFamily a' G (j + 1) ∈ scaledGermValuation p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j hj hx
      obtain ⟨h1, h2⟩ := hStageSucc ⟨j, hj⟩
      refine mem_null_stage_of_weight_bounds (weight_at_most_mono9 (by exact_mod_cast (by omega : k ≤ k')) h1) ?_ ?_
      · have hF := partialStageProduct_mem_weightAtMost (fun q : AuxiliaryRelationVar α β μ × Fin d => τ q.1) g hb ℓ stageFamily a' G (j + 1)
          (cg := d * (E * (t + t * N))) (ch := t * κ) (cs2 := s) (logBound11 := τ (.inr (.inl 3)))
          (denominatorProductPower_mem_weightAtMost _ ht (fun q => hτ q.1) den hden E)
          (fun i => copyFormFrobenius_mem_weightAtMost _ ht (fun q => (hτ q.1).2) e (hhom i) i)
          (fun i => sum_smul_frobenius_X_mem_weightAtMost _ _ _ i fun j => ⟨(hτ _).1, hs (b i) j⟩)
          (fun i => frobeniusLift_X_mem_weightAtMost2 m _ _ (hτ _).1 le_rfl)
        refine weight_at_most_mono9 ?_ hF
        have hsum := sum_ite_lt_le_range_add (d := d) (j := j + 1) hj
          (fun i => ((a' : ℝ) + G i) * s + G i * ((d : ℝ) - 1) * τ (.inr (.inl 3))) (x := a' * (t * κ))
          (by positivity)
        have hGammaJ := hγ j hj
        have hc₀ : ((d * (E * (N + 1) + a' * κ) : ℕ) : ℝ) * t = d * (E * (t + t * N)) + d * (a' * (t * κ)) := by
          push_cast
          ring
        linarith
      · rw [stageFactor_succ]
        exact mem_sup_mul_weight_of_span_absorb (by omega) h2 hx
    have hStageSuccMem : ∀ j, j < d → partialStageProduct g hb ℓ stageFamily a' G (j + 1) ∈
        scaledGermValuation p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j
      induction j with
      | zero =>
        intro hj
        refine hStageMem 0 hj ?_
        have e0 : partialStageProduct g hb ℓ stageFamily a' G 0 = g * ∏ i, hb i ^ a' := by simp [partialStageProduct]
        rw [e0]
        exact hstart
      | succ j ih =>
        intro hj
        exact hStageMem (j + 1) hj (mem_mul_weightAtMost_of_mem3 (Nat.cast_nonneg _) (Submodule.mem_sup_left (ih (by omega))))
    have hlast : partialStageProduct g hb ℓ stageFamily a' G d = vanishingTargetProduct (β := β) p K (m + 1) den mon h a' E G b := by
      unfold partialStageProduct vanishingTargetProduct
      exact congrArg (fun x => g * x) (Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true i.isLt))
    have := hStageSuccMem (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, hlast] at this
    exact this

end ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
