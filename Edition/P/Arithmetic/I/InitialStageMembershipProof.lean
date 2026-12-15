/- Reading edition
Derives the initial-stage membership from the basic relation memberships, using weight
bounds for Frobenius lifts, products in weight filtrations and differences of powers
modulo a submodule.
-/

module
public import P.Arithmetic.W.WittDeterminantVanishingSteps
public import P.Arithmetic.W.WeightFiltrationNullLevelLemmas
public import P.CoordinateModels.M.MonomialPowerSubstitution

@[expose] public section

noncomputable section
namespace ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure ArithmeticCore.UniformSelection.HasSmallRelation3

namespace InitialStageMembership

section placeEmbedding
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def leadingWittIndex (m : ℕ) (l : ι) : CoordIndex fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_zero_wittVariables2 (m : ℕ) (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 = X (leadingWittIndex m l) := by
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem frobeniusLift_X5 (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X (leadingWittIndex m l) ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, coeff_zero_wittVariables2, Nat.add_sub_cancel]
  try rfl

theorem pow_mul_coordWeight_eq2 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * coordWeight p (leadingWittIndex m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, leadingWittIndex, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem frobeniusLift_mem_weightAtMost6 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K F ∈ weightAtMost p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialElimination.exists_up_of_mem_map_support
    (f := fun l => (leadingWittIndex m l)) (e := fun _ => p ^ m)
    (fun l => frobeniusLift_X5 m l) hb
  have hw : indexWeight p τ (PolynomialElimination.up (fun l => (leadingWittIndex m l))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    PolynomialElimination.weight_up (fun l => pow_mul_coordWeight_eq2 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end placeEmbedding

section frobenius
variable {p : ℕ} [Fact p.Prime]

def frobeniusConstantCoeff5 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem frobeniusConstantCoeff_apply3 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    frobeniusConstantCoeff5 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem frobeniusCoeff_eval2_wittVariables {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    frobeniusConstantCoeff5 (CoordPolynomial K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => m + 1) K (y l)) P) =
      wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (rename y (map (frobeniusConstantCoeff5 K m) P)) := by
  have h : (frobeniusConstantCoeff5 (CoordPolynomial K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => wittVariables p (fun _ : ι => m + 1) K (y l)) =
      (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (frobeniusConstantCoeff5 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, frobeniusConstantCoeff_apply3, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, wittFrobeniusSubstitution, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', frobeniusConstantCoeff_apply3, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem denominatorFrobeniusPower_succ {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    denominatorFrobeniusPower p K (m + 1) (β := β) den = wittFrobeniusSubstitution p _ K (rename Sum.inl (map (frobeniusConstantCoeff5 K m) den)) := by
  rw [← frobeniusCoeff_eval2_wittVariables m Sum.inl den, frobeniusConstantCoeff_apply3, denominatorFrobeniusPower, evalWittPolynomial, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem leftVariableFrobeniusPower_eq {α β : Type} (n : ℕ) (a : α) : leftVariableFrobeniusPower p K n (β := β) a = wittFrobeniusSubstitution p _ K (X (.inl a)) := by
  rw [leftVariableFrobeniusPower, wittFrobeniusSubstitution, aeval_X]

theorem totalDegree_map_le {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem frobeniusLift_X_mem_weightAtMost_self {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p _ K τ (τ l) := by
  have h := frobeniusLift_mem_weightAtMost6 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius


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

theorem pow_sub_pow_mem_mul_weightAtMost {M : Submodule K (CoordPolynomial K dep)} {x y : CoordPolynomial K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weightAtMost p dep K 1 c)
    (hy : y ∈ weightAtMost p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * weightAtMost p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ weightAtMost p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine weight_at_most_mono9 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hx i) (pow_mem_weight_le hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem prod_mul_update_eq {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → CoordPolynomial K dep) (j : ι') (y : CoordPolynomial K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, Function.update_self]
  have hRest : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
      ∏ i ∈ Finset.univ.erase j, g i * z i :=
    fun w => Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hRest, hRest]
  ring

theorem prod_mem_of_partial_exchange {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (CoordPolynomial K dep))
    (N Z : Submodule K (CoordPolynomial K dep)) (g : ι' → CoordPolynomial K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weightAtMost p dep K 1 c₁) (hg : ∀ i, g i ∈ weightAtMost p dep K 1 c₂)
    (hDataZ : ∀ q : ι' → CoordPolynomial K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → CoordPolynomial K dep, (∀ i, z i ∈ weightAtMost p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * weightAtMost p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * weightAtMost p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine mem_mul_weightAtMost_of_mem3 (by simpa using hA) (Submodule.mem_sup_left (hDataZ z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ hzBound hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ weightAtMost p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := prod_mem_weightAtMost Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine mul_mem_weightAtMost (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact one_mem_weight_at_most7 hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * weightAtMost p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * weightAtMost p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (hzBound j (Finset.mem_insert_self j S)) (fun v hvMem b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 hvMem
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * weightAtMost p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← prod_mul_update_eq]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact hzBound i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine mem_mul_weightAtMost_mono le_rfl ?_ (mul_mem_submodule_mul_weight_at_most6 h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * weightAtMost p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            mem_mul_weightAtMost_mono le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine mem_mul_weightAtMost_mono le_rfl ?_ (mul_mem_submodule_mul_weight_at_most6 h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← prod_mul_update_eq, Function.update_eq_self]
    rw [e]
    exact key

theorem prod_mem_sup_mul_weightAtMost2 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (CoordPolynomial K dep))
    (N Z : Submodule K (CoordPolynomial K dep)) (g z : ι' → CoordPolynomial K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weightAtMost p dep K 1 c₁) (hg : ∀ i, g i ∈ weightAtMost p dep K 1 c₂)
    (hDataZ : ∀ q : ι' → CoordPolynomial K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * weightAtMost p dep K 1 c) (hz₁ : ∀ i, z i ∈ weightAtMost p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * weightAtMost p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := prod_mem_of_partial_exchange V N Z g hc hc₁ hc₂ hV hg hDataZ Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine mem_mul_weightAtMost_mono le_rfl (le_of_eq ?_) h
  ring
end WittWeights


end InitialStageMembership

open InitialStageMembership in
theorem initial_stage_from_basic_relations_holds : InitialStageFromBasicRelations := by
  intro jump_iterate_property placeEmbedding d N n k a a' κ E hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _
    den num e u mon τ γ' t γ G hden hτ hVanish2 hGammaBound22 => ?_⟩
  have hc : ((d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 : ℕ) : ℝ) ≤ k' :=
    Nat.cast_le.2 hk'
  push_cast at hc
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hENonneg : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hEBound2 : (0 : ℝ) ≤ E * N := by positivity
  have hErrorNonneg17 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
  have hMulBound15 : (0 : ℝ) ≤ a' * κ := by positivity
  have hbound : ∀ x : ℝ, x ≤ 2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ →
      (d : ℝ) * x ≤ d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_left hx hdNonneg]
  have hkBound5 : 1 ≤ k' := le_trans (Nat.le_add_left 1 _) hk'
  have hKLe : k ≤ k' := le_trans (by omega) hk'
  have hb := placeEmbedding p K α β σ μ (m + 1) d k' a E den num e u mon (Nat.succ_pos m) hkBound5
  have pf := fun i : Fin d => (jump_iterate_property p K (m + 1)).2.2.2.1 (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))
    fun x y hxy => Sum.inl_injective (Prod.ext_iff.1 hxy).1
  choose 𝒳 hQMem20 hActionMem hLoc11 h hHMem7 hhom hImage8 using hVanish2
  have hMapLe3 : ∀ i : Fin d, ∀ x ∈ relationSpace p K (m + 1) k (rel p K (m + 1) (den i) (num i)) * weightAtMost p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i)) x ∈
        relationSpace p K (m + 1) k' (stackedRelationFamily p K (m + 1) den num e u a E mon) * weightAtMost p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul] at h1
    have hdl : (weightAtMost p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))).toLinearMap ≤ weightAtMost p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul ((hb i).2.2.2 k hKLe ha) (hdl hb')) h1
  have hImageAux3 : ∀ i : Fin d, ∀ x ∈ (𝒳 i ⊔ relationSpace p K (m + 1) k (rel p K (m + 1) (den i) (num i))) * weightAtMost p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i)) x ∈
        ((𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))).toLinearMap ⊔
          relationSpace p K (m + 1) k' (stackedRelationFamily p K (m + 1) den num e u a E mon)) * weightAtMost p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul, Submodule.map_sup] at h1
    have hdl : (weightAtMost p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))).toLinearMap ≤ weightAtMost p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul (sup_le_sup le_rfl ((hb i).2.2.2 k hKLe) ha) (hdl hb')) h1
  have hDenEq : ∀ i : Fin d, copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i =
      wittFrobeniusSubstitution p _ K (rename (fun l => ((.inl (.inl l) : AuxiliaryRelationVar α β μ), i)) (map (frobeniusConstantCoeff5 K m) (den i))) := by
    intro i
    rw [← frobeniusCoeff_eval2_wittVariables, copyDenominatorFrobenius, Nat.add_sub_cancel]
    rfl
  have hPullLeft : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))
      (denominatorFrobeniusPower p K (m + 1) (β := β) (den i)) = copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i := by
    intro i
    rw [denominatorFrobeniusPower_succ, (pf i).2.2.2.1, rename_rename, hDenEq]
    rfl
  have hPullRight : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))
      (leftVariableFrobeniusPower p K (m + 1) (β := β) u) = wittFrobeniusSubstitution p _ K (X ((.inl (.inl u) : AuxiliaryRelationVar α β μ), i)) := by
    intro i
    rw [leftVariableFrobeniusPower_eq, (pf i).2.2.2.1, rename_X]
  have hermForm_pullback : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))
      (wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) (h i))) = copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e (h i) i := by
    intro i
    rw [(pf i).2.2.2.1, rename_rename]
    rfl
  have hFrobeniusX : ∀ l : AuxiliaryRelationVar α β μ × Fin d, wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X l) ∈
      weightAtMost p _ K 1 1 := fun l => frobeniusLift_X_mem_weightAtMost_self m 1 l zero_le_one
  have hδ : ∀ i : Fin d, copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i ∈ weightAtMost p _ K 1 N := by
    intro i
    rw [hDenEq]
    refine weight_at_most_mono9 ?_ (frobeniusLift_mem_weightAtMost6 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((totalDegree_map_le _ _).trans (hden i))
  have hf : ∀ i : Fin d, copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e (h i) i ∈ weightAtMost p _ K 1 κ := by
    intro i
    refine weight_at_most_mono9 ?_ (frobeniusLift_mem_weightAtMost6 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((hhom i).totalDegree_le)
  have hcong : ∀ (i : Fin d), ∀ q ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))).toLinearMap,
      auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q ∈
        (Submodule.span K {auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 2 i} ⊔
          relationSpace p K (m + 1) k' (stackedRelationFamily p K (m + 1) den num e u a E mon)) *
          weightAtMost p _ K 1 (2 * E * (N + 1) + a + E + k : ℝ) := by
    intro i q hq
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hq
    obtain ⟨B, hB, hQRelation⟩ := hLoc11 i Q hQ
    have hQBound15 := hMapLe3 i _ hQRelation
    rw [map_mul, map_pow, map_sub, map_mul, map_pow, hPullLeft, hPullRight] at hQBound15
    have hq' := (pf i).1 1 k Q (hQMem20 i hQ)
    have hB' := (pf i).1 1 k B hB
    have hg : auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ∈ weightAtMost p _ K 1 (N + 1 : ℝ) :=
      weight_at_most_mono9 (by linarith) (hFrobeniusX _)
    have hZLtDelta : auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 0 i * copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i ∈
        weightAtMost p _ K 1 (N + 1 : ℝ) := weight_at_most_mono9 (le_of_eq (by ring)) (mul_mem_weightAtMost (hFrobeniusX _) (hδ i))
    have h1 := pow_sub_pow_mem_mul_weightAtMost (by linarith) hg hZLtDelta (hb i).1 E
    have hU := (hb i).2.1
    have e1 : auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E *
          pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i)) Q =
        auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 2 i *
            pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i)) B +
          ((auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
              (auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 0 i * copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i)) Q +
            copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i ^ E *
                (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i)) Q -
                  wittFrobeniusSubstitution p _ K (X ((.inl (.inl u) : AuxiliaryRelationVar α β μ), i)) ^ a *
                    pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i)) B) *
              auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 0 i ^ E +
            -(auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
                (auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 0 i * copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              (wittFrobeniusSubstitution p _ K (X ((.inl (.inl u) : AuxiliaryRelationVar α β μ), i)) ^ a *
                pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i)) B) +
            -(auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 2 i -
                wittFrobeniusSubstitution p _ K (X ((.inl (.inl u) : AuxiliaryRelationVar α β μ), i)) ^ a *
                  auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i)) B) := by
      ring
    rw [AlgHom.toLinearMap_apply, e1]
    refine add_mem (mem_mul_weightAtMost_mono le_sup_left (by linarith)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hB')) (mem_mul_weightAtMost_mono le_sup_right le_rfl ?_)
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact mem_mul_weightAtMost_mono le_rfl (by linarith) (mul_mem_submodule_mul_weight_at_most6 h1 hq')
    · exact mem_mul_weightAtMost_mono le_rfl (by linarith) (mul_mem_submodule_mul_weight_at_most6 hQBound15 (pow_mem_weight_le (hFrobeniusX _) E))
    · exact mem_mul_weightAtMost_mono le_rfl (by linarith)
        (mul_mem_submodule_mul_weight_at_most6 (neg_mem h1) (mul_mem_weightAtMost (pow_mem_weight_le (hFrobeniusX _) a) hB'))
    · exact mem_mul_weightAtMost_mono le_rfl (by linarith)
        (mul_mem_submodule_mul_weight_at_most6 (mem_mul_weightAtMost_of_mem3 le_rfl (neg_mem hU)) hB')
  have hDataZ : ∀ q : Fin d → JetCoeffIndex K (m + 1) (AuxiliaryRelationVar α β μ × Fin d), (∀ i, q i ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))).toLinearMap) →
      ∏ i, auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        scaledGermValuation p K (m + 1) k' den num e u a E mon τ γ G 1 := by
    intro q hq
    have hFilter : ∀ i, q i ∈ weightAtMost p _ K 1 k := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 1 k Q (hQMem20 i hQ)
    have hQParamEq : ∀ i, q i ∈ weightAtMost p _ K (fun l : AuxiliaryRelationVar α β μ × Fin d => τ l.1) γ' := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 _ γ' Q (hActionMem i hQ)
    have h1 : ∏ i, auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈ weightAtMost p _ K 1 k' := by
      have := prod_mem_weightAtMost Finset.univ (fun i => auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * 1 + k : ℝ)) fun i _ => mul_mem_weightAtMost (pow_mem_weight_le (hFrobeniusX _) E) (hFilter i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact weight_at_most_mono9 (by linarith [hbound (E * 1 + k) (by linarith)]) this
    have h2 : ∏ i, auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        weightAtMost p _ K (fun l : AuxiliaryRelationVar α β μ × Fin d => τ l.1) (γ 0) := by
      have := prod_mem_weightAtMost Finset.univ (fun i => auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * τ (.inr (.inl 1)) + γ' : ℝ)) fun i _ => mul_mem_weightAtMost (pow_mem_weight_le (frobeniusLift_X_mem_weightAtMost_self m
          (fun l : AuxiliaryRelationVar α β μ × Fin d => τ l.1) ((.inr (.inl 1) : AuxiliaryRelationVar α β μ), i) (hτ _).1) E) (hQParamEq i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      refine weight_at_most_mono9 ?_ this
      linarith [hGammaBound22, show (d : ℝ) * (E * τ (.inr (.inl 1)) + γ') = d * (γ' + E * τ (.inr (.inl 1))) by ring]
    have hZ' : ∀ q' : Fin d → JetCoeffIndex K (m + 1) (AuxiliaryRelationVar α β μ × Fin d),
        (∀ i, q' i ∈ Submodule.span K {auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 2 i}) →
        ∏ i, (fun _ => (1 : JetCoeffIndex K (m + 1) (AuxiliaryRelationVar α β μ × Fin d))) i * q' i ∈
          Submodule.span K {∏ i, auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 2 i} := by
      intro q' hq'
      choose c hc' using fun i => Submodule.mem_span_singleton.1 (hq' i)
      refine Submodule.mem_span_singleton.2 ⟨∏ i, c i, ?_⟩
      simp only [one_mul, ← hc', smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    have h3 := prod_mem_sup_mul_weightAtMost2 (fun i => Submodule.span K {auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 2 i})
      (relationSpace p K (m + 1) k' (stackedRelationFamily p K (m + 1) den num e u a E mon))
      (Submodule.span K {∏ i, auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 2 i}) (fun _ => 1)
      (fun i => auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
      (c := 2 * E * (N + 1) + a + E + k) (c₁ := E + k + 1) (c₂ := 0) (by linarith) (by linarith) le_rfl
      (fun i => (Submodule.span_singleton_le_iff_mem _ _).2 (weight_at_most_mono9 (by linarith) (hFrobeniusX _)))
      (fun _ => one_mem_weight_at_most7 le_rfl) hZ' (fun i => hcong i (q i) (hq i))
      (fun i => weight_at_most_mono9 (by linarith) (mul_mem_weightAtMost (pow_mem_weight_le (hFrobeniusX _) E) (hFilter i)))
    simp only [one_mul, Fintype.card_fin] at h3
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simp only [stageFactor, ite_true, pow_one]
    exact mem_mul_weightAtMost_mono le_sup_left
      (by linarith [hbound (2 * E * (N + 1) + a + E + k + (E + k + 1) + 0) (by linarith)]) h3
  have hTransform6 := prod_mem_sup_mul_weightAtMost2
    (fun i => (𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))).toLinearMap)
    (relationSpace p K (m + 1) k' (stackedRelationFamily p K (m + 1) den num e u a E mon))
    (scaledGermValuation p K (m + 1) k' den num e u a E mon τ γ G 1)
    (fun i => auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E)
    (fun i => copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i ^ E *
      copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a')
    (c := k) (c₁ := E * N + a' * κ + k) (c₂ := E) hkNonneg (by positivity) hENonneg
    (fun i => by
      rintro _ ⟨Q, hQ, rfl⟩
      exact weight_at_most_mono9 (by linarith) ((pf i).1 1 k Q (hQMem20 i hQ)))
    (fun i => weight_at_most_mono9 (le_of_eq (mul_one _)) (pow_mem_weight_le (hFrobeniusX _) E)) hDataZ
    (fun i => by
      have := hImageAux3 i _ (hImage8 i)
      rwa [map_mul, map_pow, map_pow, hPullLeft, hermForm_pullback] at this)
    (fun i => weight_at_most_mono9 (by linarith) (mul_mem_weightAtMost (pow_mem_weight_le (hδ i) E) (pow_mem_weight_le (hf i) a')))
  refine ⟨h, fun i => ⟨hHMem7 i, hhom i⟩, ?_⟩
  have heq : denominatorProductPower (β := β) (μ := μ) p K (m + 1) den E *
      ∏ i, copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' =
      ∏ i, auxVariableFrobenius (β := β) (μ := μ) p K (m + 1) 1 i ^ E * (copyDenominatorFrobenius (β := β) (μ := μ) p K (m + 1) den i ^ E *
        copyFormFrobenius (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a') := by
    rw [denominatorProductPower, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [heq]
  rw [Fintype.card_fin] at hTransform6
  refine mem_mul_weightAtMost_mono le_rfl ?_ hTransform6
  push_cast
  linarith [hbound (k + (E * N + a' * κ + k) + E) (by linarith)]

end ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
