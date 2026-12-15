/- Reading edition
Controls the weights of differences of products and powers and extends product membership
bounds to factors drawn from enlarged submodules.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds
public import P.Arithmetic.W.WeightFiltrationNullLevelLemmas
public import P.CoordinateModels.M.MonomialPowerSubstitution
public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.V.QuotientClosure.Construction14
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.HasSmallRelation3

section placeEmbedding
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def zeroCoordIndex4 (m : ℕ) (l : ι) : CoordIndex fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem witt_variable_coeff_zero (m : ℕ) (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 = X (zeroCoordIndex4 m l) := by
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem frobenius_lift_X3 (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X (zeroCoordIndex4 m l) ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, witt_variable_coeff_zero, Nat.add_sub_cancel]

theorem pow_mul_zeroth_coord_weight (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * coordWeight p (zeroCoordIndex4 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, zeroCoordIndex4, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem witt_coeff_degree_bound (m : ℕ) {κ : Type} (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ relationSpace p K (m + 1) k r := by
  have hd : indexWeight p (1 : κ → ℝ)
      (Finsupp.single (zeroCoordIndex4 m i) (p ^ m)) = 1 := by
    rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
    exact pow_mul_zeroth_coord_weight m 1 i
  have hs : ∀ a ∈ (X (zeroCoordIndex4 m i) ^ p ^ m :
      CoordPolynomial K fun _ : κ => m + 1).support, a = Finsupp.single (zeroCoordIndex4 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (zeroCoordIndex4 m i) ^ p ^ m, Submodule.mem_inf.2 ⟨mem_weightedDegGeOne.2 fun a ha => ?_, mem_weightAtMost_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (zeroCoordIndex4 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem frobenius_lift_weight_bound (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K F ∈ weightAtMost p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialElimination.exists_up_of_mem_map_support
    (f := fun l => zeroCoordIndex4 m l) (e := fun _ => p ^ m)
    (fun l => frobenius_lift_X3 m l) hb
  have hw : indexWeight p τ (PolynomialElimination.up (fun l => zeroCoordIndex4 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    PolynomialElimination.weight_up (fun l => pow_mul_zeroth_coord_weight m τ l) a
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

def iteratedFrobeniusCoeff (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem iteratedFrobeniusCoeff_apply (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    iteratedFrobeniusCoeff R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem frobeniusCoeff_eval_eq_frobeniusLift {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    iteratedFrobeniusCoeff (CoordPolynomial K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => m + 1) K (y l)) P) =
      wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (rename y (map (iteratedFrobeniusCoeff K m) P)) := by
  have h : (iteratedFrobeniusCoeff (CoordPolynomial K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => wittVariables p (fun _ : ι => m + 1) K (y l)) =
      (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (iteratedFrobeniusCoeff K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, iteratedFrobeniusCoeff_apply, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, wittFrobeniusSubstitution, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', iteratedFrobeniusCoeff_apply, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem lift_succ_eq {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    denominatorFrobeniusPower p K (m + 1) (β := β) den = wittFrobeniusSubstitution p _ K (rename Sum.inl (map (iteratedFrobeniusCoeff K m) den)) := by
  rw [← frobeniusCoeff_eval_eq_frobeniusLift m Sum.inl den, iteratedFrobeniusCoeff_apply, denominatorFrobeniusPower, evalWittPolynomial, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem left_variable_eq_lift_X {α β : Type} (n : ℕ) (a : α) : leftVariableFrobeniusPower p K n (β := β) a = wittFrobeniusSubstitution p _ K (X (.inl a)) := by
  rw [leftVariableFrobeniusPower, wittFrobeniusSubstitution, aeval_X]

theorem frobeniusLift_rel_mem_relationSpace {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k) (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (rename (y q) (map (iteratedFrobeniusCoeff K m) (Rel q))) ∈
      relationSpace p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => m + 1) K (y q l)) (Rel q)) := by
  rw [← frobeniusCoeff_eval_eq_frobeniusLift, iteratedFrobeniusCoeff_apply]
  exact witt_coeff_degree_bound m _ k q hk

theorem total_degree_map_le8 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem frobenius_lift_X_mem_weight_at_most6 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p _ K τ (τ l) := by
  have h := frobenius_lift_weight_bound (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pull_C {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem map_pull_wittVariables {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (wittVariables p (fun _ : σ => n) K l) = wittVariables p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (wittVariables p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [wittVariables, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact ev_X _ _
  · simp only [wittVariables, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem map_pull_eval_wittVariables {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ) (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pull_C]
  · funext l
    exact map_pull_wittVariables n e (y l)
end pull

section abelian_unit_and_product_data
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prod_mem_weight_at_most_sum9 {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → CoordPolynomial K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (b i)) : ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weight_at_most7 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_sub_prod_mem_mul_weight_at_most2 {ι' : Type} {M : Submodule K (CoordPolynomial K dep)} (S : Finset ι') (f g : ι' → CoordPolynomial K dep) {c s : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ weightAtMost p dep K 1 c) (hg : ∀ i ∈ S, g i ∈ weightAtMost p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * weightAtMost p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * weightAtMost p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hf' : ∀ i ∈ S, f i ∈ weightAtMost p dep K 1 c := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ S, g i ∈ weightAtMost p dep K 1 c := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ S, f i - g i ∈ M * weightAtMost p dep K 1 s := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hProdMem : ∏ i ∈ S, g i ∈ weightAtMost p dep K 1 (S.card * c) := by
      have := prod_mem_weight_at_most_sum9 S g (fun _ => c) hg'
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e : f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i := by ring
    rw [e]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem ?_ ?_
    · refine mem_mul_weightAtMost_mono le_rfl ?_ (mul_mem_submodule_mul_weight_at_most6 (ih hf' hg' hfg') (hf j (Finset.mem_insert_self j S)))
      push_cast
      linarith
    · refine mem_mul_weightAtMost_mono le_rfl ?_ (mul_mem_submodule_mul_weight_at_most6 (hfg j (Finset.mem_insert_self j S)) hProdMem)
      push_cast
      linarith

theorem pow_sub_pow_mem_mul_weight_at_most3 {M : Submodule K (CoordPolynomial K dep)} {x y : CoordPolynomial K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weightAtMost p dep K 1 c)
    (hy : y ∈ weightAtMost p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * weightAtMost p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine weight_at_most_mono9 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hx i) (pow_mem_weight_le hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

theorem mem_mul_weight_le {M : Submodule K (CoordPolynomial K dep)} {y : CoordPolynomial K dep} {s t : ℝ} (hy : y ∈ M * weightAtMost p dep K 1 s) :
    Submodule.span K {y} * weightAtMost p dep K 1 t ≤ M * weightAtMost p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mul_mem_submodule_mul_weight_at_most6 hy hb)

theorem prod_mul_update_eq_mul_prod_update_one {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → CoordPolynomial K dep) (j : ι') (y : CoordPolynomial K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  have h1 : ∀ y' : CoordPolynomial K dep,
      ∏ i, g i * Function.update z j y' i = g j * y' * ∏ i ∈ Finset.univ.erase j, g i * z i := by
    intro y'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1 y, h1 1]
  ring

theorem span_independent_aux {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (CoordPolynomial K dep))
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
      have := prod_mem_weight_at_most_sum9 Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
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
            rw [← prod_mul_update_eq_mul_prod_update_one]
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
      rw [← prod_mul_update_eq_mul_prod_update_one, Function.update_eq_self]
    rw [e]
    exact key

theorem span_mem_mul {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (CoordPolynomial K dep))
    (N Z : Submodule K (CoordPolynomial K dep)) (g z : ι' → CoordPolynomial K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weightAtMost p dep K 1 c₁) (hg : ∀ i, g i ∈ weightAtMost p dep K 1 c₂)
    (hDataZ : ∀ q : ι' → CoordPolynomial K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * weightAtMost p dep K 1 c) (hz₁ : ∀ i, z i ∈ weightAtMost p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * weightAtMost p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := span_independent_aux V N Z g hc hc₁ hc₂ hV hg hDataZ Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine mem_mul_weightAtMost_mono le_rfl (le_of_eq ?_) h
  ring
end abelian_unit_and_product_data

end ArithmeticCore.V.QuotientClosure.Construction14
