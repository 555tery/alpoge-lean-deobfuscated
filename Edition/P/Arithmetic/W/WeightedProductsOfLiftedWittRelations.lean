/- Reading edition
Combines injective pullbacks, Frobenius weight bounds and product congruences to control
products of polynomial copies modulo an enlarged family of Witt relations.
-/

module

public import P.Arithmetic.W.WittEvaluationAndDescentOperators

public section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex pull QuantitativeInputs HasInjectivePullbackProperties)

section degrees
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] {dep : L → ℕ} {ω : L → ℝ}

private theorem weight_at_most_mono23 {g g' : ℝ} (h : g ≤ g') : weightAtMost p dep K ω g ≤ weightAtMost p dep K ω g' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem one_mem_weight_at_most5 {g : ℝ} (hg : 0 ≤ g) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω g := by
  have h := pow_mem_weight_le (p := p) (ω := ω) (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact weight_at_most_mono23 hg h

private theorem mem_mul_weightAtMost_of_mem {H : Submodule K (CoordPolynomial K dep)} {g : ℝ} (hg : 0 ≤ g) {x : CoordPolynomial K dep}
    (hx : x ∈ H) : x ∈ H * weightAtMost p dep K ω g := by
  simpa using Submodule.mul_mem_mul hx (one_mem_weight_at_most5 (p := p) (ω := ω) hg)

private theorem mul_weight_at_most_mono3 {H : Submodule K (CoordPolynomial K dep)} {g g' : ℝ} (h : g ≤ g') :
    H * weightAtMost p dep K ω g ≤ H * weightAtMost p dep K ω g' :=
  mul_le_mul' le_rfl (weight_at_most_mono23 h)

private theorem mul_mem_mul_weight_at_most5 {H : Submodule K (CoordPolynomial K dep)} {x y : CoordPolynomial K dep} {g g' : ℝ}
    (hx : x ∈ H * weightAtMost p dep K ω g) (hy : y ∈ weightAtMost p dep K ω g') :
    x * y ∈ H * weightAtMost p dep K ω (g + g') := by
  have h : H * weightAtMost p dep K ω g * weightAtMost p dep K ω g' ≤ H * weightAtMost p dep K ω (g + g') := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

private theorem prod_mem_weight_at_most11 {c : ℝ} :
    ∀ {m : ℕ} {a : Fin m → CoordPolynomial K dep}, (∀ i, a i ∈ weightAtMost p dep K ω c) →
      ∏ i, a i ∈ weightAtMost p dep K ω (m * c)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul]
    exact one_mem_weight_at_most5 le_rfl
  | m + 1, a, ha => by
    rw [Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact mul_mem_weightAtMost (ha 0) (prod_mem_weight_at_most11 fun i => ha i.succ)

private theorem prod_sub_prod_mem_mul_weight_at_most3 {H : Submodule K (CoordPolynomial K dep)} {c : ℝ} :
    ∀ {m : ℕ} {a b : Fin m → CoordPolynomial K dep},
      (∀ i, a i ∈ weightAtMost p dep K ω c ∧ b i ∈ weightAtMost p dep K ω c ∧ a i - b i ∈ H * weightAtMost p dep K ω c) →
        ∏ i, a i - ∏ i, b i ∈ H * weightAtMost p dep K ω (m * c)
  | 0, _, _, _ => by simp
  | m + 1, a, b, h => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul]
    have key : a 0 * ∏ i : Fin m, a i.succ - b 0 * ∏ i : Fin m, b i.succ =
        (a 0 - b 0) * ∏ i : Fin m, a i.succ +
          (∏ i : Fin m, a i.succ - ∏ i : Fin m, b i.succ) * b 0 := by ring
    rw [key]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm]
      exact mul_mem_mul_weight_at_most5 (h 0).2.2 (prod_mem_weight_at_most11 fun i => (h i.succ).1)
    · exact mul_mem_mul_weight_at_most5 (prod_sub_prod_mem_mul_weight_at_most3 fun i => h i.succ) (h 0).2.1

end degrees

section placeEmbedding
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K]

omit [Fact p.Prime] in
private theorem ev_witt_variables_coeff_zero2 {S : Type} [CommRing S] [Algebra K S] (z : CoordinateFamily p L S) (l : L) :
    ev K (fun _ : L => 2) z ((wittVariables p _ K l).coeff 0) = (z l).coeff 0 :=
  ev_X z ⟨(l, 0), two_pos⟩

omit [Fact p.Prime] in
private theorem frobenius_lift_X6 (l : L) :
    wittFrobeniusSubstitution p (fun _ : L => 2) K (X l) = (wittVariables p (fun _ : L => 2) K l).coeff 0 ^ p := by
  simp [wittFrobeniusSubstitution]

private theorem indexWeight_coeff_zero_pow_support (ω : L → ℝ) (l : L) {a : WittMultiIndex fun _ : L => 2}
    (ha : a ∈ ((wittVariables p (fun _ : L => 2) K l).coeff 0 ^ p).support) : indexWeight p ω a = ω l := by
  obtain ⟨v, hWitness⟩ : ∃ v : CoordIndex (fun _ : L => 2), v = ⟨(l, 0), two_pos⟩ := ⟨_, rfl⟩
  have hu : (wittVariables p (fun _ : L => 2) K l).coeff 0 = X v := by
    subst hWitness
    rfl
  rw [hu, X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold indexWeight
  rw [Finsupp.weight_single, nsmul_eq_mul]
  subst hWitness
  simp only [coordWeight]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  field_simp
  ring

private theorem frobenius_lift_X_mem_weight_at_most8 (ω : L → ℝ) (l : L) :
    wittFrobeniusSubstitution p (fun _ : L => 2) K (X l) ∈ weightAtMost p _ K ω (ω l) := by
  rw [frobenius_lift_X6]
  exact mem_weightAtMost_iff.2 fun a ha => (indexWeight_coeff_zero_pow_support ω l ha).le

private theorem coeff_zero_pow_mem_relation_space2 {κ : Type} (r : CoordinateFamily p κ (CoordPolynomial K fun _ : L => 2)) (q : κ)
    {k : ℕ} (hk : 1 ≤ k) : (r q).coeff 0 ^ p ∈ relationSpace p K 2 k r := by
  have hle : (wittVariables p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ weightAtMost p _ K 1 k :=
    mem_weightAtMost_iff.2 fun a ha => (indexWeight_coeff_zero_pow_support 1 q ha).trans_le
      (by rw [Pi.one_apply]; exact_mod_cast hk)
  have hControl4 : (wittVariables p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ weightAtLeast p _ K 1 1 :=
    mem_weightedDegGeOne.2 fun a ha => (indexWeight_coeff_zero_pow_support 1 q ha).ge
  refine Submodule.mem_map.2 ⟨_, Submodule.mem_inf.2 ⟨hControl4, hle⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_pow, ev_witt_variables_coeff_zero2]

private theorem relation_space_mono2 {κ : Type} (r : CoordinateFamily p κ (CoordPolynomial K fun _ : L => 2)) {k k' : ℕ} (h : k ≤ k') :
    relationSpace p K 2 k r ≤ relationSpace p K 2 k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_at_most_mono23 (by exact_mod_cast h)))

variable [CharP K p]

private theorem frobenius_map_mem_weightAtMost (hCF : wittEvalProperties) (F : MvPolynomial L ℤ) :
    wittFrobeniusSubstitution p (fun _ : L => 2) K (map (Int.castRingHom K) F) ∈ weightAtMost p _ K 1 F.totalDegree := by
  obtain ⟨hdeg, hFrob, -⟩ := hCF p K L F
  have h := pow_mem_weight_le (hdeg F.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1 p
  rw [← hFrob]
  change (wittEvalPoly p K F).coeff 0 ^ p ∈ _
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  convert h using 1
  field_simp

end placeEmbedding

private theorem lifted_product_bound_le_lift {G G' : ℕ → ℕ} (hL : ArithmeticCore.V.Vojta.Lift G G') (g : ℕ) :
    g * (g * (1 + g) + g + g + 1) + g + 1 ≤ G' g := by
  have auxiliaryBlockCompatibility : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have hPowBound8 : g + 1 ≤ (g + 2) ^ g :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) g)
  calc g * (g * (1 + g) + g + g + 1) + g + 1 ≤ (g + 1) * (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_right _ hPowBound8
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

section scaledGermValuation
variable {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem weighted_power_relation_transfer {Q : Type} {dep : Q → ℕ} {H : Submodule K (CoordPolynomial K dep)}
    {a e k hCompat7 : ℕ} {hasMonomialDominance algRoot normalized U unipotent Y B : CoordPolynomial K dep}
    (hGProperty : hasMonomialDominance ∈ weightAtMost p dep K 1 1) (hzE : algRoot ∈ weightAtMost p dep K 1 1) (hxu : unipotent ∈ weightAtMost p dep K 1 1)
    (hScoreEq : normalized ∈ weightAtMost p dep K 1 hCompat7) (hY : Y ∈ weightAtMost p dep K 1 k) (hB : B ∈ weightAtMost p dep K 1 k)
    (h₀ : hasMonomialDominance - algRoot * normalized ∈ H) (h₁ : U - unipotent ^ a * hasMonomialDominance ^ e ∈ H)
    (hK : normalized ^ e * (Y - unipotent ^ a * B) ∈ H * weightAtMost p dep K 1 k) :
    hasMonomialDominance ^ e * Y - U * B ∈ H * weightAtMost p dep K 1 (e * (1 + hCompat7) + a + k + 1) := by
  have hc : (0 : ℝ) ≤ 1 + hCompat7 := by positivity
  have hE : (e : ℝ) ≤ e * (1 + hCompat7) := by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
    (Nat.cast_nonneg hCompat7 : (0 : ℝ) ≤ hCompat7)]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hPowBound8 : hasMonomialDominance ^ e - (algRoot * normalized) ^ e ∈ H * weightAtMost p dep K 1 (e * (1 + hCompat7)) := by
    have h := prod_sub_prod_mem_mul_weight_at_most3 (m := e) (a := fun _ => hasMonomialDominance) (b := fun _ => algRoot * normalized) fun _ =>
      ⟨weight_at_most_mono23 (by linarith [(Nat.cast_nonneg hCompat7 : (0 : ℝ) ≤ hCompat7)]) hGProperty, mul_mem_weightAtMost hzE hScoreEq,
        mem_mul_weightAtMost_of_mem hc h₀⟩
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hdiff : Y - unipotent ^ a * B ∈ weightAtMost p dep K 1 (a + k) := by
    refine Submodule.sub_mem _ (weight_at_most_mono23 (by linarith) hY) ?_
    simpa using mul_mem_weightAtMost (pow_mem_weight_le hxu a) hB
  have key : hasMonomialDominance ^ e * Y - U * B = (hasMonomialDominance ^ e - (algRoot * normalized) ^ e) * (Y - unipotent ^ a * B) +
      normalized ^ e * (Y - unipotent ^ a * B) * algRoot ^ e - (U - unipotent ^ a * hasMonomialDominance ^ e) * B := by ring
  rw [key]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact mul_weight_at_most_mono3 (by linarith) (mul_mem_mul_weight_at_most5 hPowBound8 hdiff)
  · exact mul_weight_at_most_mono3 (by linarith) (mul_mem_mul_weight_at_most5 hK (pow_mem_weight_le hzE e))
  · exact mul_weight_at_most_mono3 (by linarith) (mul_mem_mul_weight_at_most5 (mem_mul_weightAtMost_of_mem le_rfl h₁) hB)

variable [CharP K p]

private theorem pull_weighted_relation_space_le [Finite ι] (hCF : wittEvalProperties) (hPAux2 : HasInjectivePullbackProperties p K 2)
    {Q κ' : Type} [Finite Q] {ρ : κ → MvPolynomial ι ℤ} {f : ι → Q} (hf : Function.Injective f)
    {f' : κ → κ'} (hf' : Function.Injective f') (r' : CoordinateFamily p κ' (JetCoeffIndex K 2 Q))
    (hr' : ∀ b, r' (f' b) = aeval (fun l => wittVariables p _ K (f l)) (ρ b)) (k : ℕ) :
    (weightedRelationSpace2 p K ρ k).map (pull p K 2 f).toLinearMap ≤ relationSpace p K 2 k r' * weightAtMost p _ K 1 k := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite Q
  rw [weightedRelationSpace2, Submodule.map_mul]
  refine mul_le_mul' ((hPAux2 f hf).2.2.2.2 f' _ r' k hf' fun b j hj => ?_)
    (Submodule.map_le_iff_le_comap.2 fun A hA => (hPAux2 f hf).1 1 k A hA)
  rw [WittVector.map_coeff, hr']
  exact (hCF p K ι (ρ b)).2.2 _ (fun l => wittVariables p _ K (f l)) j hj

private theorem lifted_coeff_zero_pow_eq_frobenius (hCF : wittEvalProperties) {d : ℕ} {ρ : κ → MvPolynomial ι ℤ}
    {E : MvPolynomial ι ℤ} {u : ι} {a e : ℕ}
    (r' : CoordinateFamily p ((κ ⊕ Fin 2) × Fin d) (JetCoeffIndex K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => wittVariables p _ K (l, q.2)) (augmentedRelations2 ρ E u a e q.1))
    (q : κ ⊕ Fin 2) (i : Fin d) :
    (r' (q, i)).coeff 0 ^ p =
      wittFrobeniusSubstitution p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (augmentedRelations2 ρ E u a e q))) := by
  rw [hr', show (fun l => wittVariables p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, i)) =
    wittVariables p _ K ∘ fun l => (l, i) from rfl, ← aeval_rename]
  exact (hCF p K _ _).2.1

private theorem lifted_copy_relation_weight_bound [Finite ι] (hCF : wittEvalProperties) (hPAux2 : HasInjectivePullbackProperties p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : CoordinateFamily p ((κ ⊕ Fin 2) × Fin d) (JetCoeffIndex K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => wittVariables p _ K (l, q.2)) (augmentedRelations2 ρ E u a e q.1))
    (hk : k + 1 ≤ k') (i : Fin d) {Y B : JetCoeffIndex K 2 ι}
    (hY : Y ∈ weightAtMost p _ K 1 k) (hB : B ∈ weightAtMost p _ K 1 k)
    (hK : wittEvalZeroPow p K E ^ e * (Y - wittEvalZeroPow p K (X u) ^ a * B) ∈ weightedRelationSpace2 p K ρ k) :
    wittFrobeniusSubstitution p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) Y -
            wittFrobeniusSubstitution p _ K (X (.inr 2, i)) * pull p K 2 (fun l => (.inl l, i)) B ∈
      relationSpace p K 2 k' r' * weightAtMost p _ K 1 (e * (1 + E.totalDegree) + a + k + 1) := by
  have := Fintype.ofFinite ι
  set f : ι → (ι ⊕ Fin 3) × Fin d := fun l => (.inl l, i) with hfDef
  have hf : Function.Injective f := fun l l' h => Sum.inl_injective (congrArg Prod.fst h)
  have hP := hPAux2 f hf
  have hScoreEq : pull p K 2 f (wittFrobeniusSubstitution p _ K (map (Int.castRingHom K) E)) =
      wittFrobeniusSubstitution p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (rename Sum.inl E))) := by
    rw [hP.2.2.2.1, rename_rename, map_rename]
    rfl
  have hxu : pull p K 2 f (wittFrobeniusSubstitution p _ K (X u)) = wittFrobeniusSubstitution p _ K (X (.inl u, i)) := by
    rw [hP.2.2.2.1, rename_X]
  have hBase4 : ∀ l, wittFrobeniusSubstitution p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ weightAtMost p _ K 1 1 :=
    fun l => frobenius_lift_X_mem_weight_at_most8 1 l
  have hkBound5 : 1 ≤ k' := by omega
  rw [(hCF p K ι E).2.1, (hCF p K ι (X u)).2.1, map_X] at hK
  refine weighted_power_relation_transfer (hBase4 _) (hBase4 (.inr 0, i)) (hxu ▸ hBase4 _)
    (hP.1 1 _ _ (frobenius_map_mem_weightAtMost hCF E)) (hP.1 1 _ _ hY) (hP.1 1 _ _ hB) ?_ ?_ ?_
  · rw [hScoreEq]
    convert coeff_zero_pow_mem_relation_space2 r' (.inr 0, i) hkBound5 using 1
    rw [lifted_coeff_zero_pow_eq_frobenius hCF r' hr']
    simp [augmentedRelations2]
  · rw [hxu]
    convert coeff_zero_pow_mem_relation_space2 r' (.inr 1, i) hkBound5 using 1
    rw [lifted_coeff_zero_pow_eq_frobenius hCF r' hr']
    simp [augmentedRelations2]
  · have h := pull_weighted_relation_space_le hCF hPAux2 hf (f' := fun b => (.inl b, i))
      (fun b b' h => Sum.inl_injective (congrArg Prod.fst h)) r'
      (fun b => by rw [hr']; exact aeval_rename _ _ _) k (Submodule.mem_map_of_mem hK)
    simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, map_sub] at h
    exact mul_le_mul' (relation_space_mono2 r' (by omega)) le_rfl h

end scaledGermValuation

section product
variable {ι κ : Type} [Finite ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem lifted_product_mem_weight_intersection (hCF : wittEvalProperties) (hPAux2 : HasInjectivePullbackProperties p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : CoordinateFamily p ((κ ⊕ Fin 2) × Fin d) (JetCoeffIndex K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => wittVariables p _ K (l, q.2)) (augmentedRelations2 ρ E u a e q.1))
    (hk' : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k')
    (τ : ι ⊕ Fin 3 → ℝ) (γ' γ₀ : ℝ) (Y B : Fin d → JetCoeffIndex K 2 ι)
    (hYBound3 : ∀ i, Y i ∈ weightAtMost p _ K (τ ∘ .inl) γ' ∧ Y i ∈ weightAtMost p _ K 1 k ∧ B i ∈ weightAtMost p _ K 1 k ∧
      wittEvalZeroPow p K E ^ e * (Y i - wittEvalZeroPow p K (X u) ^ a * B i) ∈ weightedRelationSpace2 p K ρ k)
    (hγ : d * (γ' + e * τ (.inr 1)) ≤ γ₀) :
    ∏ i, wittFrobeniusSubstitution p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      weightAtMost p _ K 1 k' ⊓ weightAtMost p _ K (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) γ₀ ⊓
        (Submodule.span K {(∏ i, wittFrobeniusSubstitution p _ K (X (.inr 2, i))) ^ 1} ⊔ relationSpace p K 2 k' r') *
          weightAtMost p _ K 1 k' := by
  have := Fintype.ofFinite ι
  set f : Fin d → ι → (ι ⊕ Fin 3) × Fin d := fun i l => (.inl l, i) with hfDef
  have hf : ∀ i, Function.Injective (f i) :=
    fun i l l' h => Sum.inl_injective (congrArg Prod.fst h)
  set c : ℝ := e * (1 + E.totalDegree) + a + k + 1 with hc
  have hk'' : (d : ℝ) * c + k + 1 ≤ k' := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    push_cast at h
    linarith
  have he1 : (e : ℝ) ≤ e * (1 + E.totalDegree) := by
    nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
      (Nat.cast_nonneg E.totalDegree : (0 : ℝ) ≤ E.totalDegree)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hBase4 : ∀ l, wittFrobeniusSubstitution p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ weightAtMost p _ K 1 1 :=
    fun l => frobenius_lift_X_mem_weight_at_most8 1 l
  have hY' : ∀ i, pull p K 2 (f i) (Y i) ∈ weightAtMost p _ K 1 k :=
    fun i => (hPAux2 _ (hf i)).1 1 _ _ (hYBound3 i).2.1
  have hB' : ∀ i, pull p K 2 (f i) (B i) ∈ weightAtMost p _ K 1 k :=
    fun i => (hPAux2 _ (hf i)).1 1 _ _ (hYBound3 i).2.2.1
  have hA : ∀ i, wittFrobeniusSubstitution p _ K (X (.inr 1, i)) ^ e * pull p K 2 (f i) (Y i) ∈ weightAtMost p _ K 1 c :=
    fun i => weight_at_most_mono23 (g := e + k) (by linarith)
      (by simpa using mul_mem_weightAtMost (pow_mem_weight_le (hBase4 (.inr 1, i)) e) (hY' i))
  have hBb : ∀ i, wittFrobeniusSubstitution p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈ weightAtMost p _ K 1 c :=
    fun i => weight_at_most_mono23 (by linarith) (mul_mem_weightAtMost (hBase4 _) (hB' i))
  have hdiff := prod_sub_prod_mem_mul_weight_at_most3 (H := relationSpace p K 2 k' r') fun i => ⟨hA i, hBb i,
    lifted_copy_relation_weight_bound hCF hPAux2 r' hr' (by omega) i (hYBound3 i).2.1 (hYBound3 i).2.2.1 (hYBound3 i).2.2.2⟩
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact weight_at_most_mono23 (by nlinarith) (prod_mem_weight_at_most11 hA)
  · have hRegular20 : ∀ i, (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) ∘ f i = τ ∘ Sum.inl := fun _ => rfl
    have h := prod_mem_weight_at_most11 (c := e * τ (.inr 1) + γ') fun i =>
      mul_mem_weightAtMost (pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most8 (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) (.inr 1, i)) e)
        ((hPAux2 _ (hf i)).1 (fun q => τ q.1) _ _ ((hRegular20 i).symm ▸ (hYBound3 i).1))
    exact weight_at_most_mono23 (by linarith) h
  · have h₁ : ∏ i, wittFrobeniusSubstitution p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈
        (Submodule.span K {(∏ i, wittFrobeniusSubstitution p _ K (X (.inr 2, i))) ^ 1} ⊔ relationSpace p K 2 k' r') *
          weightAtMost p _ K 1 k' := by
      rw [Finset.prod_mul_distrib]
      have hle : Submodule.span K {(∏ i, wittFrobeniusSubstitution p _ K (X (.inr 2, i))) ^ 1} *
          weightAtMost p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K 1 (d * k) ≤
          (Submodule.span K {(∏ i, wittFrobeniusSubstitution p _ K (X (.inr 2, i))) ^ 1} ⊔ relationSpace p K 2 k' r') *
            weightAtMost p _ K 1 k' :=
        mul_le_mul' le_sup_left (weight_at_most_mono23 (by nlinarith))
      exact hle (Submodule.mul_mem_mul (by rw [pow_one]; exact Submodule.mem_span_singleton_self _)
        (prod_mem_weight_at_most11 hB'))
    have h₂ := mul_le_mul' (le_sup_right (a := Submodule.span K
      {(∏ i, wittFrobeniusSubstitution p _ K (X (.inr 2, i))) ^ 1})) (weight_at_most_mono23 (g' := (k' : ℝ)) (by nlinarith)) hdiff
    convert Submodule.add_mem _ h₁ h₂ using 1
    ring

end product

theorem weighted_lifted_product_reduction : liftedRelationStep := by
  intro hT hCF G G' hL ι κ _ _ ρ E u d a e k g hg hE k' hk' p _ K _ _ τ γ' γ Y B hYBound3 hγ
  have hPAux2 : HasInjectivePullbackProperties p K 2 := (hT p K 2).2.2.2.1
  have hsize : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k' := by
    refine le_trans ?_ ((lifted_product_bound_le_lift hL g).trans hk')
    gcongr <;> omega
  simp only [ArithmeticCore.null, bot_sup_eq, sup_bot_eq, iInf_const]
  exact lifted_product_mem_weight_intersection hCF hPAux2 _ (fun _ => rfl) hsize τ γ' (γ 0) Y B hYBound3 hγ

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
