/- Reading edition
Combines weighted submodule estimates, copy embeddings and homogeneous factor
decomposition to establish the first stage implication for constraint null membership.
-/

module
public import P.Arithmetic.S.StageImplicationChains
public import P.CoordinateModels.R.ReindexingAndWeightFiltrations

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

namespace AnnihilationReduction

section importedLogarithmicGeneralBound
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem mem_weight_at_most_of_le21 {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤ y) : Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem one_mem_weight_at_most_zero15 : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

theorem weight_at_most_mul_le8 (x y : ℝ) : weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb

theorem mem_submodule_mul_of_le5 {M M' N N' : Submodule K (CoordPolynomial K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoordPolynomial K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem weight_at_most_mono20 {x y : ℝ} (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y := fun _ hQ => mem_weight_at_most_of_le21 hQ h

theorem right_mul_mem_submodule_mul_weight_at_most (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (hQ : Q ∈ weightAtMost p dep K ω y) : P * Q ∈ M * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weightAtMost p dep K ω x * weightAtMost p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_submodule_mul_of_le5 le_rfl (weight_at_most_mul_le8 x y) h1

theorem left_mul_mem_submodule_mul_weight_at_most (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ weightAtMost p dep K ω x) (hQ : Q ∈ M * weightAtMost p dep K ω y) : P * Q ∈ M * weightAtMost p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact right_mul_mem_submodule_mul_weight_at_most M hQ hP

theorem mul_mem_product_mul_weight_at_most (A B : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ A * weightAtMost p dep K ω x) (hQ : Q ∈ B * weightAtMost p dep K ω y) : P * Q ∈ (A * B) * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weightAtMost p dep K ω x * (B * weightAtMost p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_submodule_mul_of_le5 le_rfl (weight_at_most_mul_le8 x y) h1

theorem mem_mul_weight_at_most_of_le3 (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P : CoordPolynomial K dep} (hP : P ∈ M * weightAtMost p dep K ω x)
    (h : x ≤ y) : P ∈ M * weightAtMost p dep K ω y :=
  mem_submodule_mul_of_le5 le_rfl (weight_at_most_mono20 h) hP

theorem prod_mem_weight_at_most9 {α : Type} (S : Finset α) (f : α → CoordPolynomial K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most_zero15
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_weight_bounds_mod_submodule {α : Type} [DecidableEq α] (M : Submodule K (CoordPolynomial K dep)) (A : α → Submodule K (CoordPolynomial K dep))
    (y : α → CoordPolynomial K dep) {a b c e β : ℝ} (hEaLe : e + a ≤ β) (hbLe : b ≤ β) (hcLe4 : c ≤ β)
    (hA : ∀ i, A i ≤ weightAtMost p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weightAtMost p dep K ω a ⊔ M * weightAtMost p dep K ω b) (hc : ∀ i, y i ∈ weightAtMost p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weightAtMost p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weightAtMost p dep K ω (S.card * a) ⊔ M * weightAtMost p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_weight_at_most_zero15
    · have h1 : (1 : CoordPolynomial K dep) ∈ (1 : Submodule K (CoordPolynomial K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_mem_weight_at_most_zero15 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨ihx, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => mem_weight_at_most_of_le21 (mul_mem_weightAtMost (hA j hx) (ihx hz)) (by push_cast; linarith),
      ?_⟩
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hySum⟩ := Submodule.mem_sup.1 (hy j)
    have hx1Weight : x1 ∈ weightAtMost p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hWitness => mul_mem_weightAtMost (ihx hu) hWitness) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + y j * x2 := by rw [← hySum]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_mul_weight_at_most_of_le3 _ (mul_mem_product_mul_weight_at_most _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weight_at_most_of_le3 _ (right_mul_mem_submodule_mul_weight_at_most M hy2 hx1Weight)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hEaLe hn])
    · exact mem_mul_weight_at_most_of_le3 _ (left_mul_mem_submodule_mul_weight_at_most M (hc j) hx2) (by push_cast; nlinarith)

theorem aeval_monomial_fin_two (U : Fin 2 → CoordPolynomial K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem exponent_sum_le_of_mem_support {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem aeval_mem_weight_at_most_of_total_degree {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → CoordPolynomial K dep) (hU : ∀ i, U i ∈ weightAtMost p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ weightAtMost p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_fin_two]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le21 (mul_mem_weightAtMost (pow_mem_weight_le (hU 0) _) (pow_mem_weight_le (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast exponent_sum_le_of_mem_support hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

end importedLogarithmicGeneralBound

theorem alg_hom_aeval {K σ τ B : Type} [Field K] [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem map_mem_mul_of_mem_mul {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

section replicate2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem frobenius_lift_X_mem_weight_at_most_one5 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X y) ∈ weightAtMost p (fun _ : ι => m + 1) K 1 1 := by
  simpa using SevenSlotEmbedding.exactWeight_implies_upper_bound (homogeneous_lift_exactWeight (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

variable (p K) in
def boundedLeadPowerRelationSet (r m k G : ℕ) (c γ : ℝ) (τ : Constraint r → ℝ) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) :
    Set (CoordPolynomial K (auxVarDepth r m)) :=
  {Q | Q ∈ (Submodule.span K {liftedVariable p K r m Constraint.lead ^ G} ⊔ relationSubmodule2 p K r m k ρ) *
      weightAtMost p (auxVarDepth r m) K 1 c ∧ Q ∈ weightAtMost p (auxVarDepth r m) K 1 c ∧ Q ∈ weightAtMost p (auxVarDepth r m) K τ γ}

theorem mem_aux_span_sup_relations_of_sum {r m k G g : ℕ} {c γ κ : ℝ} {τ : Constraint r → ℝ}
    {ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)} {y β : CoordPolynomial K (auxVarDepth r m)}
    (hβ : β ∈ weightAtMost p (auxVarDepth r m) K 1 1) {n : ℕ} (CoordinateFamily A : Fin n → CoordPolynomial K (auxVarDepth r m))
    (h1 : y - ∑ j, β ^ g * CoordinateFamily j * A j ∈ relationSubmodule2 p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 c)
    (h2 : ∀ j, A j ∈ weightAtMost p (auxVarDepth r m) K 1 κ ∧ CoordinateFamily j ∈ boundedLeadPowerRelationSet p K r m k G c γ τ ρ) :
    y ∈ Submodule.span K (boundedLeadPowerRelationSet p K r m k G c γ τ ρ) * weightAtMost p (auxVarDepth r m) K 1 (g + κ) ⊔
      relationSubmodule2 p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 c := by
  rw [← sub_add_cancel y (∑ j, β ^ g * CoordinateFamily j * A j)]
  refine add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => ?_))
  rw [show β ^ g * CoordinateFamily j * A j = CoordinateFamily j * (β ^ g * A j) by ring]
  exact Submodule.mul_mem_mul (Submodule.subset_span (h2 j).2)
    (mem_weight_at_most_of_le21 (mul_mem_weightAtMost (pow_mem_weight_le hβ g) (h2 j).1) (by simp))

theorem frobenius_lift_binary_eval_weight {r m δ : ℕ} (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ δ) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] f) ∈ weightAtMost p (auxVarDepth r m) K 1 ((δ : ℝ) * 1) := by
  rw [alg_hom_aeval]
  refine aeval_mem_weight_at_most_of_total_degree zero_le_one _ (fun j => ?_) f δ hf
  fin_cases j
  · exact frobenius_lift_X_mem_weight_at_most_one5 m Constraint.denominatorVar
  · exact frobenius_lift_X_mem_weight_at_most_one5 m Constraint.numeratorVar

theorem embed_copy_scaled_polynomial (hInput26 : copyEmbeddingProperties) (d r m A : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    embedCopy p K d r m i (liftedVariable p K r m Constraint.denominatorVar ^ A *
        wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (h i))) =
      wittFrobeniusSubstitution p (constraintDepth d r m) K (scaledPolynomialCopy K d r A h i) := by
  have e1 : liftedVariable p K r m Constraint.denominatorVar ^ A * wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (h i)) =
      wittFrobeniusSubstitution p (auxVarDepth r m) K (X Constraint.denominatorVar ^ A * aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (h i)) := by
    rw [map_mul, map_pow]; rfl
  rw [e1, (hInput26 p K d r m 0 (fun _ _ => 0) i).2.1, scaledPolynomialCopy, evalCopyForm, map_mul, map_pow, rename_X,
    alg_hom_aeval]
  congr 3
  congr 1
  funext j
  fin_cases j <;> simp

end replicate2

section WittLift
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem map_weight_at_most_embed_copy_le (hInput26 : copyEmbeddingProperties) (d r m : ℕ) (i : Fin d) (x : ℝ) :
    (weightAtMost p (auxVarDepth r m) K 1 x).map (embedCopy p K d r m i).toLinearMap ≤ weightAtMost p (constraintDepth d r m) K 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (hInput26 p K d r m 0 (fun _ _ => 0) i).2.2 1 x Q hQ

theorem embed_copy_mem_span_sup_relations (hInput26 : copyEmbeddingProperties) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (Constraint r) (WittVector p K))
    (i : Fin d) (S : Set (CoordPolynomial K (auxVarDepth r m))) (a b : ℝ) {x : CoordPolynomial K (auxVarDepth r m)}
    (hx : x ∈ Submodule.span K S * weightAtMost p (auxVarDepth r m) K 1 a ⊔ relationSubmodule2 p K r m k (ρ i) * weightAtMost p (auxVarDepth r m) K 1 b) :
    embedCopy p K d r m i x ∈ Submodule.span K ((embedCopy p K d r m i).toLinearMap '' S) * weightAtMost p (constraintDepth d r m) K 1 a ⊔
      productRelationSpace p K d r m k ρ * weightAtMost p (constraintDepth d r m) K 1 b := by
  obtain ⟨u, hu, v, hWitness, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := map_mem_mul_of_mem_mul (embedCopy p K d r m i) hu
    rw [Submodule.map_span] at this
    exact mem_submodule_mul_of_le5 le_rfl (map_weight_at_most_embed_copy_le hInput26 d r m i a) this
  · exact mem_submodule_mul_of_le5 (hInput26 p K d r m k ρ i).1 (map_weight_at_most_embed_copy_le hInput26 d r m i b) (map_mem_mul_of_mem_mul _ hWitness)

theorem embed_copy_mem_lead_sup_relations (hInput26 : copyEmbeddingProperties) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (Constraint r) (WittVector p K))
    (i : Fin d) (G : ℕ) (x : ℝ) {Q : CoordPolynomial K (auxVarDepth r m)}
    (hQ : Q ∈ (Submodule.span K {liftedVariable p K r m Constraint.lead ^ G} ⊔ relationSubmodule2 p K r m k (ρ i)) *
      weightAtMost p (auxVarDepth r m) K 1 x) :
    embedCopy p K d r m i Q ∈ (Submodule.span K {wittFrobeniusSubstitution p (constraintDepth d r m) K (X (Constraint.lead, i)) ^ G} ⊔
      productRelationSpace p K d r m k ρ) * weightAtMost p (constraintDepth d r m) K 1 x := by
  refine mem_submodule_mul_of_le5 ?_ (map_weight_at_most_embed_copy_le hInput26 d r m i x) (map_mem_mul_of_mem_mul (embedCopy p K d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (hInput26 p K d r m k ρ i).1
  rw [AlgHom.toLinearMap_apply, map_pow, liftedVariable, (hInput26 p K d r m k ρ i).2.1, rename_X]

omit [Fact p.Prime] in
theorem mem_null_succ3 {ι κ φ : Type} {n k : ℕ} {rr : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoordPolynomial K fun _ : ι => n} {j : ℕ} {x : CoordPolynomial K fun _ : ι => n}
    (h1 : x ∈ weightAtMost p (fun _ : ι => n) K 1 k) (h2 : x ∈ weightAtMost p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U j) *
      weightAtMost p (fun _ : ι => n) K 1 k) :
    x ∈ ArithmeticCore.null p K n k rr τ γ U (j + 1) := by
  rw [ArithmeticCore.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem prod_mem_constraint_null_one {d r m k : ℕ} (ρ : Fin d → Fin 5 → MvPolynomial (Constraint r) (WittVector p K))
    (τ : Constraint r → ℝ) (γ : ℕ → ℝ) (E : ℕ → ℕ) {c γ₀ : ℝ} (hk : d * (E 0 + c) ≤ (k : ℝ))
    (hγ : d * γ₀ ≤ γ 0) (g : Fin d → CoordPolynomial K (constraintDepth d r m))
    (hg : ∀ i, g i ∈ weightAtMost p (constraintDepth d r m) K 1 c ∧ g i ∈ weightAtMost p (constraintDepth d r m) K (fun x => τ x.1) γ₀ ∧
      g i ∈ (Submodule.span K {wittFrobeniusSubstitution p (constraintDepth d r m) K (X (Constraint.lead, i)) ^ E 0} ⊔ productRelationSpace p K d r m k ρ) *
        weightAtMost p (constraintDepth d r m) K 1 c) :
    ∏ i, g i ∈ constraintNullSubmodule p K d r m k ρ τ γ E 1 := by
  classical
  have hG : (0 : ℝ) ≤ E 0 := Nat.cast_nonneg _
  have hPowDvdPow : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span K {wittFrobeniusSubstitution p (constraintDepth d r m) K (X (Constraint.lead, i)) ^ E 0} ≤
      weightAtMost p (constraintDepth d r m) K 1 (E 0 : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_weight_at_most_of_le21 (pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most_one5 m (Constraint.lead, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span K {wittFrobeniusSubstitution p (constraintDepth d r m) K (X (Constraint.lead, i)) ^ E 0} *
        weightAtMost p (constraintDepth d r m) K 1 c ⊔ productRelationSpace p K d r m k ρ * weightAtMost p (constraintDepth d r m) K 1 c := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (prod_weight_bounds_mod_submodule (productRelationSpace p K d r m k ρ) _ g (β := (E 0 : ℝ) + c)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, wittFrobeniusSubstitution p (constraintDepth d r m) K (X (Constraint.lead, i)) ^ E 0 =
      (∏ i, wittFrobeniusSubstitution p (constraintDepth d r m) K (X (stageFactor r 0, i))) ^ E 0 := by
    rw [Finset.prod_pow]; rfl
  refine mem_null_succ3 (j := 0) ?_ ?_ fun f => ?_
  · refine mem_weight_at_most_of_le21 (prod_mem_weight_at_most9 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hPowDvdPow hG]
  · refine mem_weight_at_most_of_le21 (prod_mem_weight_at_most9 _ g _ fun i _ => (hg i).2.1) ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hγ
  · obtain ⟨u, hu, v, hWitness, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_submodule_mul_of_le5 ?_ (weight_at_most_mono20 (by nlinarith [mul_nonneg hPowDvdPow hG])) hu)
      (mem_submodule_mul_of_le5 (le_sup_right.trans le_sup_left) (weight_at_most_mono20 (by linarith)) hWitness)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end WittLift

theorem instance_size_lower_bounds {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ annihilatingPolynomialDegreeBound d q r s l m κ ∧
    2 * stageDegreeBound q r s l m κ + betaWeightDiscount r s l m + κ + initialNumeratorDegree q s l m ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 ∧
    initialVanishingOrder s l m + 2 * stageDegreeBound q r s l m κ ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ := by
  have hB : stageVanishingOrder 1 q s l m κ (1 + 1) ≤ stageVanishingOrder d q s l m κ (d + 1) := by
    simp only [stageVanishingOrder]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ stageVanishingOrder 1 q s l m κ (1 + 1) := by
    simp only [stageVanishingOrder, successorOrderBase]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : initialVanishingOrder s l m ≤ initialNumeratorDegree q s l m := by
    unfold initialNumeratorDegree numeratorPower; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hDiscountLeMul : betaWeightDiscount r s l m ≤ r * depthScaledWeightBound s l m := by
    have h1 : betaWeightDiscount r s l m ≤ r * (baseMultiplicity m * l) := by
      unfold betaWeightDiscount
      calc baseMultiplicity m * ((r - 1) * l - (s + 1) * r) ≤ baseMultiplicity m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (baseMultiplicity m * l) := by ring
    have h2 : baseMultiplicity m * l ≤ depthScaledWeightBound s l m := by
      unfold depthScaledWeightBound auxiliaryDegreeAllowance
      have e : 2 * baseMultiplicity m * (l + s) = baseMultiplicity m * l + (baseMultiplicity m * l + 2 * baseMultiplicity m * s) := by ring
      calc baseMultiplicity m * l ≤ 2 * baseMultiplicity m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * baseMultiplicity m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ (1 + 1) with hX₁
  have hRLeFourthPow : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hDiscountLeFourthMul : betaWeightDiscount r s l m ≤ r ^ 4 * X₁ := hDiscountLeMul.trans (Nat.mul_le_mul hRLeFourthPow (by omega))
  have hXLeFourthMul : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have hFourthMulLeQMul : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : annihilatingPolynomialDegreeBound 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [annihilatingPolynomialDegreeBound, hX₁]; ring
  have hSd : annihilatingPolynomialDegreeBound d q r s l m κ = 100 * d * q * r ^ 4 *
      (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold stageDegreeBound; rw [hS1]; omega
  · unfold stageDegreeBound; rw [hS1]; omega

end AnnihilationReduction

open AnnihilationReduction in
theorem annihilation_reduction_of_components : AnnihilationReduction := by
  intro _ _ _ _ _ _ _ _ hAux hSat hSecondInput hEvalEq hEvalAux hInput26 q s l m κ d r k hd hq hr hl hk p _ _ L h δ hh τ hτ
  classical
  obtain ⟨hS, hS2, hScaleAux⟩ := instance_size_lower_bounds (s := s) (l := l) (m := m) (κ := κ) hd hq hr
  have hScaleLeK : annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k := (Nat.le_mul_of_pos_left _ hd).trans (hS.trans hk)
  set ρ := L.differenceChartEquations r (numeratorPower q m)
  set c : ℝ := 2 * (stageDegreeBound q r s l m κ : ℝ) with hc
  set γ₀ : ℝ := (initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ - betaWeightDiscount r s l m * τ Constraint.beta
  let y : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m) := fun i => liftedVariable p _ r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m *
    wittFrobeniusSubstitution p (auxVarDepth r m) _ (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (h i))
  let S : Fin d → Set (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)) := fun i =>
    boundedLeadPowerRelationSet p (PrimeCoordinates.PrimeFieldClosure p) r m k (initialVanishingOrder s l m) c γ₀ τ (ρ i)
  have hYMemSup : ∀ i, y i ∈ Submodule.span _ (S i) * weightAtMost p (auxVarDepth r m) _ 1 (betaWeightDiscount r s l m + (κ : ℝ)) ⊔
      relationSubmodule2 p _ r m k (ρ i) * weightAtMost p (auxVarDepth r m) _ 1 c := by
    intro i
    obtain ⟨n, CoordinateFamily, A, h1, h2⟩ := hAux hSat hSecondInput hEvalEq hEvalAux q s l m κ r k hq hr hl hScaleLeK p (PrimeCoordinates.PrimeFieldClosure p) (L.lead i)
      (L.root i) (L.coeffs3 i 0) (L.coeffs3 i 1) (L.coeffs3 i 2) (L.lead_isUnit i) (L.rootCoeffZeroInjective i)
      (L.coeff_isUnit i 0) (L.coeff_isUnit i 1) (L.coeff_isUnit i 2) (h i) (δ i) (hh i).1 (hh i).2.1 (hh i).2.2
    exact mem_aux_span_sup_relations_of_sum (frobenius_lift_X_mem_weight_at_most_one5 m Constraint.beta) CoordinateFamily A h1
      fun j => ⟨(h2 j).1, (h2 j).2.2.2, (h2 j).2.1, (h2 j).2.2.1 τ hτ⟩
  have hYMemResidue : ∀ i, y i ∈ weightAtMost p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) 1 (initialNumeratorDegree q s l m + (κ : ℝ)) := by
    intro i
    refine mem_weight_at_most_of_le21 (mul_mem_weightAtMost (pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most_one5 m Constraint.denominatorVar) _)
      (frobenius_lift_binary_eval_weight (h i) (hh i).1.totalDegree_le)) ?_
    · have : ((δ i : ℕ) : ℝ) ≤ κ := by exact_mod_cast (hh i).2.1
      linarith
  have hEmbedYMem : ∀ i, embedCopy p _ d r m i (y i) ∈
      Submodule.span _ ((embedCopy p _ d r m i).toLinearMap '' S i) *
        weightAtMost p (constraintDepth d r m) _ 1 (betaWeightDiscount r s l m + (κ : ℝ)) ⊔
      productRelationSpace p _ d r m k ρ * weightAtMost p (constraintDepth d r m) _ 1 c := fun i =>
    embed_copy_mem_span_sup_relations hInput26 d r m k ρ i (S i) _ _ (hYMemSup i)
  have hF : wittFrobeniusSubstitution p (constraintDepth d r m) _ (stageProduct2 (PrimeCoordinates.PrimeFieldClosure p) d r (initialNumeratorDegree q s l m) (stageVanishingOrder d q s l m κ) h δ 0) =
      ∏ i, embedCopy p _ d r m i (y i) := by
    rw [Finset.prod_congr rfl fun i _ => embed_copy_scaled_polynomial hInput26 d r m (initialNumeratorDegree q s l m) h i, ← map_prod]
    congr 1
    simp [stageProduct2]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg0 : (0 : ℝ) ≤ betaWeightDiscount r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ initialNumeratorDegree q s l m := Nat.cast_nonneg _
  have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hPowDvdPow : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hSpanImageLe : ∀ i, Submodule.span (PrimeCoordinates.PrimeFieldClosure p) ((embedCopy p _ d r m i).toLinearMap '' S i) ≤
      weightAtMost p (constraintDepth d r m) _ 1 c := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (hInput26 p _ d r m k ρ i).2.2 1 c Q hQ.2.1)
  have hP := (prod_weight_bounds_mod_submodule (productRelationSpace p _ d r m k ρ)
    (fun i => Submodule.span (PrimeCoordinates.PrimeFieldClosure p) ((embedCopy p _ d r m i).toLinearMap '' S i))
    (fun i => embedCopy p _ d r m i (y i)) (β := c + betaWeightDiscount r s l m + κ + initialNumeratorDegree q s l m)
    (by linarith) (by linarith) (by linarith) hSpanImageLe hEmbedYMem
    (fun i => (hInput26 p _ d r m k ρ i).2.2 1 _ _ (hYMemResidue i)) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hProdSpanImageLe : ∏ i, Submodule.span (PrimeCoordinates.PrimeFieldClosure p) ((embedCopy p _ d r m i).toLinearMap '' S i) ≤
      constraintNullSubmodule p (PrimeCoordinates.PrimeFieldClosure p) d r m k ρ τ (stageThreshold d q r s l m κ τ) (stageVanishingOrder d q s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finsetProd] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    have hN : d * (initialVanishingOrder s l m + 2 * stageDegreeBound q r s l m κ) ≤ k := (Nat.mul_le_mul_left d hScaleAux).trans (hS.trans hk)
    refine prod_mem_constraint_null_one ρ τ _ _ (c := c) (γ₀ := γ₀) ?_ le_rfl g fun i => ?_
    · show (d : ℝ) * ((initialVanishingOrder s l m : ℕ) + c) ≤ k
      rw [hc]; exact_mod_cast hN
    · obtain ⟨Q, hQ, hQEq⟩ := hg (Finset.mem_univ i)
      rw [← hQEq]
      exact ⟨(hInput26 p _ d r m k ρ i).2.2 1 c Q hQ.2.1, (hInput26 p _ d r m k ρ i).2.2 τ γ₀ Q hQ.2.2,
        embed_copy_mem_lead_sup_relations hInput26 d r m k ρ i _ _ hQ.1⟩
  have hN : d * (2 * stageDegreeBound q r s l m κ + betaWeightDiscount r s l m + κ + initialNumeratorDegree q s l m) ≤ annihilatingPolynomialDegreeBound d q r s l m κ / 2 :=
    (Nat.mul_le_mul_left d hS2).trans ((Nat.mul_div_le_mul_div_assoc d _ 2).trans (Nat.div_le_div_right hS))
  have hR : (d : ℝ) * (c + betaWeightDiscount r s l m + κ + initialNumeratorDegree q s l m) ≤ ((annihilatingPolynomialDegreeBound d q r s l m κ / 2 : ℕ) : ℝ) := by
    rw [hc]; exact_mod_cast hN
  obtain ⟨u, hu, v, hWitness, huv⟩ := Submodule.mem_sup.1 hP
  rw [hF, ← huv]
  refine add_mem (mem_submodule_mul_of_le5 (hProdSpanImageLe.trans le_sup_left) (weight_at_most_mono20 ?_) hu)
    (mem_submodule_mul_of_le5 le_sup_right (weight_at_most_mono20 hR) hWitness)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hPowDvdPow) hR

end ArithmeticCore.Gadget.MonicPolynomialData
