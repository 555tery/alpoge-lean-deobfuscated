/- Reading edition
Bounds weights of products, polynomial evaluations and Frobenius lifts, then proves an
induction principle for membership in successive null spaces.
-/

module
public import P.Roth.P.ProductNullSpaceClosureSpecification

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2.ProductNullSpace
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {dep : σ → ℕ} {K : Type} [Field K] {ω : σ → ℝ}

theorem mem_weightAtMost_of_le {Q : CoordPolynomial K dep} {a b : ℝ} (hQ : Q ∈ weightAtMost p dep K ω a) (h : a ≤ b) :
    Q ∈ weightAtMost p dep K ω b :=
  mem_weightAtMost_iff.2 fun x hx => (mem_weightAtMost_iff.1 hQ x hx).trans h

theorem one_mem_weightAtMost_zero : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, map_zero]

theorem pow_mem_weightAtMost5 {Q : CoordPolynomial K dep} {a : ℝ} (hQ : Q ∈ weightAtMost p dep K ω a) (n : ℕ) :
    Q ^ n ∈ weightAtMost p dep K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_weightAtMost_zero
  | succ n ih =>
    rw [pow_succ]
    exact mem_weightAtMost_of_le (mul_mem_weightAtMost ih hQ) (le_of_eq (by push_cast; ring))

theorem prod_mem_weightAtMost_sum3 {ι : Type} (s : Finset ι) (f : ι → CoordPolynomial K dep) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ weightAtMost p dep K ω (a i)) : ∏ i ∈ s, f i ∈ weightAtMost p dep K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weightAtMost_zero
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_mem_weightAtMost2 {τ : Type} (y : τ → CoordPolynomial K dep) {w : ℝ} (hw : 0 ≤ w) (hy : ∀ v, y v ∈ weightAtMost p dep K ω w)
    (f : MvPolynomial τ K) : aeval y f ∈ weightAtMost p dep K ω (w * f.totalDegree) := by
  have e : aeval y f = ∑ a ∈ f.support, aeval y (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  have hmem : (a.prod fun i k => y i ^ k) ∈ weightAtMost p dep K ω (∑ i ∈ a.support, (a i : ℝ) * w) :=
    prod_mem_weightAtMost_sum3 _ _ _ fun i _ => pow_mem_weightAtMost5 (hy i) (a i)
  refine Submodule.smul_mem _ _ (mem_weightAtMost_of_le hmem ?_)
  have h1 := le_totalDegree ha
  rw [Finsupp.sum] at h1
  have hExponentSumLeDegree : (∑ i ∈ a.support, (a i : ℝ)) ≤ f.totalDegree := by exact_mod_cast h1
  have h2 : ∑ i ∈ a.support, (a i : ℝ) * w = w * ∑ i ∈ a.support, (a i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact mul_le_mul_of_nonneg_left hExponentSumLeDegree hw

end degrees

section placeEmbedding
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {K : Type} [Field K]
  {ω : σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
theorem frobeniusLift_X_mem_weightAtMost3 (l : σ) :
    wittFrobeniusSubstitution p (fun _ : σ => m + 1) K (X l) ∈ weightAtMost p (fun _ : σ => m + 1) K ω (ω l) := by
  have e : wittFrobeniusSubstitution p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [wittFrobeniusSubstitution, aeval_X, ← X_pow_eq_monomial]
    simp only [wittVariables, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
    rfl
  rw [e]
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l := by
    rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
    field_simp
  have hw := Finsupp.weight_single (fun v : CoordIndex (fun _ : σ => m + 1) => ω v.1.1 * coordWeight p v)
    (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : σ => m + 1) (p ^ m)
  rw [nsmul_eq_mul] at hw
  exact (hw.trans key).le

theorem frobeniusLift_eq_aeval : wittFrobeniusSubstitution p (fun _ : σ => m + 1) K = aeval fun l =>
    wittFrobeniusSubstitution p (fun _ : σ => m + 1) K (X l) :=
  algHom_ext fun l => by rw [aeval_X]

theorem frobeniusLift_C2 (c : K) : wittFrobeniusSubstitution p (fun _ : σ => m + 1) K (C c) = algebraMap K _ c := by
  rw [← (wittFrobeniusSubstitution p (fun _ : σ => m + 1) K).commutes c, MvPolynomial.algebraMap_eq]

theorem frobeniusLift_mem_weightAtMost {w : ℝ} (hw : 0 ≤ w) (hω : ∀ l, ω l ≤ w) (f : MvPolynomial σ K) :
    wittFrobeniusSubstitution p (fun _ : σ => m + 1) K f ∈ weightAtMost p (fun _ : σ => m + 1) K ω (w * f.totalDegree) := by
  rw [frobeniusLift_eq_aeval]
  exact aeval_mem_weightAtMost2 _ hw (fun v => mem_weightAtMost_of_le (frobeniusLift_X_mem_weightAtMost3 v) (hω v)) f

theorem frobeniusLift_rename_mem_weightAtMost {τ : Type} {w : ℝ} (hw : 0 ≤ w) (f : τ → σ) (hf : ∀ v, ω (f v) ≤ w)
    (P : MvPolynomial τ K) :
    wittFrobeniusSubstitution p (fun _ : σ => m + 1) K (rename f P) ∈ weightAtMost p (fun _ : σ => m + 1) K ω (w * P.totalDegree) := by
  rw [frobeniusLift_eq_aeval, aeval_rename]
  exact aeval_mem_weightAtMost2 _ hw (fun v => mem_weightAtMost_of_le (frobeniusLift_X_mem_weightAtMost3 (f v)) (hf v)) P

theorem frobeniusLift_mem_weight_one_of_degree_le (f : MvPolynomial σ K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    wittFrobeniusSubstitution p (fun _ : σ => m + 1) K f ∈ weightAtMost p (fun _ : σ => m + 1) K 1 (N : ℝ) := by
  refine mem_weightAtMost_of_le (frobeniusLift_mem_weightAtMost zero_le_one (fun _ => le_rfl) f) ?_
  rw [one_mul]
  exact_mod_cast hf

end placeEmbedding

section chain
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoordPolynomial K fun _ : ι => n}

theorem submodule_mul_mono {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P)
    (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem mem_null_succ_of_forall_mem2 {j : ℕ} {x : CoordPolynomial K fun _ : ι => n} (h1 : x ∈ weightAtMost p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weightAtMost p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U j) *
      weightAtMost p (fun _ : ι => n) K 1 k) :
    x ∈ ArithmeticCore.null p K n k rr τ γ U (j + 1) := by
  rw [ArithmeticCore.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem mem_null_succ_of_stage_induction {d levelStepCount : ℕ} (F : ℕ → CoordPolynomial K fun _ : ι =>
    n) (hd : 1 ≤ d) (hk : 2 * levelStepCount ≤ k)
    (h0 : F 0 ∈ (ArithmeticCore.null p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) * weightAtMost p (fun _ : ι =>
        n) K 1 (levelStepCount : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔
      Submodule.span K {F j}) * weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ))
    (hIndexWeightEq : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ weightAtMost p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ ArithmeticCore.null p K n k rr τ γ U (d + 1) := by
  have hStepCountLeK : (levelStepCount : ℝ) ≤ k := by exact_mod_cast (by omega : levelStepCount ≤ k)
  have h2 : (levelStepCount : ℝ) + levelStepCount ≤ k := by exact_mod_cast (by omega : levelStepCount + levelStepCount ≤ k)
  have hD : weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ) ≤ weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) :=
    fun _ hx => mem_weightAtMost_of_le hx hStepCountLeK
  have hWeightProductLe : weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ) * weightAtMost p (fun _ : ι =>
      n) K 1 (levelStepCount : ℝ) ≤
      weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) :=
    Submodule.mul_le.2 fun _ hQ _ hR => mem_weightAtMost_of_le (mul_mem_weightAtMost hQ hR) h2
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ ArithmeticCore.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjBound
      obtain ⟨hdPos, hdBound⟩ := hIndexWeightEq (j + 1) (by omega) hjBound
      refine mem_null_succ_of_forall_mem2 hdPos hdBound fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : relationSpace p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : ArithmeticCore.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1)) *
            weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (ArithmeticCore.null p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) * weightAtMost p (fun _ : ι =>
                  n) K 1 (levelStepCount : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ)
              ≤ (ArithmeticCore.null p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) * weightAtMost p (fun _ : ι =>
                  n) K 1 (levelStepCount : ℝ) *
                  weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ) := submodule_mul_mono hs0 le_rfl
            _ = (ArithmeticCore.null p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) * (weightAtMost p (fun _ : ι =>
                n) K 1 (levelStepCount : ℝ) *
                  weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := submodule_mul_mono (sup_le hC hB) hWeightProductLe
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact submodule_mul_mono hs1 hD
      have hSubmoduleProduct : (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ Submodule.span K {F j}) *
          weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1)) *
            weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (submodule_mul_mono hA hD) (submodule_mul_mono hB hD)) hF
      exact hSubmoduleProduct (hs j (by omega) f)
  exact key d hd le_rfl

end chain

end ArithmeticCore.Roth2.Subspace2.ProductNullSpace
