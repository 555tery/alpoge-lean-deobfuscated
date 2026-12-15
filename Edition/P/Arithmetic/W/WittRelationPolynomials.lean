/- Reading edition
Expresses the Witt relation family as evaluations of explicit polynomials den·X − num,
bounds their total degree by one more than the inputs, and proves monotonicity of square
thickenings in the threshold.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.SplitGadget

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {ι : Type}

theorem weightAtMost_mono14 {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p (fun _ : ι => n) K 1 γ ≤ weightAtMost p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem weightAtMost_mul_le (γ γ' : ℝ) :
    weightAtMost p (fun _ : ι => n) K 1 γ * weightAtMost p (fun _ : ι => n) K 1 γ' ≤ weightAtMost p (fun _ : ι => n) K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weightAtMost hx hy

theorem squareThickening_antitone {κ : Type} {t t' : ℝ} (h : t ≤ t') (k : ℕ) (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) :
    squareThickening p K n t' k r ≤ squareThickening p K n t k r :=
  Submodule.map_mono (inf_le_inf_right _ fun _ hQ => mem_weightedDegGeOne.2 fun a ha => h.trans (mem_weightedDegGeOne.1 hQ a ha))

theorem coeff_zero_pow10 {S : Type} [CommRing S] (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, WittVector.one_coeff_zero]
  | succ e ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem evalWittPolynomial_rename2 {σ τ S : Type} [CommRing S] [Algebra K S] (f : σ → τ) (x : τ → WittVector p S)
    (P : MvPolynomial σ (WittVector p K)) : evalWittPolynomial p K x (rename f P) = evalWittPolynomial p K (x ∘ f) P := by
  simp only [evalWittPolynomial, coe_eval₂Hom, eval₂_rename]

theorem evalWitt_X {σ S : Type} [CommRing S] [Algebra K S] (x : σ → WittVector p S) (l : σ) :
    evalWittPolynomial p K x (X l) = x l := by
  simp only [evalWittPolynomial, coe_eval₂Hom, eval₂_X]
end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β : Type}

def graphRelation2 (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (l : β) :
    MvPolynomial (α ⊕ β) (WittVector p K) :=
  rename Sum.inl den * X (Sum.inr l) - rename Sum.inl (num l)

theorem rel_eq_evalWitt_relationPoly (n : ℕ) (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) :
    rel p K n den num = fun l => evalWittPolynomial p K (wittVariables p _ K) (graphRelation2 den num l) := by
  funext l
  simp only [graphRelation2, map_sub, map_mul, evalWittPolynomial_rename2, evalWitt_X]
  rfl

theorem relationPoly_totalDegree_le {c : ℕ} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) :
    (graphRelation2 den num l).totalDegree ≤ c + 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans hden) 1
  · exact (totalDegree_rename_le _ _).trans ((hnum l).trans (Nat.le_succ c))
end

theorem field_point_ext_of_base_change : ArithmeticCore.UniformSelection.HasSmallRelation3.TaylorSpanEstimate := by
  intro hT p _ K _ _ n α β _ _ den num c e θ b A C Y I hn hden hnum hC hH hI
  classical
  obtain ⟨-, hTLeSq, hB2, -, -⟩ := hT p K n
  set M := Submodule.span K {x | ∃ I', indexWeight p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔
    relationSpace p K n b (rel p K n den num)
  have hMeasureZero : squareThickening p K n 1 b (rel p K n den num) = relationSpace p K n b (rel p K n den num) := rfl
  have key : ∀ J : WittMultiIndex fun _ : α ⊕ β => n, indexWeight p 1 J ≤ θ →
      D p K J (denominatorFrobeniusPower p K n den ^ e * A) ∈ M * weightAtMost p _ K 1 ((c + 2) * b : ℕ) := by
    intro J hIndexJ
    have h1 : D p K J (denominatorFrobeniusPower p K n den ^ e * A - C * Y) ∈ M * weightAtMost p _ K 1 ((c + 2) * b : ℕ) := by
      rw [rel_eq_evalWitt_relationPoly] at hH
      have := hTLeSq (graphRelation2 den num) (c + 1) b ((θ + 1 : ℕ) : ℝ) (b : ℝ) J _
        (relationPoly_totalDegree_le hden hnum) hH
      rw [← rel_eq_evalWitt_relationPoly] at this
      refine mul_le_mul' ?_ (weightAtMost_mono14 ?_) this
      · refine (squareThickening_antitone ?_ b _).trans (hMeasureZero.le.trans le_sup_right)
        push_cast
        linarith
      · push_cast
        linarith
    have h2 : D p K J (C * Y) ∈ M * weightAtMost p _ K 1 ((c + 2) * b : ℕ) := by
      rw [diff_mul]
      refine Submodule.sum_mem _ fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hdeg := multiIndexWeight_add (p := p) (1 : α ⊕ β → ℝ) q.1 q.2
      rw [hq] at hdeg
      have h0 := indexWeight_nonneg (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.1
      have hAtZero := indexWeight_nonneg (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.2
      rw [mul_comm (D p K q.1 C)]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span
        (show D p K q.2 Y ∈ {x | ∃ I', indexWeight p 1 I' ≤ θ ∧ x = D p K I' Y} from ⟨q.2, ?_, rfl⟩)))
        (weightAtMost_mono14 ?_ (deriv_mem_weightedDegLe q.1 hC))
      · linarith
      · have : (0 : ℝ) ≤ (c : ℝ) * b := by positivity
        push_cast
        nlinarith
    have := add_mem h1 h2
    rwa [map_sub, sub_add_cancel] at this
  have hDegreeEq : (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K)).totalDegree ≤ c * e :=
    (totalDegree_rename_le _ _).trans ((totalDegree_pow _ _).trans (by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right e hden))
  have hTruncEq3 : (evalWittPolynomial p K (wittVariables p (fun _ : α ⊕ β => n) K)
      (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K))).coeff 0 ^ p ^ (n - 1) =
      denominatorFrobeniusPower p K n (β := β) den ^ e := by
    rw [evalWittPolynomial_rename2, map_pow, coeff_zero_pow10, denominatorFrobeniusPower, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rfl
  have hB := (hB2 (rename Sum.inl (den ^ e)) (c * e) (θ + 1) A I hn hDegreeEq (by push_cast; linarith)).1
  rw [hTruncEq3, ← pow_mul] at hB
  have hSpan : Submodule.span K {x | ∃ I', indexWeight p 1 I' ≤ indexWeight p 1 I ∧ x = D p K I' (denominatorFrobeniusPower p K n den ^ e * A)} ≤
      M * weightAtMost p _ K 1 ((c + 2) * b : ℕ) :=
    Submodule.span_le.2 fun _ ⟨I', hI', hx⟩ => hx ▸ key I' (hI'.trans hI)
  refine ((mul_le_mul' hSpan le_rfl).trans ?_) hB
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((weightAtMost_mul_le _ _).trans (weightAtMost_mono14 (le_of_eq ?_)))
  push_cast
  ring

end ArithmeticCore.UniformSelection.HasSmallRelation3
