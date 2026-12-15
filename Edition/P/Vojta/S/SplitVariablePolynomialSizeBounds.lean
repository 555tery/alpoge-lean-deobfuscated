/- Reading edition
Establishes coefficient sum and product bounds for integer polynomials and shows that
separating two variable families preserves bounds on extracted coefficients.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2.SpanBounds
open MvPolynomial

variable {σ α β : Type}

def coeffL1Norm9 (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

theorem coeff_abs_sum_eq_sum_of_support_subset4 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffL1Norm9 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem coeffL1Norm_add_le3 (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm9 (P + Q) ≤ coeffL1Norm9 P + coeffL1Norm9 Q := by
  classical
  rw [coeff_abs_sum_eq_sum_of_support_subset4 support_add,
    coeff_abs_sum_eq_sum_of_support_subset4 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_abs_sum_eq_sum_of_support_subset4 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

theorem coeff_abs_sum_monomial5 (m : σ →₀ ℕ) (c : ℤ) : coeffL1Norm9 (monomial m c) = c.natAbs := by
  classical
  rw [coeff_abs_sum_eq_sum_of_support_subset4 support_monomial_subset]
  simp

theorem coeffL1Norm_mul_le2 (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm9 (P * Q) ≤ coeffL1Norm9 P * coeffL1Norm9 Q := by
  have hsum : ∀ (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → MvPolynomial σ ℤ),
      coeffL1Norm9 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1Norm9 (f i) :=
    Finset.le_sum_of_subadditive _ (by simp [coeffL1Norm9]) coeffL1Norm_add_le3
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (hsum _ _).trans ?_
  rw [coeffL1Norm9, coeffL1Norm9, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (hsum _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  simp [coeff_abs_sum_monomial5, Int.natAbs_mul]

theorem coeff_abs_sum_one2 : coeffL1Norm9 (1 : MvPolynomial σ ℤ) = 1 := by
  simpa using coeff_abs_sum_monomial5 (0 : σ →₀ ℕ) 1

theorem bounded_mono91 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem bounded_one : Bounded2 0 (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem bounded_mul46 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1), (coeffL1Norm_mul_le2 P Q).trans <| by
    rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2⟩

theorem bounded_finset_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {e : ℕ}
    (h : ∀ i ∈ s, Bounded2 e (f i)) : Bounded2 (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact bounded_mul46 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem coeff_coeff_sum_alg_equiv6 (R : MvPolynomial (α ⊕ β) ℤ) (m : α →₀ ℕ) (n : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff m).coeff n = R.coeff (Finsupp.sumElim m n) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial k r =>
    obtain ⟨⟨k₁, k₂⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective k
    simp only [sumAlgEquiv, monomial, AlgEquiv.trans_apply,
      Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply, AddMonoidAlgebra.lsingle_apply,
      AddMonoidAlgebra.domCongr_single, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
      AddMonoidAlgebra.curryAlgEquiv_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h₁ : k₁ = m
    · subst h₁
      by_cases h₂ : k₂ = n
      · simp [h₂]
      · have h : Finsupp.sumElim k₁ k₂ ≠ Finsupp.sumElim k₁ n := fun h => h₂ <| by
          ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
        simp [h, h₂]
    · have h : Finsupp.sumElim k₁ k₂ ≠ Finsupp.sumElim m n := fun h => h₁ <| by
        ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
      simp [h, h₁]
  | add p q hp hq => simp [hp, hq]

theorem sum_exponents_sum_elim (m : α →₀ ℕ) (n : β →₀ ℕ) :
    ((Finsupp.sumElim m n).sum fun _ e => e) = (m.sum fun _ e => e) + n.sum fun _ e => e := by
  rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]

theorem bounded_coeff_sum_alg_equiv6 {g : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : Bounded2 g R)
    (m : α →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ α β R).coeff m) := by
  classical
  set p := (sumAlgEquiv ℤ α β R).coeff m
  have hmem : ∀ n ∈ p.support, Finsupp.sumElim m n ∈ R.support := fun n hn => by
    rw [mem_support_iff, ← coeff_coeff_sum_alg_equiv6]; exact mem_support_iff.mp hn
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · refine le_trans ?_ ((le_totalDegree (hmem n hn)).trans hR.1)
    rw [sum_exponents_sum_elim]; exact Nat.le_add_left _ _
  · refine le_trans ?_ hR.2
    have hinj : Set.InjOn (Finsupp.sumElim m) (p.support : Set (β →₀ ℕ)) := fun a _ b _ h => by
      ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    calc coeffL1Norm9 p = ∑ n ∈ p.support.image (Finsupp.sumElim m), (R.coeff n).natAbs := by
          rw [Finset.sum_image hinj]; simp [coeffL1Norm9, p]
      _ ≤ coeffL1Norm9 R := Finset.sum_le_sum_of_subset (by
          intro k hk; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk; exact hmem n hn)

theorem aeval_sumAlgEquiv_map {L K : Type} [CommRing L] [CommRing K] [Algebra L K] (u : α → K)
    (v : β → L) (R : MvPolynomial (α ⊕ β) ℤ) :
    aeval u (map (aeval (R := ℤ) v : MvPolynomial β ℤ →+* L) (sumAlgEquiv ℤ α β R)) =
      aeval (Sum.elim u (algebraMap L K ∘ v)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

end ArithmeticCore.V.Vojta.Size2.SpanBounds
