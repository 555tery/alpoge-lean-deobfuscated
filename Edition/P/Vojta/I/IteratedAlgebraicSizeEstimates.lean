/- Reading edition
Combines algebraic size bounds for field operations with growth iteration estimates to
control finite sums, products, polynomial evaluations and determinants.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta
namespace Size2
open MvPolynomial

variable {G : ℕ → ℕ}

private lemma bounded_mono86 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono86 h hb, he⟩

private lemma alg_of_size_intCast {τ K : Type} [CommRing K] (y : τ → K) {k : ℕ} (m : ℤ) (hk : 1 ≤ k)
    (hm : m.natAbs + 1 ≤ 2 ^ k) : AlgOfSize2 k y (m : K) := by
  classical
  refine ⟨X none - C m, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option τ) ℤ => p.coeff (Finsupp.single none 1)) h
    simp only [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; exact hk) (by rw [totalDegree_C]; omega))
  · have hs0 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hs : (X none - C m : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro a ha
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_C] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      simp only [not_or] at hc
      exact ha (by simp [Ne.symm hc.1, Ne.symm hc.2])
    refine (Finset.sum_le_sum_of_subset hs).trans ?_
    rw [Finset.sum_pair hs0]
    simp only [coeff_sub, coeff_X, coeff_C]
    simpa [hs0, hs0.symm, add_comm] using hm

private lemma add_two_le_growth (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private lemma growth_iterate_mono9 (hG : Good G) {k k' : ℕ} (h : k ≤ k') (g : ℕ) : G^[k] g ≤ G^[k'] g :=
  hG.1.monotone_iterate_of_le_map ((Nat.le_add_right g 2).trans (add_two_le_growth hG g)) h

private lemma alg_of_size_iterate_mono3 {E : IndependentParameterField} (hG : Good G) {g k k' : ℕ} {x : E.K} (h : k ≤ k')
    (hx : AlgOfSize2 (G^[k] g) E.y x) : AlgOfSize2 (G^[k'] g) E.y x :=
  alg_of_size_mono2 (growth_iterate_mono9 hG h g) hx

private lemma alg_of_size_add_iterate_succ (hA : ArithmeticSizeBounds G) {E : IndependentParameterField} {g k :
    ℕ} {a b : E.K} (ha : AlgOfSize2 (G^[k] g) E.y a)
    (hb : AlgOfSize2 (G^[k] g) E.y b) : AlgOfSize2 (G^[k + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

private lemma alg_of_size_mul_iterate (hA : ArithmeticSizeBounds G) {E : IndependentParameterField} {g k :
    ℕ} {a b : E.K} (ha : AlgOfSize2 (G^[k] g) E.y a)
    (hb : AlgOfSize2 (G^[k] g) E.y b) : AlgOfSize2 (G^[k + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

private lemma alg_of_size_inv_iterate (hA : ArithmeticSizeBounds G) {E : IndependentParameterField} {g k :
    ℕ} {a : E.K} (ha : AlgOfSize2 (G^[k] g) E.y a) :
    AlgOfSize2 (G^[k + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

private lemma alg_of_size_intCast_one_iterate (hG : Good G) (E : IndependentParameterField) {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize2 (G^[1] g) E.y (m : E.K) := by
  have h := add_two_le_growth hG g
  refine alg_of_size_intCast E.y m (by simp; omega) ?_
  have : 2 ^ (g + 2) ≤ 2 ^ G g := Nat.pow_le_pow_right (by norm_num) h
  simp only [Function.iterate_one]
  rw [pow_add] at this
  have := Nat.one_le_two_pow (n := g)
  omega

private lemma alg_of_size_multiset_prod (hA : ArithmeticSizeBounds G) (hG : Good G) {E : IndependentParameterField}
    {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, AlgOfSize2 g E.y (w l)) (S : Multiset ι) :
    AlgOfSize2 (G^[Multiset.card S + 1] g) E.y (S.map w).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using alg_of_size_intCast_one_iterate hG E (g := g) 1 Nat.one_le_two_pow
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact alg_of_size_mul_iterate hA (alg_of_size_iterate_mono3 hG (k := 0) (by omega) (hw a)) ih

private lemma alg_of_size_finset_sum (hA : ArithmeticSizeBounds G) (hG : Good G) {E : IndependentParameterField}
    {g T : ℕ} (hT : 1 ≤ T) {α : Type}
    (s : Finset α) (f : α → E.K) (hf : ∀ a ∈ s, AlgOfSize2 (G^[T] g) E.y (f a)) :
    AlgOfSize2 (G^[T + s.card] g) E.y (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using alg_of_size_iterate_mono3 hG hT (alg_of_size_intCast_one_iterate hG E (g := g) 0 (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact alg_of_size_add_iterate_succ hA (alg_of_size_iterate_mono3 hG (by omega) (hf a (by simp)))
      (ih fun b hb => hf b (by simp [hb]))

private lemma alg_of_size_aeval_iterate (hA : ArithmeticSizeBounds G) (hG : Good G) {E : IndependentParameterField}
    {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, AlgOfSize2 g E.y (w l)) (P : MvPolynomial ι ℤ) (hP : Bounded2 g P) :
    AlgOfSize2 (G^[g + 2 + 2 ^ g] g) E.y (aeval w P) := by
  classical
  have hcard : P.support.card ≤ 2 ^ g := by
    have := Finset.card_nsmul_le_sum P.support (fun a => (P.coeff a).natAbs) 1
      (fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha))
    simp only [smul_eq_mul, mul_one] at this
    exact this.trans hP.2
  rw [aeval_def, eval₂_eq]
  refine alg_of_size_iterate_mono3 hG (by omega) (alg_of_size_finset_sum hA hG (T := g + 2) (by omega) _ _ fun d hd => ?_)
  have hProdBound : ∏ i ∈ d.support, w i ^ d i = (d.toMultiset.map w).prod := by
    rw [Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
    simp [Finsupp.count_toMultiset]
  have hdeg : Multiset.card d.toMultiset ≤ g := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hd).trans hP.1
  have hc : (P.coeff d).natAbs ≤ 2 ^ g :=
    (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hP.2
  rw [hProdBound, eq_intCast]
  exact alg_of_size_mul_iterate hA (k := g + 1) (alg_of_size_iterate_mono3 hG (by omega) (alg_of_size_intCast_one_iterate hG E _ hc))
    (alg_of_size_iterate_mono3 hG (by omega) (alg_of_size_multiset_prod hA hG w hw _))

private lemma alg_of_size_det_iterate (hA : ArithmeticSizeBounds G) (hG : Good G) {E : IndependentParameterField}
    {g : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι E.K) (hcard : Fintype.card ι ≤ g) (hM : ∀ i j, AlgOfSize2 g E.y (M i j)) :
    AlgOfSize2 (G^[g + 2 + g.factorial] g) E.y M.det := by
  rw [Matrix.det_apply']
  refine alg_of_size_iterate_mono3 hG ?_ (alg_of_size_finset_sum hA hG (T := g + 2) (by omega) _ _ fun σ _ => ?_)
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.add_le_add_left (Nat.factorial_le hcard) _
  · have hs : ((Equiv.Perm.sign σ : ℤ)).natAbs ≤ 2 ^ g := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Nat.one_le_two_pow]
    rw [Finset.prod_eq_multiset_prod]
    refine alg_of_size_mul_iterate hA (k := g + 1) (alg_of_size_iterate_mono3 hG (by omega) (alg_of_size_intCast_one_iterate hG E _ hs))
      (alg_of_size_iterate_mono3 hG ?_ (alg_of_size_multiset_prod hA hG (fun i => M (σ i) i) (fun i => hM _ _) _))
    show Finset.univ.card + 1 ≤ g + 1
    rw [Finset.card_univ]
    omega

private lemma pow_and_factorial_bounds_le_growth_iterate (hG : Good G) (g : ℕ) : g + 4 + 2 ^ g ≤ G^[99] g ∧
    g + 2 + g.factorial ≤ G^[99] g := by
  have h2 : G (G g) ≤ G^[99] g := growth_iterate_mono9 hG (k := 2) (by norm_num) g
  have h1 := add_two_le_growth hG (G g)
  have h0 := hG.2 g
  have hq : (g + 2) ^ (g + 2) = (g + 2) ^ g * (g + 2) ^ 2 := pow_add _ _ _
  have hp : 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
  have hf : g.factorial ≤ (g + 2) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) _)
  have hg := Nat.lt_two_pow_self (n := g)
  have hB : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have hkBound5 : (g + 2) ^ 2 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.le_mul_of_pos_left _ hB
  have hkBound6 : (g + 2) ^ g * 4 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  generalize (g + 2) ^ g * (g + 2) ^ 2 = U at *
  generalize (g + 2) ^ g = B at *
  generalize 2 ^ g = T at *
  constructor <;> nlinarith

theorem extended_size_bounds_of_iterated_lift : QuotientDetBoundsOfArithmetic := by
  intro G G' hIndexJ hA
  have hG : Good G := hIndexJ.1
  have hfin : ∀ {E : IndependentParameterField} {g k : ℕ} {x : E.K}, k ≤ G^[99] g → AlgOfSize2 (G^[k] g) E.y x →
      AlgOfSize2 (G' g) E.y x :=
    fun hk hx => alg_of_size_mono2 ((growth_iterate_mono9 hG hk _).trans (hIndexJ.2 _)) hx
  intro E g ι
  constructor
  · rintro w x hw ⟨a, b, ha, hb, hNonneg6, hab⟩
    have hx : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ hNonneg6, one_mul]
    rw [hx]
    refine hfin (k := g + 2 + 2 ^ g + 2) (by have := (pow_and_factorial_bounds_le_growth_iterate hG g).1; omega) ?_
    exact alg_of_size_mul_iterate hA (alg_of_size_iterate_mono3 hG (by omega) (alg_of_size_aeval_iterate hA hG w hw a ha))
      (alg_of_size_inv_iterate hA (alg_of_size_aeval_iterate hA hG w hw b hb))
  · intro _ _ M hcard hM
    exact hfin (pow_and_factorial_bounds_le_growth_iterate hG g).2 (alg_of_size_det_iterate hA hG M hcard hM)

end Size2
end ArithmeticCore.V.Vojta
