/- Reading edition
Defines the difference code of two variables, computes its value, and shows equality of
two coordinates is definable with complexity bounded by the closure function at twice its
encoding.
-/

import P.Vojta.C.ComplexDefinabilityInterfaceStatements
noncomputable section
namespace ArithmeticCore.Vojta
namespace EqualityDefinability
open V.SchemeSetting2 SearchHeights2 Encodable

theorem prepend_zero2 {R : Type} (a : R) (x : ℕ → R) : prepend a x 0 = a := rfl
theorem prepend_succ2 {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : prepend a x (k + 1) = x k := rfl

theorem val_cons {R : Type} [CommRing R] (y : ℕ → R) (m : Bool × List ℕ) (p : SearchProcedure2) :
    SearchProcedure2.val y (m :: p) = (if m.1 then -1 else 1) * (m.2.map y).prod + SearchProcedure2.val y p := by
  simp only [SearchProcedure2.val, List.map_cons, List.sum_cons]

theorem map_val3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : ℕ → R) (p : SearchProcedure2) :
    f (SearchProcedure2.val y p) = SearchProcedure2.val (f ∘ y) p := by
  induction p with
  | nil => simp [SearchProcedure2.val]
  | cons m p ih =>
    rw [val_cons, val_cons, map_add, ih, map_mul, map_list_prod, List.map_map]
    congr 2
    split_ifs <;> simp

theorem nat_degree_val_le_of_linear (p : SearchProcedure2) (y : ℕ → Polynomial ℂ) (hy : ∀ i, (y i).natDegree ≤ 1) (B : ℕ)
    (hB : ∀ m ∈ p, m.2.length ≤ B) : (SearchProcedure2.val y p).natDegree ≤ B := by
  induction p with
  | nil => simp [SearchProcedure2.val]
  | cons m p ih =>
    rw [val_cons]
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (ih fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')))
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : ((if m.1 then -1 else 1 : Polynomial ℂ)).natDegree = 0 := by split_ifs <;> simp
    rw [h1, zero_add]
    refine (Polynomial.natDegree_list_prod_le _).trans ?_
    have := List.sum_le_length_nsmul ((m.2.map y).map Polynomial.natDegree) 1 (by
      simp only [List.mem_map]
      rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩
      exact hy i)
    simp only [List.length_map, smul_eq_mul, mul_one] at this
    exact this.trans (hB m List.mem_cons_self)

theorem finite_roots_and_ncard_le_encode (S : CodeSizeBounds) (p : SearchProcedure2) (x : ℕ → ℂ) (h : ∃ t, p.val (prepend t x) ≠ 0) :
    {t | p.val (prepend t x) = 0}.Finite ∧ {t | p.val (prepend t x) = 0}.ncard ≤ encode p := by
  let P : Polynomial ℂ := SearchProcedure2.val (prepend Polynomial.X fun k => Polynomial.C (x k)) p
  have heval : ∀ t, P.eval t = SearchProcedure2.val (prepend t x) p := by
    intro t
    have := map_val3 (Polynomial.evalRingHom t) (prepend Polynomial.X fun k => Polynomial.C (x k)) p
    rw [Polynomial.coe_evalRingHom] at this
    rw [this]
    congr 1
    funext i
    cases i <;> simp [prepend_zero2, prepend_succ2]
  have hP : P ≠ 0 := by
    rintro hP
    obtain ⟨t, ht⟩ := h
    exact ht (by rw [← heval, hP, Polynomial.eval_zero])
  have hdeg : P.natDegree ≤ encode p := nat_degree_val_le_of_linear p _ (fun i => by
      cases i
      · exact Polynomial.natDegree_X_le
      · simp [prepend_succ2]) _ fun m hm => ((S.code p).2 m hm).1
  have hsub : {t | SearchProcedure2.val (prepend t x) p = 0} ⊆ ↑P.roots.toFinset := fun t ht => by
    simp only [Set.mem_ofPred_eq] at ht
    simp [Polynomial.mem_roots hP, heval, ht]
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)

theorem satisfaction_iff_of_eq_below_encode2 (S : CodeSizeBounds) {E : List SearchProcedure2} {x x' : ℕ →
    ℂ} (h : ∀ i < encode E, x i = x' i) :
    HasAuxiliarySolution E x ↔ HasAuxiliarySolution E x' :=
  ⟨S.controlled_approx_of_same_point E x x' h, S.controlled_approx_of_same_point E x' x fun i hi => (h i hi).symm⟩

theorem IsBoundedDiophantine.mono' {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : IsBoundedDiophantine b R)
    (hb : b ≤ b') : IsBoundedDiophantine b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

theorem IsBoundedDiophantine.congr' {V : Type} {b : ℕ} {R S : (V → ℂ) → Prop} (h : IsBoundedDiophantine b R) (e : ∀ y, S y ↔ R y) :
    IsBoundedDiophantine b S :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE, fun y => (e y).trans (hR y)⟩

def diffCode : SearchProcedure2 := [(false, [0]), (true, [1])]

theorem val_diffCode {R : Type} [CommRing R] (f : ℕ → R) : SearchProcedure2.val f diffCode = f 0 - f 1 := by
  simp [SearchProcedure2.val, diffCode]
  ring

theorem definable_eq_coords (S : CodeSizeBounds) {G : ℕ → ℕ} (DominatesAckIterates : DefinabilityClosure G) {U : Type} (i j : U) :
    IsBoundedDiophantine (G (2 * encode diffCode)) fun z : U → ℂ => z i = z j := by
  let lowerUnit : ℕ → Option U := fun n => if n = 0 then some i else if n = 1 then some j else none
  refine IsBoundedDiophantine.congr' (DominatesAckIterates.zero U (SearchProcedure2.val (fun n =>
      (lowerUnit n).elim 0 (MvPolynomial.X : U → MvPolynomial U ℤ)) diffCode)
    (2 * encode diffCode) (S.polynomialSize3 U diffCode lowerUnit)) fun z => ?_
  rw [val_diffCode]
  simp [lowerUnit, sub_eq_zero]

end EqualityDefinability
end ArithmeticCore.Vojta
