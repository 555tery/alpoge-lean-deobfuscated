/- Reading edition
Proves that unsatisfiability over ℂ of a computable list of encoded integer polynomials is
recursively enumerable, proves nonvanishing on algebraically independent coordinate
tuples, and assembles the resulting definability-to-enumerability package.
-/

import P.Arithmetic.E.EmptinessSemidecisionHelpers

namespace ArithmeticCore.SearchHeights2

namespace EmptinessStep

open MvPolynomial V.SchemeSetting2

theorem code_val_eq_aeval {σ : Type} (y : ℕ → MvPolynomial σ ℤ) (p : SearchProcedure2) :
    p.val y = aeval y (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [SearchProcedure2.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem list_getD_mem_of_lt {β : Type} {l : List β} {i : ℕ} (d : β) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem rePred_unsatisfiable_poly_system (hC : SignedPolynomialCorrectness) (hCMul : PolyFamilyClosure) (hXBound5 :
    REPredClosure) {α : Type} [Primcodable α]
    {E : α → List SearchProcedure2} (hE : Computable E) :
    REPred fun a => ∀ z : ℕ → ℂ, ∃ c ∈ E a, c.val z ≠ 0 := by
  have hP : ComputablePred fun b : α × (ℕ × List SearchProcedure2) =>
      ∑ i ∈ Finset.range (E b.1).length, (b.2.2.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) *
        ((E b.1).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) = ((b.2.1 + 1 : ℕ) : MvPolynomial ℕ ℤ) := by
    refine (hCMul.isZero (hCMul.sub (hCMul.sum (Computable.list_length.comp (hE.comp .fst))
      (hCMul.mul
        (p := fun q : (α × (ℕ × List SearchProcedure2)) × ℕ => (q.1.2.2.getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        (q := fun q : (α × (ℕ × List SearchProcedure2)) × ℕ => ((E q.1.1).getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        ⟨fun q => q.1.2.2.getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp .fst)) .snd, fun _ => rfl⟩
        ⟨fun q => (E q.1.1).getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (hE.comp (Computable.fst.comp .fst)) .snd, fun _ => rfl⟩))
      (hCMul.sum (n := fun b : α × (ℕ × List SearchProcedure2) => b.2.1 + 1)
        (Computable.succ.comp (Computable.fst.comp .snd))
        (hCMul.int (f := fun _ : (α × (ℕ × List SearchProcedure2)) × ℕ => (1 : ℤ)) (Computable.const 1))))).of_eq
      fun b => ?_
    simp [sub_eq_zero]
  refine (hXBound5.ex hP.to_re).of_eq fun a => ?_
  constructor
  · rintro ⟨⟨e, G⟩, hb⟩ z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    have h0 := congrArg (aeval z) hb
    simp only [map_sum, map_mul, map_natCast] at h0
    have hs : ∑ i ∈ Finset.range (E a).length, aeval z ((G.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) *
        aeval z (((E a).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [← val_eq_aeval_val_X z ((E a).getD i []), hz _ (list_getD_mem_of_lt _ (Finset.mem_range.1 hi)), mul_zero]
    rw [hs] at h0
    exact Nat.cast_add_one_ne_zero e (by push_cast at h0; exact h0.symm)
  · intro hz
    have hF : ∀ z : ℕ → ℂ, ∃ i : Fin (E a).length,
        aeval z (((E a)[i]).val (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 := by
      intro z
      obtain ⟨c, hc, hNonzero⟩ := hz z
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨i, hi⟩, by rwa [← val_eq_aeval_val_X]⟩
    obtain ⟨d, hd, g, hg⟩ := exists_nat_combination_of_no_common_zero _ hF
    choose r hr using fun i => (hC [] []).2.2.2.2.2.2 (g i)
    refine ⟨(d - 1, List.ofFn r), ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hd, Finset.sum_range, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, (hr i).1,
      List.getD_eq_getElem _ _ i.isLt]
    rfl

theorem code_val_ne_zero_of_algIndep (T : List ℕ) (D : SearchProcedure2) (x : ℕ → ℂ) (hg : SelectedAlgebraicIndependent T x)
    (hD : D.val (selectCoordinates (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0) : D.val (selectCoordinates T x) ≠ 0 := by
  let g : ℕ → MvPolynomial (Fin T.length) ℤ := fun l => if h : l < T.length then X ⟨l, h⟩ else 0
  let Q := aeval g (D.val (X : ℕ → MvPolynomial ℕ ℤ))
  have hQ : rename Fin.val Q = D.val (selectCoordinates (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    rw [code_val_eq_aeval (selectCoordinates (List.range T.length) X)]
    change ((rename Fin.val).comp (aeval g)) _ = _
    rw [comp_aeval]
    congr 2
    funext l
    rw [representativeOrZero_eq_dite]
    simp only [g, List.length_range, List.getElem_range]
    split_ifs <;> simp
  have hVal2 : D.val (selectCoordinates T x) = aeval (fun l : Fin T.length => x (T.get l)) Q := by
    rw [val_eq_aeval_val_X (selectCoordinates T x)]
    simp only [Q]
    rw [aeval_eq_bind₁ g, aeval_bind₁]
    congr 2
    funext l
    rw [representativeOrZero_eq_dite]
    simp only [g]
    split_ifs <;> simp
  intro h0
  have hQNonneg : Q ≠ 0 := by
    rintro h
    apply hD
    rw [← hQ, h, map_zero]
  have : map (algebraMap ℤ ℚ) Q = 0 :=
    (algebraicIndependent_iff.1 hg) _ (by rw [aeval_map_algebraMap, ← hVal2, h0])
  exact hQNonneg (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [this, map_zero]))

end EmptinessStep

open MvPolynomial V.SchemeSetting2 EmptinessStep in
theorem definable_unsat_re_package : EmptinessStep := by
  intro hC hCMul hXBound5 hDL hSearchBound hRegularBound α _ R hR
  obtain ⟨E, hE, hRE⟩ := hR
  refine ⟨(rePred_unsatisfiable_poly_system hC hCMul hXBound5 hE).of_eq fun a => ?_, fun T hT => ?_⟩
  · rw [forall_exists_nonzero_iff_unsat]
    exact forall_congr' fun x => not_congr (hRE a x).symm
  · have h1 : IsDiophantineRel fun (b : α × SearchProcedure2) x => R b.1 x :=
      hDL.comp (f := Prod.fst) (v := fun p => p.2) ⟨E, hE, hRE⟩ .fst .snd
    have h2 : IsDiophantineRel fun (b : α × SearchProcedure2) (x : ℕ → ℂ) => ¬ aeval x (aeval
        (fun l => selectCoordinates (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ))) = 0 :=
      (hDL.zero (computable_select_substitution hCMul hT)).2
    obtain ⟨E', hEPrime, hEPrimeSpec5⟩ := hDL.and h1 h2
    have hB : ComputablePred fun b : α × SearchProcedure2 =>
        ¬ aeval (fun l => selectCoordinates (List.range (T b.1).length) (X : ℕ → MvPolynomial ℕ ℤ) l)
          (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      (hCMul.isZero (computable_select_substitution hCMul (T := fun a => List.range (T a).length)
        (Primrec.list_range.to_comp.comp (Computable.list_length.comp hT)))).not
    refine (hXBound5.ex (hXBound5.and hB.to_re (rePred_unsatisfiable_poly_system hC hCMul hXBound5 hEPrime))).of_eq fun a => ?_
    simp only [forall_exists_nonzero_iff_unsat, ← hEPrimeSpec5, not_and, not_not, aeval_select_substitution]
    constructor
    · rintro ⟨D, hD, hWitness⟩ x hx hg
      exact code_val_ne_zero_of_algIndep (T a) D x hg (by rwa [code_val_eq_aeval]) (hWitness x hx)
    · intro h
      obtain ⟨D, hD1, hBoundD⟩ := hRegularBound (E a) (T a) fun x hs hg => h x ((hRE a x).2 hs) hg
      exact ⟨D, by rwa [code_val_eq_aeval] at hD1, fun x hx => hBoundD x ((hRE a x).1 hx)⟩

end ArithmeticCore.SearchHeights2
