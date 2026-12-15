/- Reading edition
Assembles computable Diophantine encodings for open systems, univariate root polynomials
with encoded coefficients and derived coordinate vectors, and proves that a polynomial
with nonzero leading coefficient has a complex root.
-/

import P.Vojta.C.ComplexDefinabilityInterfaceStatements

noncomputable section

namespace ArithmeticCore.Vojta.NegationClosureReduction

open V.SchemeSetting2 SearchHeights2

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem diophantineRel_congr {R S : α → (ℕ → ℂ) → Prop} (h : IsDiophantineRel R) (e : ∀ a x, S a x ↔ R a x) :
    IsDiophantineRel S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem decidableDiophantine_congr {R S : α → (ℕ → ℂ) → Prop} (h : IsDecidableDiophantine R) (e : ∀ a x, S a x ↔ R a x) :
    IsDecidableDiophantine S :=
  ⟨diophantineRel_congr h.1 e, diophantineRel_congr h.2 fun a x => not_congr (e a x)⟩

theorem interp_tree_congr {φ ψ : α → (ℕ → ℂ) → ℂ} (h : HasDefinableGraph φ) (e : ∀ a x, ψ a x = φ a x) : HasDefinableGraph ψ := by
  rwa [show ψ = φ from funext fun a => funext fun x => e a x]

theorem decidableDiophantine_reindex (T : AuxiliaryInputs) {R : β → (ℕ → ℂ) → Prop} (h : IsDecidableDiophantine R) {f : α → β}
    (hf : Computable f) {v : α × ℕ → ℕ} (hWitness : Computable v) :
    IsDecidableDiophantine fun a x => R (f a) fun i => x (v (a, i)) :=
  ⟨T.exElim.comp h.1 hf hWitness, T.exElim.comp h.2 hf hWitness⟩

theorem definable_zero_locus (T : AuxiliaryInputs) {φ : α → (ℕ → ℂ) → ℂ} (h : HasDefinableGraph φ) :
    IsDecidableDiophantine fun a x => φ a x = 0 :=
  decidableDiophantine_congr (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem interpTree_config_val (T : AuxiliaryInputs) {c : α → SearchProcedure2} (hc : Computable c) :
    HasDefinableGraph fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem interpTree_config_val_shift (T : AuxiliaryInputs) {c : α → SearchProcedure2} (hc : Computable c) :
    HasDefinableGraph fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

@[reducible] def SatisfiesLocallyClosedCode (q : List SearchProcedure2 × SearchProcedure2) (x : ℕ → ℂ) : Prop :=
    (∀ c ∈ q.1, c.val x = 0) ∧ q.2.val x ≠ 0

theorem decidableDiophantine_openSystem (T : AuxiliaryInputs) : IsDecidableDiophantine fun (q :
    List SearchProcedure2 × SearchProcedure2) x => SatisfiesLocallyClosedCode q x := by
  have h0 : IsDecidableDiophantine fun (p : (List SearchProcedure2 × SearchProcedure2) × SearchProcedure2) x => p.2.val x = 0 :=
    definable_zero_locus T (interpTree_config_val T Computable.snd)
  have h1 := (T.term.preimage3 h0 (l := fun q : List SearchProcedure2 × SearchProcedure2 => q.1) Computable.fst).1
  have h2 := T.term.not (definable_zero_locus T (interpTree_config_val T (c :=
      fun q : List SearchProcedure2 × SearchProcedure2 => q.2) Computable.snd))
  exact decidableDiophantine_congr (T.term.and h1 h2) fun q x => Iff.rfl

abbrev FiberChartCode : Type := List SearchProcedure2 × List SearchProcedure2 × List SearchProcedure2 × SearchProcedure2 × ℕ

abbrev LocallyClosedCode : Type := List SearchProcedure2 × SearchProcedure2

abbrev AtlasCode : Type := List FiberChartCode × List LocallyClosedCode

theorem computable_equations : Computable fun p : FiberChartCode => p.1 := Computable.fst
theorem computable_lowerCoeffs : Computable fun p : FiberChartCode => p.2.1 := Computable.fst.comp Computable.snd
theorem computable_coordNumerators : Computable fun p : FiberChartCode => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
theorem computable_leadingCoeff : Computable fun p : FiberChartCode => p.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
theorem computable_degree : Computable fun p : FiberChartCode => p.2.2.2.2 :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))

def evalFiberPolynomial (p : FiberChartCode) (z : ℕ → ℂ) : ℂ := p.2.2.2.1.val (fun i => z (i + 1)) * z 0 ^ (p.2.2.2.2 + 1) +
  ((List.range (p.2.2.2.2 + 1)).map fun i => (p.2.1.getD i []).val (fun i => z (i + 1)) * z 0 ^ i).sum

def chartCoordinates3 (p : FiberChartCode) (z : ℕ → ℂ) : ℕ → ℂ :=
  interleave6 (fun i => z (i + 1)) fun j => (p.2.2.1.getD j []).val z / p.2.2.2.1.val fun i => z (i + 1)

@[reducible] def IsChartCounterexample (E : α → List SearchProcedure2) (q : α × FiberChartCode) (z : ℕ → ℂ) : Prop :=
  SatisfiesLocallyClosedCode (q.2.1, q.2.2.2.2.1) (fun i => z (i + 1)) ∧ evalFiberPolynomial q.2 z = 0 ∧
      ∃ c ∈ E q.1, c.val (chartCoordinates3 q.2 z) ≠ 0

theorem interpTree_rootPoly (T : AuxiliaryInputs) : HasDefinableGraph fun (p : FiberChartCode) z => evalFiberPolynomial p z := by
  have hθ : HasDefinableGraph fun (_ : FiberChartCode) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have hInt2 : HasDefinableGraph fun (_ : FiberChartCode × ℕ) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have hs : HasDefinableGraph fun (pi : FiberChartCode × ℕ) (z : ℕ → ℂ) =>
      (pi.1.2.1.getD pi.2 []).val (fun i => z (i + 1)) * z 0 ^ pi.2 :=
    T.term.mul (interpTree_config_val_shift T ((Primrec.list_getD []).to_comp.comp (computable_lowerCoeffs.comp
        Computable.fst) Computable.snd))
      (T.term.pow hInt2 Computable.snd)
  have hsum := T.term.sum hs (l := fun p : FiberChartCode => List.range (p.2.2.2.2 + 1))
    (Primrec.list_range.to_comp.comp (Computable.succ.comp computable_degree))
  exact T.term.add (T.term.mul (interpTree_config_val_shift T computable_leadingCoeff) (T.term.pow hθ
      (Computable.succ.comp computable_degree))) hsum

theorem interpTree_coordinates (T : AuxiliaryInputs) : HasDefinableGraph fun (pj : FiberChartCode × ℕ) z =>
    chartCoordinates3 pj.1 z pj.2 := by
  have hb : ComputablePred fun pj : FiberChartCode × ℕ => pj.2 % 2 = 0 :=
    (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0)).computablePred
  have hA : HasDefinableGraph fun (pj : FiberChartCode × ℕ) (z : ℕ → ℂ) => z (pj.2 / 2 + 1) :=
    T.term.var (Computable.succ.comp (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))
  have hB : HasDefinableGraph fun (pj : FiberChartCode × ℕ) (z : ℕ → ℂ) =>
      (pj.1.2.2.1.getD (pj.2 / 2) []).val z / pj.1.2.2.2.1.val fun i => z (i + 1) :=
    T.term.div (interpTree_config_val T ((Primrec.list_getD []).to_comp.comp (computable_coordNumerators.comp Computable.fst)
      (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))) (interpTree_config_val_shift T
          (computable_leadingCoeff.comp Computable.fst))
  exact interp_tree_congr (T.term.ite hb hA hB) fun pj z => rfl

theorem diophantine_witnessCondition (T : AuxiliaryInputs) {E : α → List SearchProcedure2} (hE : Computable E) :
    IsDiophantineRel fun (q : α × FiberChartCode) z => IsChartCounterexample E q z := by
  have h1 : IsDiophantineRel fun (q : α × FiberChartCode) (z : ℕ → ℂ) => SatisfiesLocallyClosedCode (q.2.1,
      q.2.2.2.2.1) fun i => z (i + 1) :=
    T.exElim.comp (decidableDiophantine_openSystem T).1 (f := fun q : α × FiberChartCode => (q.2.1, q.2.2.2.2.1))
      ((computable_equations.comp Computable.snd).pair (computable_leadingCoeff.comp Computable.snd))
      (v := fun linForm2 : (α × FiberChartCode) × ℕ => linForm2.2 + 1) (Computable.succ.comp Computable.snd)
  have h2 : IsDiophantineRel fun (q : α × FiberChartCode) (z : ℕ → ℂ) => evalFiberPolynomial q.2 z = 0 :=
    (definable_zero_locus T (T.term.comp (interpTree_rootPoly T) (f := fun q : α × FiberChartCode => q.2) Computable.snd
      (v := fun linForm2 : (α × FiberChartCode) × ℕ => linForm2.2) Computable.snd)).1
  have hWitness : HasDefinableGraph fun (qc : (α × FiberChartCode) × SearchProcedure2) (z : ℕ → ℂ) =>
      qc.2.val (chartCoordinates3 qc.1.2 z) :=
    T.term.val (c := fun qc : (α × FiberChartCode) × SearchProcedure2 => qc.2) Computable.snd
      (φ := fun (searchInput2 : ((α × FiberChartCode) × SearchProcedure2) × ℕ) z => chartCoordinates3 searchInput2.1.1.2 z searchInput2.2)
      (T.term.comp (interpTree_coordinates T) (f := fun searchInput2 : ((α × FiberChartCode) × SearchProcedure2) × ℕ =>
          (searchInput2.1.1.2, searchInput2.2))
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
        (v := fun p : (((α × FiberChartCode) × SearchProcedure2) × ℕ) × ℕ => p.2) Computable.snd)
  have h3 : IsDiophantineRel fun (q : α × FiberChartCode) (z : ℕ → ℂ) => ∃ c ∈ E q.1, c.val (chartCoordinates3 q.2 z) ≠ 0 :=
    T.exElim.any (R := fun (qc : (α × FiberChartCode) × SearchProcedure2) z => qc.2.val (chartCoordinates3 qc.1.2 z) ≠ 0)
      (T.term.not (definable_zero_locus T hWitness)).1 (hE.comp Computable.fst)
  exact diophantineRel_congr (T.exElim.and h1 (T.exElim.and h2 h3)) fun q z => Iff.rfl

theorem prepend_head_tail (z : ℕ → ℂ) : prepend (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem list_range_sum_eq_finset (g : ℕ → ℂ) (m : ℕ) : ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

open Polynomial in
theorem exists_root_of_leading_ne_zero (d : ℂ) (hd : d ≠ 0) (w : ℕ → ℂ) (n : ℕ) :
    ∃ θ : ℂ, d * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => w i * θ ^ i).sum = 0 := by
  let f : ℂ[X] := C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)
  have h1 : (C d * X ^ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := degree_C_mul_X_pow _ hd
  have h2 : (∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree < (C d * X ^ (n + 1)).degree := by
    rw [h1]; exact degree_sum_fin_lt (fun i : Fin (n + 1) => w i)
  have hdeg : 0 < f.degree := by
    change 0 < (C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree
    rw [degree_add_eq_left_of_degree_lt h2, h1]
    exact_mod_cast Nat.succ_pos n
  obtain ⟨θ, hθ⟩ := Complex.exists_root hdeg
  refine ⟨θ, ?_⟩
  have h := hθ.eq_zero
  simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum] at h
  rw [list_range_sum_eq_finset, ← h, Fin.sum_univ_eq_sum_range (fun i => w i * θ ^ i)]

end ArithmeticCore.Vojta.NegationClosureReduction
