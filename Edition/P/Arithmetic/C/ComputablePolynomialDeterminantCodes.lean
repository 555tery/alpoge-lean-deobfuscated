/- Reading edition
Constructs computable polynomial codes for variable renaming, substitution, and
determinants, verifying determinant evaluation by recursive expansion along the first
column.
-/

import P.Arithmetic.C.ComputableDefinabilityFramework
import P.Vojta.P.PrimitiveRecursiveCertificateChecker
import P.AdditionalResults.C.ComputableFunctionClosureRules

noncomputable section

namespace ArithmeticCore.SearchHeights2.PolyClosureStep

open MvPolynomial V.SchemeSetting2
open private primrec_polynomial_sub primrec_polynomial_mul primrec_polynomial_pderiv primrec_polynomial_is_zero from
  P.Vojta.P.PrimitiveRecursiveCertificateChecker

variable {α : Type} [Primcodable α]

def constOne2 : SearchProcedure2 := [(false, [])]

def renameVars (f : ℕ → ℕ) (c : SearchProcedure2) : SearchProcedure2 := c.map fun m => (m.1, m.2.map f)

def listProd (L : List ℕ) (d : ℕ → SearchProcedure2) : SearchProcedure2 := L.foldr (fun i acc => SearchProcedure2.mul (d i) acc) constOne2

def substitute (c : SearchProcedure2) (d : ℕ → SearchProcedure2) : SearchProcedure2 := c.flatMap fun m => SearchProcedure2.mul [(m.1, [])] (listProd m.2 d)

def minorVarIndex (i k : ℕ) : ℕ :=
  Nat.pair ((Nat.unpair k).1 + min ((Nat.unpair k).1 + 1 - i) 1) ((Nat.unpair k).2 + 1)

def detExpansionStep (n : ℕ) (c : SearchProcedure2) : SearchProcedure2 :=
  (List.range (n + 1)).flatMap fun i => SearchProcedure2.mul [(Nat.bodd i, [Nat.pair i 0])] (renameVars (minorVarIndex i) c)

def detCode : ℕ → SearchProcedure2
  | 0 => constOne2
  | n + 1 => detExpansionStep n (detCode n)

def genericMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial ℕ ℤ) := Matrix.of fun i j => X (Nat.pair i j)

theorem val_append {R : Type} [CommRing R] (x : ℕ → R) (p q : SearchProcedure2) :
    SearchProcedure2.val x (p ++ q) = SearchProcedure2.val x p + SearchProcedure2.val x q := by
  simp [SearchProcedure2.val]

theorem val_flatMap {β R : Type} [CommRing R] (x : ℕ → R) (L : List β) (g : β → SearchProcedure2) :
    SearchProcedure2.val x (L.flatMap g) = (L.map fun b => SearchProcedure2.val x (g b)).sum := by
  induction L with
  | nil => simp [SearchProcedure2.val]
  | cons b L ih => rw [List.flatMap_cons, val_append, ih, List.map_cons, List.sum_cons]

theorem val_singleton {R : Type} [CommRing R] (x : ℕ → R) (b : Bool) (l : List ℕ) :
    SearchProcedure2.val x [(b, l)] = (if b then -1 else 1) * (l.map x).prod := by
  simp [SearchProcedure2.val]

theorem val_constOne2 {R : Type} [CommRing R] (x : ℕ → R) : SearchProcedure2.val x constOne2 = 1 := by
  simp [constOne2, SearchProcedure2.val]

theorem val_rename_vars {R : Type} [CommRing R] (x : ℕ → R) (f : ℕ → ℕ) (c : SearchProcedure2) :
    SearchProcedure2.val x (renameVars f c) = SearchProcedure2.val (fun i => x (f i)) c := by
  simp [SearchProcedure2.val, renameVars, Function.comp_def]

theorem range_map_sum_eq_finset_sum {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem range_map_prod_eq_finset_prod {M : Type} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.prod_range_succ, ih]

theorem neg_one_pow_eq_bodd_sign (i : ℕ) : ((-1 : MvPolynomial ℕ ℤ) ^ i) = if Nat.bodd i then -1 else 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ih, Nat.bodd_succ]; cases Nat.bodd i <;> simp

theorem succ_above_val_eq_add_min {n : ℕ} (i : Fin (n + 1)) (i' : Fin n) :
    (i.succAbove i' : ℕ) = (i' : ℕ) + min ((i' : ℕ) + 1 - (i : ℕ)) 1 := by
  rcases lt_or_ge (i' : ℕ) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp only [Fin.val_castSucc]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp only [Fin.val_succ]
    omega

section Laws

variable (hC : SignedPolynomialCorrectness)
include hC

theorem ev_append (p q : SearchProcedure2) : SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (p ++ q) = SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p + SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).1

theorem val_X_sub (p q : SearchProcedure2) : SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (p.sub2 q) = SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p - SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.1

theorem val_X_mul (p q : SearchProcedure2) : SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p * SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.2.1

theorem ev_pderiv (p : SearchProcedure2) (l : ℕ) : SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (p.partialDerivative l) = pderiv l (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p) := (hC p p).2.2.2.1 l

theorem isZero_iff_val_X_eq_zero (p : SearchProcedure2) : p.isZero2 = true ↔ SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := (hC p p).2.2.2.2.1

theorem val_eq_aeval_val_X {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure2) : p.val x = aeval x (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hC p p).2.2.2.2.2.1 R x

theorem ev_rename_vars (f : ℕ → ℕ) (c : SearchProcedure2) : SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (renameVars f c) = rename f (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) c) := by
  rw [val_rename_vars, val_eq_aeval_val_X hC, ← aeval_X_left_apply (rename f _), aeval_rename]
  rfl

theorem ev_list_prod (L : List ℕ) (d : ℕ → SearchProcedure2) :
    SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (listProd L d) = (L.map fun i => SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod := by
  induction L with
  | nil => simp [listProd, val_constOne2]
  | cons i L ih =>
    rw [listProd, List.foldr_cons, val_X_mul hC, ← listProd, ih, List.map_cons, List.prod_cons]

theorem ev_substitute (c : SearchProcedure2) (d : ℕ → SearchProcedure2) :
    SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (substitute c d) = SearchProcedure2.val (fun i => SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)) c := by
  rw [substitute, val_flatMap]
  change _ = (c.map fun m => (if m.1 then -1 else 1) *
    (m.2.map fun i => SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod).sum
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [val_X_mul hC, ev_list_prod hC, val_singleton]
  simp

theorem ev_det_code (n : ℕ) : SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (detCode n) = (genericMatrix n).det := by
  induction n with
  | zero => simp [detCode, val_constOne2, genericMatrix]
  | succ n ih =>
    rw [detCode, detExpansionStep, val_flatMap, range_map_sum_eq_finset_sum, ← Fin.sum_univ_eq_sum_range, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : (genericMatrix (n + 1)).submatrix i.succAbove Fin.succ = (rename (minorVarIndex i)).mapMatrix (genericMatrix n) := by
      ext i' j'
      simp [genericMatrix, minorVarIndex, succ_above_val_eq_add_min]
    rw [val_X_mul hC, val_singleton, ev_rename_vars hC, ih, hsub, ← AlgHom.map_det, neg_one_pow_eq_bodd_sign]
    simp [genericMatrix]

end Laws

section Computable

variable {γ : Type} [Primcodable γ]

@[fun_prop] theorem computable_sub3 {f g : γ → SearchProcedure2} (hf : Computable f) (hg : Computable g) :
    Computable fun a => SearchProcedure2.sub2 (f a) (g a) := primrec_polynomial_sub.to_comp.comp hf hg

@[fun_prop] theorem computable_mul6 {f g : γ → SearchProcedure2} (hf : Computable f) (hg : Computable g) :
    Computable fun a => SearchProcedure2.mul (f a) (g a) := primrec_polynomial_mul.to_comp.comp hf hg

@[fun_prop] theorem computable_nat_bodd {f : γ → ℕ} (hf : Computable f) : Computable fun a => Nat.bodd (f a) :=
  Primrec.nat_bodd.to_comp.comp hf

theorem computable_polynomial_is_zero : Computable SearchProcedure2.isZero2 := primrec_polynomial_is_zero.to_comp

theorem computable_polynomial_pderiv : Computable₂ SearchProcedure2.partialDerivative := primrec_polynomial_pderiv.to_comp

@[fun_prop] theorem computable_rename_vars {f : γ → ℕ → ℕ} (hf : Computable fun x : γ × ℕ => f x.1 x.2)
    {c : γ → SearchProcedure2} (hc : Computable c) : Computable fun a => renameVars (f a) (c a) := by
  unfold renameVars
  fun_prop

@[fun_prop] theorem computable_listProd {L : γ → List ℕ} (hL : Computable L) {d : γ → ℕ → SearchProcedure2}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => listProd (L a) (d a) := by
  unfold listProd constOne2
  fun_prop

@[fun_prop] theorem computable_substitute {c : γ → SearchProcedure2} (hc : Computable c) {d : γ → ℕ → SearchProcedure2}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => substitute (c a) (d a) := by
  unfold substitute
  fun_prop

theorem computable_minor_var_index : Computable fun x : ℕ × ℕ => minorVarIndex x.1 x.2 := by
  have hu1 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hu2 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  exact Computable2.tailComplementSum.computable_natPair (Computable2.tailComplementSum.add hu1 (Computable2.tailComplementSum.min (Computable2.tailComplementSum.sub2 (Computable2.tailComplementSum.add hu1 (Computable.const 1))
    Computable.fst) (Computable.const 1))) (Computable2.tailComplementSum.add hu2 (Computable.const 1))

theorem computable_det_expansion_step : Computable fun q : ℕ × SearchProcedure2 => detExpansionStep q.1 q.2 := by
  have hs := computable_minor_var_index
  refine (Computable2.tailComplementSum.list_flat_map (f := fun q : ℕ × SearchProcedure2 => List.range (q.1 + 1)) (by fun_prop)
    (h := fun q i => SearchProcedure2.mul [(Nat.bodd i, [Nat.pair i 0])] (renameVars (minorVarIndex i) q.2)) ?_).of_eq
    fun q => rfl
  fun_prop

theorem iterate_det_expansion_step (n : ℕ) :
    (fun q : ℕ × SearchProcedure2 => (q.1 + 1, detExpansionStep q.1 q.2))^[n] (0, constOne2) = (n, detCode n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, detCode]

theorem computable_det_code : Computable detCode := by
  have h := computable_det_expansion_step
  have h2 : Computable fun n : ℕ => ((fun q : ℕ × SearchProcedure2 => (q.1 + 1, detExpansionStep q.1 q.2))^[n] (0, constOne2)).2 := by
    fun_prop
  exact h2.of_eq fun n => by rw [iterate_det_expansion_step]

@[fun_prop] theorem computable_det_code_comp {f : γ → ℕ} (hf : Computable f) : Computable fun a => detCode (f a) :=
  computable_det_code.comp hf

end Computable

end ArithmeticCore.SearchHeights2.PolyClosureStep
