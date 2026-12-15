/- Reading edition
Relates coded polynomial evaluation to algebraic evaluation, builds computable variable
selection codes and substitutions, and shows a system is unsatisfiable exactly when every
interleaved point makes some code nonzero.
-/

import P.Arithmetic.I.IntegralPolynomialDenominatorClearing

namespace ArithmeticCore.SearchHeights2

namespace EmptinessStep

open MvPolynomial V.SchemeSetting2

theorem val_eq_aeval_val_X {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure2) :
    p.val x = aeval x (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [SearchProcedure2.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem representativeOrZero_eq_dite {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) :
    selectCoordinates T x l = if h : l < T.length then x T[l] else 0 := by
  unfold selectCoordinates
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

def variableCodes (T : List ℕ) : List SearchProcedure2 := T.map fun j => [(false, [j])]

theorem primrec_variableCodes : Primrec variableCodes :=
  Primrec.list_map .id (Primrec.list_cons.comp (Primrec.pair (Primrec.const false)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))) (Primrec.const [])).to₂

theorem variableCodes_val (T : List ℕ) (l : ℕ) : ((variableCodes T).getD l []).val (X : ℕ → MvPolynomial ℕ ℤ) =
    selectCoordinates T (X : ℕ → MvPolynomial ℕ ℤ) l := by
  rw [representativeOrZero_eq_dite]
  split_ifs with h
  · simp [variableCodes, List.getD_eq_getElem?_getD, h, SearchProcedure2.val]
  · simp [variableCodes, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), SearchProcedure2.val]

theorem computable_select_substitution (hCMul : PolyFamilyClosure) {α : Type} [Primcodable α] {T : α → List ℕ} (hT : Computable T) :
    IsComputablePolyFamily fun b : α × SearchProcedure2 => aeval (fun l => selectCoordinates (T b.1) (X : ℕ →
        MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) :=
  hCMul.subst (p := fun b : α × SearchProcedure2 => b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) (q := fun p =>
      selectCoordinates (T p.1.1) (X : ℕ → MvPolynomial ℕ ℤ) p.2)
    ⟨Prod.snd, Computable.snd, fun _ => rfl⟩
    ⟨fun p => (variableCodes (T p.1.1)).getD p.2 [], (Primrec.list_getD []).to_comp.comp
      (primrec_variableCodes.to_comp.comp (hT.comp (Computable.fst.comp .fst))) Computable.snd,
      fun _ => variableCodes_val _ _⟩

theorem aeval_select_substitution {R : Type} [CommRing R] (T : List ℕ) (D : SearchProcedure2) (x : ℕ → R) :
    aeval x (aeval (fun l => selectCoordinates T (X : ℕ → MvPolynomial ℕ ℤ) l) (D.val (X : ℕ → MvPolynomial ℕ ℤ))) =
        D.val (selectCoordinates T x) := by
  rw [val_eq_aeval_val_X (selectCoordinates T x), aeval_eq_bind₁, aeval_bind₁]
  congr 1
  congr 1
  funext l
  rw [representativeOrZero_eq_dite, representativeOrZero_eq_dite]
  split_ifs <;> simp

theorem forall_exists_nonzero_iff_unsat (E : List SearchProcedure2) :
    (∀ z : ℕ → ℂ, ∃ c ∈ E, c.val z ≠ 0) ↔ ∀ x, ¬ HasAuxiliarySolution E x := by
  constructor
  · rintro h x ⟨y, hy⟩
    obtain ⟨c, hc, hNonzero⟩ := h (interleave6 x y)
    exact hNonzero (hy c hc)
  · intro h z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    refine h (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩
    have : interleave6 (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := funext fun i => by
      unfold interleave6
      split_ifs with hi
      · dsimp only
        rw [show 2 * (i / 2) = i by have := Nat.div_add_mod i 2; omega]
      · dsimp only
        rw [show 2 * (i / 2) + 1 = i by have := Nat.div_add_mod i 2; omega]
    rw [this]
    exact hz c hc

end EmptinessStep

end ArithmeticCore.SearchHeights2
