/- Reading edition
Combines logical, numerical, scalar and reindexing rules to establish definability of
polynomial evaluation, partial derivatives, coefficient occurrence and irreducibility.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms
import P.AdditionalResults.B.BoundedPolynomialWordRepresentations

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Complexes.PolynomialDefinability
open MvPolynomial Complexes.FirstOrder3 Classical
structure DefinabilityRules : Prop where
  mor : MorphismClosure
  formula_closure_rules : FormulaClosure2
  sort_closure_properties : IndexTypeClosure
  num : PrimrecClosureProperties
  termClosure_of_core : TermClosure
theorem isFormula_congr2 {Γ : EncodedContext} {P Q : Γ.α → Prop} (e : ∀ a, P a ↔ Q a) (h : IsFormula Γ Q) : IsFormula Γ P := let ⟨R, g, q⟩ := h; ⟨R, g, fun a => (e a).trans (q a)⟩
theorem admissible_congr {Γ : EncodedContext} {F G : Γ.α → ℂ} (e : ∀ a, F a = G a) (h : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ F := (_root_.funext e : F = G) ▸ h
namespace DefinabilityRules
variable (k : DefinabilityRules) {Γ Δ : EncodedContext} {ι : Γ.α → Type} [∀ a, NatCoded (ι a)] {σ : Δ.α → Γ.α} {N : Γ.α → ℕ}
include k
theorem finiteIndex (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] : HomogeneousSelfMap Γ (Γ.finiteIndex ι) Sigma.fst := (k.mor Γ ι).2.1
theorem flattenMatrix (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] : HomogeneousSelfMap Γ (Γ.flattenMatrix ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem index_snd (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] : Datum2 (Γ.finiteIndex ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem isVector_snd (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] : Vec2 (Γ.flattenMatrix ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem point2 (h : HomogeneousSelfMap Γ Δ σ) {F : Γ.α → ℂ} (f : AdmissibleSubspaceSequence Γ F) : AdmissibleSubspaceSequence Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F f
theorem sort_comp (h : HomogeneousSelfMap Γ Δ σ) (t : IsPrimrecBoundedIndex Γ ι) : IsPrimrecBoundedIndex Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem index_comp (h : HomogeneousSelfMap Γ Δ σ) {v : ∀ a, ι a} (d : Datum2 Γ v) : Datum2 Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v d
theorem pp (h : HomogeneousSelfMap Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℂ} (p : IsDefinablePolynomialFamily Γ P) : IsDefinablePolynomialFamily Δ fun b => P (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.2 P p
theorem definable_comp_apply (h : HomogeneousSelfMap Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : Vec2 Γ x) {v : ∀ b, ι (σ b)} (d : Datum2 Δ v) : AdmissibleSubspaceSequence Δ fun b => x (σ b) (v b) :=
  k.point2 (((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v d) hx
theorem family_comp (h : HomogeneousSelfMap Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : Vec2 Γ x) : Vec2 Δ fun b => x (σ b) :=
  k.definable_comp_apply (Δ := Δ.finiteIndex fun b => ι (σ b)) (σ := fun z => σ z.1) (((k.mor Γ ι).2.2.2.2.2 Δ σ h).1 _ _ (k.finiteIndex _)) hx (k.index_snd _)
theorem definable_unit_coord (Γ : EncodedContext) : AdmissibleSubspaceSequence (Γ.flattenMatrix fun _ => Unit) fun z => z.2 () :=
  k.definable_comp_apply (σ := id) (k.mor _ fun _ => Unit).1 (k.isVector_snd fun _ : Γ.α => Unit) (v := fun _ => ()) ⟨fun _ => 0, Primrec.const _, fun _ => rfl⟩
theorem definable_intCast (Γ : EncodedContext) (z : ℤ) : AdmissibleSubspaceSequence Γ fun _ => (z : ℂ) := k.termClosure_of_core.2.1 Γ (fun _ => z) ⟨fun _ => NatCoded.cd z, Primrec.const _, fun _ => rfl⟩
theorem definable_zero (Γ : EncodedContext) : AdmissibleSubspaceSequence Γ fun _ => 0 := admissible_congr (fun _ => Int.cast_zero.symm) (k.definable_intCast Γ 0)
theorem definable_one (Γ : EncodedContext) : AdmissibleSubspaceSequence Γ fun _ => 1 := admissible_congr (fun _ => Int.cast_one.symm) (k.definable_intCast Γ 1)
theorem isFormula_not {P : Γ.α → Prop} (p : IsFormula Γ P) : IsFormula Γ fun a => ¬ P a := (k.formula_closure_rules.1 Γ P P p).1
theorem isFormula_and {P Q : Γ.α → Prop} (p : IsFormula Γ P) (q : IsFormula Γ Q) : IsFormula Γ fun a => P a ∧ Q a := (k.formula_closure_rules.1 Γ P Q p).2 q
theorem eq {F G : Γ.α → ℂ} (f : AdmissibleSubspaceSequence Γ F) (g : AdmissibleSubspaceSequence Γ G) : IsFormula Γ fun a => F a = G a := (k.termClosure_of_core.1 Γ F G f g).1
theorem mul {F G : Γ.α → ℂ} (f : AdmissibleSubspaceSequence Γ F) (g : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => F a * G a := (k.termClosure_of_core.1 Γ F G f g).2.2.1
theorem definable_ite {F G : Γ.α → ℂ} {P : Γ.α → Prop} [DecidablePred P] (p : IsFormula Γ P) (f : AdmissibleSubspaceSequence Γ F) (g : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => if P a then F a else G a :=
  (k.termClosure_of_core.1 Γ F G f g).2.2.2.2.2 P p
theorem isFormula_index_eq2 {v v' : ∀ a, ι a} (d : Datum2 Γ v) (d' : Datum2 Γ v') : IsFormula Γ fun a => v a = v' a :=
  k.formula_closure_rules.2.1 Γ _ (((k.sort_closure_properties Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).2.2.2.1 v' d')
theorem index_some {v : ∀ a, ι a} (d : Datum2 Γ v) : Datum2 Γ fun a => some (v a) := ((k.sort_closure_properties Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).1
theorem index_apply {w : ∀ a, Fin (N a) → ι a} {i : ∀ a, Fin (N a)} (d : Datum2 Γ w) (d' : Datum2 Γ i) : Datum2 Γ fun a => w a (i a) := (k.sort_closure_properties Γ ι ι N).2.2.2.2.2.1 w i d d'
theorem sort_fin (n : bigN Γ N) : IsPrimrecBoundedIndex Γ fun a => Fin (N a) := (k.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) N).2.1 n
theorem sort_word (t : IsPrimrecBoundedIndex Γ ι) (n : bigN Γ N) : IsPrimrecBoundedIndex Γ fun a => Fin (N a) → Option (ι a) :=
  ((k.sort_closure_properties Γ (fun a => Option (ι a)) ι N).2.2.1 ((k.sort_closure_properties Γ ι ι N).2.2.1 t).1).2.1 n
variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t
theorem definable_sum {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x) : AdmissibleSubspaceSequence Γ fun a => ∑ i, x a i := (k.termClosure_of_core.2.2.2 Γ ι t x h).1
theorem definable_prod {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x) : AdmissibleSubspaceSequence Γ fun a => ∏ i, x a i := (k.termClosure_of_core.2.2.2 Γ ι t x h).2.1
theorem isFormula_forall_index2 {P : ∀ a, ι a → Prop} (h : IsFormula (Γ.finiteIndex ι) fun z => P z.1 z.2) : IsFormula Γ fun a => ∀ i, P a i := (k.formula_closure_rules.2.2 Γ ι t).1 P h
theorem isFormula_forall_point {P : ∀ a, (ι a → ℂ) → Prop} (h : IsFormula (Γ.flattenMatrix ι) fun z => P z.1 z.2) : IsFormula Γ fun a => ∀ x, P a x := ((k.formula_closure_rules.2.2 Γ ι t).2 P h).1
theorem definable_word_eval {w : ∀ a, Fin (N a) → Option (ι a)} (d : Datum2 Γ w) {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x) : Vec2 Γ fun a j => (w a j).elim 1 (x a) :=
  k.definable_comp_apply (k.finiteIndex fun a => Fin (N a)) (k.termClosure_of_core.2.2.2 Γ ι t x h).2.2.1 (v := fun z => w z.1 z.2) (k.index_apply (k.index_comp (k.finiteIndex _) d) (k.index_snd _))
theorem isFormula_isUnit {P : ∀ a, MvPolynomial (ι a) ℂ} (p : IsDefinablePolynomialFamily Γ P) : IsFormula Γ fun a => IsUnit (P a) :=
  isFormula_congr2 (fun a => isUnit_iff_eval_ne_zero (P a)) (k.isFormula_forall_point t (P := fun a x => ¬ eval x (P a) = 0) (k.isFormula_not (k.eq p.2 (k.definable_zero _))))
variable (n : bigN Γ N)
include n
theorem definable_word_monomial_eval {w : ∀ a, Fin (N a) → Option (ι a)} (d : Datum2 Γ w) {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x) : AdmissibleSubspaceSequence Γ fun a => ∏ j, (w a j).elim 1 (x a) :=
  k.definable_prod (k.sort_fin n) (k.definable_word_eval t d h)
theorem ev {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : Vec2 Γ c) {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x) : AdmissibleSubspaceSequence Γ fun a => eval (x a) (polyOfCoeffs8 (c a)) :=
  admissible_congr (fun a => eval_word_expansion (c a) (x a)) (k.definable_sum (k.sort_word t n) (x := fun a w => c a w * ∏ j, (w j).elim 1 (x a))
    (k.mul hc (k.definable_word_monomial_eval (k.sort_comp (k.finiteIndex _) t) (k.index_comp (k.finiteIndex _) n) (k.index_snd _) (k.family_comp (k.finiteIndex _) h))))
theorem scale2 {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : Vec2 Γ c) : IsDefinablePolynomialFamily Γ fun a => polyOfCoeffs8 (c a) :=
  ⟨⟨N, n, fun a => (totalDegree_le_iff_word_expansion _).2 ⟨c a, rfl⟩⟩, k.ev (k.sort_comp (k.flattenMatrix ι) t) (k.index_comp (k.flattenMatrix ι) n) (k.family_comp (k.flattenMatrix ι) hc) (k.isVector_snd ι)⟩
theorem definable_partial_word_prod {w : ∀ a, Fin (N a) → Option (ι a)} (d : Datum2 Γ w) {j : ∀ a, Fin (N a)} (hjPrimrec : Datum2 Γ j) {i : ∀ a, ι a} (hiPrimrec : Datum2 Γ i) {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x) :
    AdmissibleSubspaceSequence Γ fun a => ∏ l, if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.definable_prod (k.sort_fin n) (x := fun a l => if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.definable_ite (k.isFormula_index_eq2 (k.index_snd _) (k.index_comp (k.finiteIndex _) hjPrimrec)) (k.definable_ite (k.isFormula_index_eq2 (k.index_apply (k.index_comp (k.finiteIndex _) d) (k.index_snd _)) (k.index_comp (k.finiteIndex _) (k.index_some hiPrimrec))) (k.definable_one _) (k.definable_zero _)) (k.definable_word_eval t d h))
theorem definable_word_pderiv {w : ∀ a, Fin (N a) → Option (ι a)} (d : Datum2 Γ w) {i : ∀ a, ι a} (hiPrimrec : Datum2 Γ i) {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x) :
    AdmissibleSubspaceSequence Γ fun a => ∑ j, ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.definable_sum (k.sort_fin n) (x := fun a j => ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.definable_partial_word_prod (k.sort_comp (k.finiteIndex _) t) (k.index_comp (k.finiteIndex _) n) (k.index_comp (k.finiteIndex _) d) (k.index_snd _) (k.index_comp (k.finiteIndex _) hiPrimrec) (k.family_comp (k.finiteIndex _) h))
theorem definable_eval_pderiv_polyOfCoeffs {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : Vec2 Γ c) {i : ∀ a, ι a} (hiPrimrec : Datum2 Γ i) {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x) :
    AdmissibleSubspaceSequence Γ fun a => eval (x a) (pderiv (i a) (polyOfCoeffs8 (c a))) :=
  admissible_congr (fun a => eval_pderiv_word_expansion (c a) (i a) (x a)) (k.definable_sum (k.sort_word t n)
    (x := fun a w => c a w * ∑ j, ∏ l, if l = j then (if w l = some (i a) then 1 else 0) else (w l).elim 1 (x a))
    (k.mul hc (k.definable_word_pderiv (k.sort_comp (k.finiteIndex _) t) (k.index_comp (k.finiteIndex _) n) (k.index_snd _) (k.index_comp (k.finiteIndex _) hiPrimrec) (k.family_comp (k.finiteIndex _) h))))
theorem target_matches {M : Γ.α → ℕ} (m : bigN Γ M) {w : ∀ a, Fin (N a) → Option (ι a)} (d : Datum2 Γ w) {w' : ∀ a, Fin (M a) → Option (ι a)} (d' : Datum2 Γ w') :
    IsFormula Γ fun a => ∀ x : ι a → ℂ, ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x :=
  k.isFormula_forall_point t (P := fun a x => ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x) (k.eq (k.definable_word_monomial_eval (k.sort_comp (k.flattenMatrix ι) t) (k.index_comp (k.flattenMatrix ι) n) (k.index_comp (k.flattenMatrix ι) d) (k.isVector_snd ι))
    (k.definable_word_monomial_eval (k.sort_comp (k.flattenMatrix ι) t) (k.index_comp (k.flattenMatrix ι) m) (k.index_comp (k.flattenMatrix ι) d') (k.isVector_snd ι)))
theorem definable_sum_coeff_of_equiv_word {M : Γ.α → ℕ} (m : bigN Γ M) {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : Vec2 Γ c) {w : ∀ a, Fin (M a) → Option (ι a)} (d : Datum2 Γ w) :
    AdmissibleSubspaceSequence Γ fun a => ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0 :=
  k.definable_sum (k.sort_word t n) (x := fun a w' => if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0)
    (k.definable_ite (k.target_matches (k.sort_comp (k.finiteIndex _) t) (k.index_comp (k.finiteIndex _) n) (k.index_comp (k.finiteIndex _) m) (k.index_snd _) (k.index_comp (k.finiteIndex _) d)) hc (k.definable_zero _))
theorem co {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : Vec2 Γ c) {u : Γ.α → ℂ} (hu : AdmissibleSubspaceSequence Γ u) : IsFormula Γ fun a => ∃ m, (polyOfCoeffs8 (c a)).coeff m = u a :=
  have m : bigN Γ fun a => N a + 1 := (k.num.1 Γ N N n n).1 (fun a _ => a + 1) (Primrec.succ.comp Primrec.fst)
  isFormula_congr2 (fun a => exists_coeff_iff_word_sum (c a) (u a)) (k.isFormula_not (k.isFormula_forall_index2 (k.sort_word t m)
    (P := fun a w => ¬ u a = ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w j).elim 1 x then c a w' else 0)
    (k.isFormula_not (k.eq (k.point2 (k.finiteIndex _) hu) (k.definable_sum_coeff_of_equiv_word (k.sort_comp (k.finiteIndex _) t) (k.index_comp (k.finiteIndex _) n) (k.index_comp (k.finiteIndex _) m) (k.family_comp (k.finiteIndex _) hc) (k.index_snd _))))))
theorem rep {P : ∀ a, MvPolynomial (ι a) ℂ} (p : IsDefinablePolynomialFamily Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {Φ : ∀ a, MvPolynomial (ι a) ℂ → Prop}
    (h : IsFormula (Γ.flattenMatrix fun a => Fin (N a) → Option (ι a)) fun z => Φ z.1 (polyOfCoeffs8 z.2)) : IsFormula Γ fun a => Φ a (P a) :=
  isFormula_congr2 (fun a => property_iff_all_word_representations (d a) (Φ a)) (k.isFormula_forall_point (k.sort_word t n) (P := fun a c => ¬ ((∀ x, eval x (P a) = eval x (polyOfCoeffs8 c)) ∧ ¬ Φ a (polyOfCoeffs8 c))) (k.isFormula_not (k.isFormula_and
    (k.isFormula_forall_point (k.sort_comp (k.flattenMatrix fun a => Fin (N a) → Option (ι a)) t) (P := fun z x => eval x (P z.1) = eval x (polyOfCoeffs8 z.2))
      (k.eq (k.pp (k.flattenMatrix _) p).2 (k.scale2 (k.sort_comp (k.flattenMatrix _) t) (k.index_comp (k.flattenMatrix _) n) (k.isVector_snd _)).2)) (k.isFormula_not h))))
theorem isFormula_not_nontrivial_factor {P Q : ∀ a, MvPolynomial (ι a) ℂ} (p : IsDefinablePolynomialFamily Γ P) (q : IsDefinablePolynomialFamily Γ Q) : IsFormula Γ fun a => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
    ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (polyOfCoeffs8 c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (polyOfCoeffs8 c')) :=
  have t' := k.sort_comp (k.flattenMatrix fun a => Fin (N a) → Option (ι a)) t
  have r := k.scale2 t' (k.index_comp (k.flattenMatrix _) n) (k.isVector_snd fun a => Fin (N a) → Option (ι a))
  k.isFormula_forall_point (k.sort_word t n) (P := fun a c' => ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (polyOfCoeffs8 c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (polyOfCoeffs8 c'))) (k.isFormula_not (k.isFormula_and
    (k.isFormula_forall_point t' (P := fun z x => eval x (P z.1) = eval x (Q z.1) * eval x (polyOfCoeffs8 z.2)) (k.eq (k.pp (k.flattenMatrix _) p).2 (k.mul (k.pp (k.flattenMatrix _) q).2 r.2)))
    (k.isFormula_and (k.isFormula_not (k.isFormula_isUnit t' (k.pp (k.flattenMatrix _) q))) (k.isFormula_not (k.isFormula_isUnit t' r)))))
theorem isFormula_eq_eval_pderiv {P : ∀ a, MvPolynomial (ι a) ℂ} (p : IsDefinablePolynomialFamily Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {i : ∀ a, ι a} (hiPrimrec : Datum2 Γ i) {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x)
    {u : Γ.α → ℂ} (hu : AdmissibleSubspaceSequence Γ u) : IsFormula Γ fun a => u a = eval (x a) (pderiv (i a) (P a)) :=
  k.rep t n p d (Φ := fun a R => u a = eval (x a) (pderiv (i a) R))
    (k.eq (k.point2 (k.flattenMatrix _) hu) (k.definable_eval_pderiv_polyOfCoeffs (k.sort_comp (k.flattenMatrix _) t) (k.index_comp (k.flattenMatrix _) n) (k.isVector_snd _) (k.index_comp (k.flattenMatrix _) hiPrimrec) (k.family_comp (k.flattenMatrix _) h)))
theorem isFormula_exists_coeff_eq2 {P : ∀ a, MvPolynomial (ι a) ℂ} (p : IsDefinablePolynomialFamily Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {u : Γ.α → ℂ} (hu : AdmissibleSubspaceSequence Γ u) : IsFormula Γ fun a => ∃ m, (P a).coeff m = u a :=
  k.rep t n p d (Φ := fun a R => ∃ m, R.coeff m = u a) (k.co (k.sort_comp (k.flattenMatrix _) t) (k.index_comp (k.flattenMatrix _) n) (k.isVector_snd _) (k.point2 (k.flattenMatrix _) hu))
end DefinabilityRules

theorem right_base_of_compatible_forms (mor : MorphismClosure) (formula_closure_rules : FormulaClosure2) (sort_closure_properties : IndexTypeClosure) (num : PrimrecClosureProperties) (termClosure_of_core : TermClosure) : polynomialClosureProperties := by
  intro Γ ι _ _ t
  have k : DefinabilityRules := ⟨mor, formula_closure_rules, sort_closure_properties, num, termClosure_of_core⟩
  refine ⟨fun N n => ⟨fun a R => totalDegree_le_iff_word_expansion R, fun c hc => k.scale2 t n hc, fun a T h => exists_coeffs_zeroLocus_iff T h⟩, fun P p => ?_⟩
  obtain ⟨N, n, d⟩ := p.1
  have m := k.flattenMatrix (Γ := Γ.flattenMatrix ι) fun _ => Unit
  have m' := k.flattenMatrix (Γ := Γ) fun _ => Unit
  refine ⟨fun i hiPrimrec => ⟨⟨N, n, fun a => (degree_coordWeight _ _).trans (d a)⟩, ?_⟩, k.isFormula_exists_coeff_eq2 (k.sort_comp m' t) (k.index_comp m' n) (k.pp m' p) (fun z => d z.1) (k.definable_unit_coord Γ), ?_⟩
  · exact k.isFormula_eq_eval_pderiv (k.sort_comp m (k.sort_comp (k.flattenMatrix ι) t)) (k.index_comp m (k.index_comp (k.flattenMatrix ι) n)) (k.pp m (k.pp (k.flattenMatrix ι) p)) (fun z => d z.1.1) (k.index_comp m (k.index_comp (k.flattenMatrix ι) hiPrimrec))
      (k.family_comp m (k.isVector_snd ι)) (k.definable_unit_coord _)
  · exact isFormula_congr2 (fun a => irreducible_iff_no_word_factorization (d a)) (k.isFormula_and (k.isFormula_not (k.isFormula_isUnit t p)) (k.isFormula_forall_point (k.sort_word t n) (P := fun a c => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
      ¬ ((∀ x, eval x (P a) = eval x (polyOfCoeffs8 c) * eval x (polyOfCoeffs8 c')) ∧ ¬ IsUnit (polyOfCoeffs8 c) ∧ ¬ IsUnit (polyOfCoeffs8 c')))
      (k.isFormula_not_nontrivial_factor (k.sort_comp (k.flattenMatrix _) t) (k.index_comp (k.flattenMatrix _) n) (k.pp (k.flattenMatrix _) p) (k.scale2 (k.sort_comp (k.flattenMatrix _) t) (k.index_comp (k.flattenMatrix _) n) (k.isVector_snd _)))))

end Complexes.PolynomialDefinability
