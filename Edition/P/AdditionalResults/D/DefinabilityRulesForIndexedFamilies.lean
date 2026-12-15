/- Reading edition
Derives reindexing, logical operations, arithmetic, finite quantification and polynomial
operations for definable families from the assumed closure rules.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms

set_option autoImplicit false
noncomputable section
namespace Complexes.IndexedDefinability
open Complexes.FirstOrder3 MvPolynomial
variable (K : GaloisBasis) {Γ Δ : EncodedContext} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {P Q : Γ.α → Prop} {F G : Γ.α → ℂ} {n n' : Γ.α → ℕ}
  {x y : ∀ a, ι a → ℂ} {v : ∀ a, ι a} {A B : ∀ a, MvPolynomial (ι a) ℂ}

theorem isFormula_congr (h : IsFormula Γ P) (e : ∀ a, Q a ↔ P a) : IsFormula Γ Q := (funext fun a => propext (e a) : Q = P) ▸ h
theorem isScalar_congr (h : AdmissibleSubspaceSequence Γ F) (e : ∀ a, G a = F a) : AdmissibleSubspaceSequence Γ G := (funext e : G = F) ▸ h
theorem index_const (Γ : EncodedContext) {T : Type} [NatCoded T] (c : T) : Datum2 Γ (ι := fun _ => T) fun _ => c := ⟨fun _ => NatCoded.cd c, Primrec.const _, fun _ => rfl⟩
include K
variable (Γ ι) in
theorem index_projection_morphism : HomogeneousSelfMap Γ (Γ.finiteIndex ι) Sigma.fst := (K.mor Γ ι).2.1
variable (Γ ι) in
theorem morphism_sigma_fst : HomogeneousSelfMap Γ (Γ.flattenMatrix ι) Sigma.fst := (K.mor Γ ι).2.2.1
variable (Γ ι) in
theorem isIndex_snd : Datum2 (Γ.finiteIndex ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
variable (Γ ι) in
theorem family_snd2 : Vec2 (Γ.flattenMatrix ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
section
variable {σ : Δ.α → Γ.α} (m : HomogeneousSelfMap Γ Δ σ)
include m
theorem morphism_comp {Θ : EncodedContext} {τ : Θ.α → Δ.α} (m' : HomogeneousSelfMap Δ Θ τ) : HomogeneousSelfMap Γ Θ (σ ∘ τ) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem isFormula_comp (h : IsFormula Γ P) : IsFormula Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem hAbsBound4 (h : AdmissibleSubspaceSequence Γ F) : AdmissibleSubspaceSequence Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem hOrth3 (h : IsPrimrecBoundedIndex Γ ι) : IsPrimrecBoundedIndex Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem hSizeBound17 (h : Datum2 Γ v) : Datum2 Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem isPolynomial_pullback (h : IsDefinablePolynomialFamily Γ A) : IsDefinablePolynomialFamily Δ fun b => A (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem definable_comp_apply2 (h : Vec2 Γ x) {v : ∀ b, ι (σ b)} (hWitness : Datum2 Δ v) : AdmissibleSubspaceSequence Δ fun b => x (σ b) (v b) := (hAbsBound4 K (((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v hWitness) h :)
theorem isVector_pullback (h : Vec2 Γ x) : Vec2 Δ fun b => x (σ b) := (definable_comp_apply2 K (morphism_comp K m (index_projection_morphism K Δ fun b => ι (σ b))) h (isIndex_snd K Δ fun b => ι (σ b)) :)
theorem pS {S : ∀ a, Set (ι a → ℂ)} (h : DefinableSetFamily Γ S) : DefinableSetFamily Δ fun b => S (σ b) := (isFormula_comp K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h :)
end
theorem definable_apply (h : Vec2 Γ x) (hWitness : Datum2 Γ v) : AdmissibleSubspaceSequence Γ fun a => x a (v a) := (definable_comp_apply2 K (K.mor Γ ι).1 h hWitness :)
theorem isFormula_not2 (h : IsFormula Γ P) : IsFormula Γ fun a => ¬ P a := (K.formula_closure_rules.1 Γ P P h).1
theorem isFormula_and2 (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a ∧ Q a := (K.formula_closure_rules.1 Γ P Q h).2 h'
theorem isFormula_imp (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a → Q a := isFormula_congr (isFormula_not2 K (isFormula_and2 K h (isFormula_not2 K h'))) fun _ => by tauto
theorem isFormula_or2 (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a ∨ Q a := isFormula_congr (isFormula_imp K (isFormula_not2 K h) h') fun _ => by tauto
theorem isFormula_iff2 (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a ↔ Q a := isFormula_congr (isFormula_and2 K (isFormula_imp K h h') (isFormula_imp K h' h)) fun _ => iff_def
theorem eq (h : AdmissibleSubspaceSequence Γ F) (h' : AdmissibleSubspaceSequence Γ G) : IsFormula Γ fun a => F a = G a := (K.termClosure_of_core.1 Γ F G h h').1
theorem ad (h : AdmissibleSubspaceSequence Γ F) (h' : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => F a + G a := (K.termClosure_of_core.1 Γ F G h h').2.1
theorem segmentProfile (h : AdmissibleSubspaceSequence Γ F) (h' : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => F a * G a := (K.termClosure_of_core.1 Γ F G h h').2.2.1
theorem pathValue (h : AdmissibleSubspaceSequence Γ F) (h' : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => F a - G a := (K.termClosure_of_core.1 Γ F G h h').2.2.2.1
theorem scale2 (h : AdmissibleSubspaceSequence Γ F) (h' : bigN Γ n) : AdmissibleSubspaceSequence Γ fun a => F a ^ n a := (K.termClosure_of_core.1 Γ F F h h).2.2.2.2.1 n h'
theorem definable_zero2 (Γ : EncodedContext) : AdmissibleSubspaceSequence Γ fun _ => 0 := isScalar_congr (K.termClosure_of_core.2.1 Γ _ (index_const Γ (0 : ℤ))) fun _ => Int.cast_zero.symm
theorem definable_one2 (Γ : EncodedContext) : AdmissibleSubspaceSequence Γ fun _ => 1 := isScalar_congr (K.termClosure_of_core.2.1 Γ _ (index_const Γ (1 : ℤ))) fun _ => Int.cast_one.symm
theorem isNat_add2 (h : bigN Γ n) (h' : bigN Γ n') : bigN Γ fun a => n a + n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_add
theorem isNat_sub (h : bigN Γ n) (h' : bigN Γ n') : bigN Γ fun a => n a - n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_sub
theorem isNat_mul2 (h : bigN Γ n) (h' : bigN Γ n') : bigN Γ fun a => n a * n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_mul
theorem hLogNorm3 (h : bigN Γ n) (h' : bigN Γ n') : IsFormula Γ fun a => n a ≤ n' a := K.formula_closure_rules.2.1 Γ _ ((K.num.1 Γ n n' h h').2.2.2 _ Primrec.nat_le)
theorem embed4 (Γ : EncodedContext) : IsPrimrecBoundedIndex Γ fun _ => Unit := (K.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem sort_fin2 (h : bigN Γ n) : IsPrimrecBoundedIndex Γ fun a => Fin (n a) := (K.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem isType_fin_two (Γ : EncodedContext) : IsPrimrecBoundedIndex Γ fun _ => Fin 2 := sort_fin2 K (index_const Γ 2)
theorem lift6 (h : IsPrimrecBoundedIndex Γ ι) (h' : IsPrimrecBoundedIndex Γ κ) : IsPrimrecBoundedIndex Γ fun a => ι a × κ a := (((K.sort_closure_properties Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem hCofWeight {w : ∀ a, κ a} (h : Datum2 Γ v) (h' : Datum2 Γ w) : Datum2 Γ fun a => (v a, w a) := ((K.sort_closure_properties Γ ι κ fun _ => 0).2.2.2.2.1 _).2 ⟨h, h'⟩
theorem hSplitBound {v : ∀ a, Fin (n a)} (h : Datum2 Γ v) : bigN Γ fun a => (v a).1 := ((K.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v).1 h
theorem isFormula_index_eq3 {w : ∀ a, ι a} (h : Datum2 Γ v) (h' : Datum2 Γ w) : IsFormula Γ fun a => v a = w a :=
  K.formula_closure_rules.2.1 Γ _ (((K.sort_closure_properties Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v h).2.2.2.1 w h')
theorem isFormula_dual_evaluation (h : AdmissibleSubspaceSequence Γ F) (h' : AdmissibleSubspaceSequence Γ G) : Vec2 Γ fun a => ![F a, G a] :=
  isScalar_congr ((K.termClosure_of_core.1 _ _ _ (hAbsBound4 K (index_projection_morphism K Γ fun _ => Fin 2) h) (hAbsBound4 K (index_projection_morphism K Γ fun _ => Fin 2) h')).2.2.2.2.2 (fun z => z.2 = 0)
    (isFormula_index_eq3 K (isIndex_snd K Γ fun _ => Fin 2) (index_const _ 0))) (by rintro ⟨a, i⟩; fin_cases i <;> rfl)
theorem isPolynomial_mul (h : IsDefinablePolynomialFamily Γ A) (h' : IsDefinablePolynomialFamily Γ B) : IsDefinablePolynomialFamily Γ fun a => A a * B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, isNat_add2 K n n', fun a => (totalDegree_mul _ _).trans (add_le_add (h a) (h' a))⟩, isScalar_congr (segmentProfile K t t') fun _ => map_mul _ _ _⟩
theorem isPolynomial_sub (h : IsDefinablePolynomialFamily Γ A) (h' : IsDefinablePolynomialFamily Γ B) : IsDefinablePolynomialFamily Γ fun a => A a - B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, isNat_add2 K n n', fun a => (totalDegree_sub _ _).trans (max_le ((h a).trans le_self_add) ((h' a).trans le_add_self))⟩,
    isScalar_congr (pathValue K t t') fun _ => map_sub _ _ _⟩
variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t
theorem isFormula_forall_index3 {P : (Σ a, ι a) → Prop} (h : IsFormula (Γ.finiteIndex ι) P) : IsFormula Γ fun a => ∀ i, P ⟨a, i⟩ := (K.formula_closure_rules.2.2 Γ ι t).1 (fun a i => P ⟨a, i⟩) h
theorem isFormula_forall_vector2 {P : (Σ a, ι a → ℂ) → Prop} (h : IsFormula (Γ.flattenMatrix ι) P) : IsFormula Γ fun a => ∀ i, P ⟨a, i⟩ := ((K.formula_closure_rules.2.2 Γ ι t).2 (fun a i => P ⟨a, i⟩) h).1
theorem isFormula_exists_index2 {P : (Σ a, ι a) → Prop} (h : IsFormula (Γ.finiteIndex ι) P) : IsFormula Γ fun a => ∃ i, P ⟨a, i⟩ := isFormula_congr (isFormula_not2 K (isFormula_forall_index3 K t (isFormula_not2 K h))) fun _ => not_forall_not.symm
theorem isFormula_exists_point {P : (Σ a, ι a → ℂ) → Prop} (h : IsFormula (Γ.flattenMatrix ι) P) : IsFormula Γ fun a => ∃ i, P ⟨a, i⟩ := isFormula_congr (isFormula_not2 K (isFormula_forall_vector2 K t (isFormula_not2 K h))) fun _ => not_forall_not.symm
theorem mem_hom_iff_intertwines {S : ∀ a, Set (ι a → ℂ)} (h : DefinableSetFamily Γ S) (h' : Vec2 Γ x) : IsFormula Γ fun a => x a ∈ S a := ((K.formula_closure_rules.2.2 Γ ι t).2 (fun a i => i ∈ S a) h).2 x h'
theorem isFormula_family_eq (h : Vec2 Γ x) (h' : Vec2 Γ y) : IsFormula Γ fun a => x a = y a := isFormula_congr (isFormula_forall_index3 K t (eq K h h')) fun _ => funext_iff
theorem scaleChain {F : (Σ a, ι a) → ℂ} (h : AdmissibleSubspaceSequence (Γ.finiteIndex ι) F) : AdmissibleSubspaceSequence Γ fun a => ∑ i, F ⟨a, i⟩ := (K.termClosure_of_core.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).1
theorem prob {F : (Σ a, ι a) → ℂ} (h : AdmissibleSubspaceSequence (Γ.finiteIndex ι) F) : AdmissibleSubspaceSequence Γ fun a => ∏ i, F ⟨a, i⟩ := (K.termClosure_of_core.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).2.1
theorem definable_eval (h : IsDefinablePolynomialFamily Γ A) (h' : Vec2 Γ x) : AdmissibleSubspaceSequence Γ fun a => eval (x a) (A a) := (K.termClosure_of_core.2.2.2 Γ ι t x h').2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem isPolynomial_pderiv (h : IsDefinablePolynomialFamily Γ A) (h' : Datum2 Γ v) : IsDefinablePolynomialFamily Γ fun a => pderiv (v a) (A a) := ((K.right_base_of_compatible_forms Γ ι t).2 A h).1 v h'
end Complexes.IndexedDefinability
