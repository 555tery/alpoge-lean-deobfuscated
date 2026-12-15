/- Reading edition
Derives the basic closure toolkit for definable predicates, scalars, indices, vectors,
sets and matrices, covering logical connectives, arithmetic, pullback along context
morphisms, quantifiers, finite sums, products and iteration.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms
set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces2.Vojta.Definable2
open MvPolynomial Complexes.FirstOrder3
variable {Γ Δ Θ : EncodedContext} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {P Q : Γ.α → Prop} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {N : Γ.α → ℕ}
theorem isFormula_congr (h : IsFormula Γ P) (e : ∀ a, P a ↔ Q a) : IsFormula Γ Q := h.imp fun _ k => ⟨k.1, fun a => (e a).symm.trans (k.2 a)⟩
theorem constants6 (c : ℕ) : bigN Γ fun _ => c := ⟨fun _ => c, Primrec.const c, fun _ => rfl⟩
theorem isNat_succ (h : bigN Γ N) : bigN Γ fun a => N a + 1 := h.elim fun g k => ⟨fun x => g x + 1, Primrec.succ.comp k.1, fun a => congrArg (· + 1) (k.2 a)⟩
variable (K : GaloisBasis)
include K
theorem o153732 (h : IsFormula Γ P) : IsFormula Γ fun a => ¬ P a := (K.formula_closure_rules.1 Γ P P h).1
theorem isFormula_and2 (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a ∧ Q a := (K.formula_closure_rules.1 Γ P Q h).2 h'
theorem isFormula_imp (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a → Q a := isFormula_congr (o153732 K (isFormula_and2 K h (o153732 K h'))) fun _ => by tauto
theorem le {M : Γ.α → ℕ} (h : bigN Γ N) (h' : bigN Γ M) : IsFormula Γ fun a => N a ≤ M a := K.formula_closure_rules.2.1 _ _ ((K.num.1 Γ N M h h').2.2.2 _ Primrec.nat_le)
theorem is_index_unit : IsPrimrecBoundedIndex Γ fun _ => Unit := (K.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem is_index_fin_succ (h : bigN Γ N) : IsPrimrecBoundedIndex Γ fun a => Fin (N a + 1) := (K.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) _).2.1 (isNat_succ h)
theorem scaleChain (h : IsPrimrecBoundedIndex Γ ι) (h' : IsPrimrecBoundedIndex Γ κ) : IsPrimrecBoundedIndex Γ fun a => ι a ⊕ κ a := (((K.sort_closure_properties Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem m768693 : HomogeneousSelfMap Γ (Γ.finiteIndex ι) Sigma.fst := (K.mor Γ ι).2.1
theorem is_morphism_fst : HomogeneousSelfMap Γ (Γ.flattenMatrix ι) Sigma.fst := (K.mor Γ ι).2.2.1
theorem is_vector_snd : Vec2 (Γ.flattenMatrix ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
theorem computable_comp3 (m : HomogeneousSelfMap Γ Δ σ) (m' : HomogeneousSelfMap Δ Θ τ) : HomogeneousSelfMap Γ Θ fun c => σ (τ c) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem is_formula_comp (m : HomogeneousSelfMap Γ Δ σ) (h : IsFormula Γ P) : IsFormula Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem is_scalar_comp (m : HomogeneousSelfMap Γ Δ σ) {F : Γ.α → ℂ} (h : AdmissibleSubspaceSequence Γ F) : AdmissibleSubspaceSequence Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem is_index_comp (m : HomogeneousSelfMap Γ Δ σ) (h : IsPrimrecBoundedIndex Γ ι) : IsPrimrecBoundedIndex Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem is_nat_comp (m : HomogeneousSelfMap Γ Δ σ) (h : bigN Γ N) : bigN Δ fun b => N (σ b) := ((K.mor Γ fun _ => ℕ).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 N h
theorem is_polynomial_comp (m : HomogeneousSelfMap Γ Δ σ) {A : ∀ a, MvPolynomial (ι a) ℂ} (h : IsDefinablePolynomialFamily Γ A) : IsDefinablePolynomialFamily Δ fun b => A (σ b) :=
  ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem finiteIndex (m : HomogeneousSelfMap Γ Δ σ) {v : ∀ b, ι (σ b)} (h : Datum2 Δ v) : HomogeneousSelfMap (Γ.finiteIndex ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v h
variable {S T : ∀ a, Set (ι a → ℂ)} {x y : ∀ a, ι a → ℂ}
theorem is_set_comp (m : HomogeneousSelfMap Γ Δ σ) (h : DefinableSetFamily Γ S) : DefinableSetFamily Δ fun b => S (σ b) := is_formula_comp K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h
theorem flattenMatrix (m : HomogeneousSelfMap Γ Δ σ) (h : Vec2 Γ x) : Vec2 Δ fun b => x (σ b) :=
  is_scalar_comp K (finiteIndex K (computable_comp3 K m (m768693 K (ι := fun b => ι (σ b)))) (K.mor Δ fun b => ι (σ b)).2.2.2.1) h
theorem evalCoeffs {p : ∀ a, ι a ⊕ κ a → ℂ} (h : Vec2 Γ p) : Vec2 Γ fun a => p a ∘ .inl :=
  is_scalar_comp K (finiteIndex K (ι := fun a => ι a ⊕ κ a) (m768693 K (ι := ι))
    ((K.sort_closure_properties (Γ.finiteIndex ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ ι).2.2.2.1).2.1) h
theorem is_vector_comp_inr {p : ∀ a, ι a ⊕ κ a → ℂ} (h : Vec2 Γ p) : Vec2 Γ fun a => p a ∘ .inr :=
  is_scalar_comp K (finiteIndex K (ι := fun a => ι a ⊕ κ a) (m768693 K (ι := κ))
    ((K.sort_closure_properties (Γ.finiteIndex κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ κ).2.2.2.1).2.2.1) h
theorem is_formula_eq_zero {F : Γ.α → ℂ} (h : AdmissibleSubspaceSequence Γ F) : IsFormula Γ fun a => F a = 0 :=
  isFormula_congr (K.termClosure_of_core.1 Γ _ _ h (K.termClosure_of_core.1 Γ F F h h).2.2.2.1).1 fun _ => by rw [sub_self]
variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t
theorem is_formula_forall_of_extension {R : ∀ a, (ι a → ℂ) → Prop} (h : IsFormula (Γ.flattenMatrix ι) fun z => R z.1 z.2) : IsFormula Γ fun a => ∀ x, R a x := ((K.formula_closure_rules.2.2 Γ ι t).2 R h).1
theorem ex {R : ∀ a, (ι a → ℂ) → Prop} (h : IsFormula (Γ.flattenMatrix ι) fun z => R z.1 z.2) : IsFormula Γ fun a => ∃ x, R a x :=
  isFormula_congr (o153732 K (is_formula_forall_of_extension K t (R := fun a x => ¬ R a x) (o153732 K h))) fun _ => not_forall_not
theorem hMeetEq (h : DefinableSetFamily Γ S) (v : Vec2 Γ x) : IsFormula Γ fun a => x a ∈ S a := ((K.formula_closure_rules.2.2 Γ ι t).2 (fun a x => x ∈ S a) h).2 x v
theorem isFormula_vector_eq (h : Vec2 Γ x) (h' : Vec2 Γ y) : IsFormula Γ fun a => x a = y a :=
  isFormula_congr ((K.formula_closure_rules.2.2 Γ ι t).1 (fun a i => x a i = y a i) (K.termClosure_of_core.1 _ _ _ h h').1) fun _ => funext_iff.symm
theorem nz : DefinableSetFamily Γ fun a => {x : ι a → ℂ | x ≠ 0} :=
  o153732 K (isFormula_congr ((K.formula_closure_rules.2.2 (Γ.flattenMatrix ι) _ (is_index_comp K (is_morphism_fst K) t)).1 (fun z i => z.2 i = 0) (is_formula_eq_zero K (is_vector_snd K))) fun _ => funext_iff.symm)
theorem is_formula_subset (h : DefinableSetFamily Γ S) (h' : DefinableSetFamily Γ T) : IsFormula Γ fun a => S a ⊆ T a := is_formula_forall_of_extension K t (R := fun a x => x ∈ S a → x ∈ T a) (isFormula_imp K h h')
theorem isFormula_set_eq (h : DefinableSetFamily Γ S) (h' : DefinableSetFamily Γ T) : IsFormula Γ fun a => S a = T a := isFormula_congr (isFormula_and2 K (is_formula_subset K t h h') (is_formula_subset K t h' h)) fun _ => Set.Subset.antisymm_iff.symm
theorem is_vector_sum_elim {z : ∀ a, κ a → ℂ} (h : Vec2 Γ x) (h' : Vec2 Γ z) : Vec2 Γ fun a => Sum.elim (x a) (z a) := (K.termClosure_of_core.2.2.2 Γ ι t x h).2.2.2.1 κ z h'
theorem isSet_image [∀ a, Fintype (κ a)] (t' : IsPrimrecBoundedIndex Γ κ) {φ : ∀ a, (ι a → ℂ) → κ a → ℂ} (h : DefinableSetFamily Γ S) (v : Vec2 (Γ.flattenMatrix ι) fun z => φ z.1 z.2) :
    DefinableSetFamily Γ fun a => φ a '' S a :=
  ex K (Γ := Γ.flattenMatrix κ) (is_index_comp K (is_morphism_fst K) t) (R := fun z x => x ∈ S z.1 ∧ φ z.1 x = z.2) (isFormula_and2 K (is_set_comp K (is_morphism_fst K) h)
    (isFormula_vector_eq K (is_index_comp K (computable_comp3 K (is_morphism_fst K) (is_morphism_fst K)) t') (flattenMatrix K ((K.mor Γ ι).2.2.2.2.2 (Γ.flattenMatrix κ) _ (is_morphism_fst K)).2.2.1 v) (flattenMatrix K (is_morphism_fst K) (is_vector_snd K))))
end SmoothHypersurfaces2.Vojta.Definable2

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SmoothHypersurfaces2.Vojta.Definable2
open MvPolynomial Complexes.FirstOrder3
variable {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {n u : Γ.α → ℕ} {F G : Γ.α → ℂ} {x : ∀ a, ι a → ℂ} {P Q : Γ.α → Prop}
def weights5 (Γ : EncodedContext) {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] (x : ∀ a, κ a → ι a → ℂ) : Prop := Vec2 Γ fun a (p : κ a × ι a) => x a p.1 p.2
theorem index_const {T : Type} [NatCoded T] (i : T) : Datum2 Γ (ι := fun _ => T) fun _ => i := ⟨fun _ => NatCoded.cd i, Primrec.const _, fun _ => rfl⟩
variable (K : Complexes.FirstOrder3.GaloisBasis)
include K
theorem morphism_id : HomogeneousSelfMap Γ Γ fun a => a := (K.mor Γ fun _ => Unit).1
theorem isIndex_fiber_snd : Datum2 (Γ.finiteIndex ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
theorem isIndex_comp (m : HomogeneousSelfMap Γ Δ σ) {v : ∀ a, ι a} (h : Datum2 Γ v) : Datum2 Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem isScalar_apply_comp (m : HomogeneousSelfMap Γ Δ σ) (v : Vec2 Γ x) {i : ∀ b, ι (σ b)} (h : Datum2 Δ i) : AdmissibleSubspaceSequence Δ fun b => x (σ b) (i b) := is_scalar_comp K (finiteIndex K m h) v
theorem isScalar_apply (v : Vec2 Γ x) {i : ∀ a, ι a} (h : Datum2 Γ i) : AdmissibleSubspaceSequence Γ fun a => x a (i a) := isScalar_apply_comp K (morphism_id K) v h
theorem isType_fin (h : bigN Γ n) : IsPrimrecBoundedIndex Γ fun a => Fin (n a) := (K.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) _).2.1 h
theorem isType_option2 (h : IsPrimrecBoundedIndex Γ ι) : IsPrimrecBoundedIndex Γ fun a => Option (ι a) := ((K.sort_closure_properties Γ ι ι fun _ => 0).2.2.1 h).1
theorem isType_prod (h : IsPrimrecBoundedIndex Γ ι) (h' : IsPrimrecBoundedIndex Γ κ) : IsPrimrecBoundedIndex Γ fun a => ι a × κ a := (((K.sort_closure_properties Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem isType_fin_arrow2 (t : IsPrimrecBoundedIndex Γ ι) (h : bigN Γ n) : IsPrimrecBoundedIndex Γ fun a => Fin (n a) → ι a := ((K.sort_closure_properties Γ ι ι n).2.2.1 t).2.1 h
theorem isIndex_fin_iff {v : ∀ a, Fin (n a)} : Datum2 Γ v ↔ bigN Γ fun a => (v a).1 := (K.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v
theorem isIndex_prod_iff {v : ∀ a, ι a × κ a} : Datum2 Γ v ↔ (Datum2 Γ fun a => (v a).1) ∧ Datum2 Γ fun a => (v a).2 := (K.sort_closure_properties Γ ι κ fun _ => 0).2.2.2.2.1 v
theorem isIndex_pair {i : ∀ a, ι a} {j : ∀ a, κ a} (h : Datum2 Γ i) (h' : Datum2 Γ j) : Datum2 Γ fun a => (i a, j a) := (isIndex_prod_iff K (v := fun a => (i a, j a))).2 ⟨h, h'⟩
theorem isIndex_fin_apply2 {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (h : Datum2 Γ w) (h' : Datum2 Γ i) : Datum2 Γ fun a => w a (i a) :=
  (K.sort_closure_properties Γ ι ι n).2.2.2.2.2.1 w i h h'
theorem isNat_add (h : bigN Γ n) (h' : bigN Γ u) : bigN Γ fun a => n a + u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_add
theorem isNat_mul (h : bigN Γ n) (h' : bigN Γ u) : bigN Γ fun a => n a * u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_mul
theorem isNat_pow (h : bigN Γ n) (h' : bigN Γ u) : bigN Γ fun a => n a ^ u a := (K.num.1 Γ n u h h').2.1
theorem isFormula_scalar_eq (h : AdmissibleSubspaceSequence Γ F) (h' : AdmissibleSubspaceSequence Γ G) : IsFormula Γ fun a => F a = G a := (K.termClosure_of_core.1 Γ F G h h').1
theorem isScalar_mul (h : AdmissibleSubspaceSequence Γ F) (h' : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => F a * G a := (K.termClosure_of_core.1 Γ F G h h').2.2.1
theorem isScalar_pow (h : AdmissibleSubspaceSequence Γ F) (h' : bigN Γ n) : AdmissibleSubspaceSequence Γ fun a => F a ^ n a := (K.termClosure_of_core.1 Γ F F h h).2.2.2.2.1 n h'
theorem isFormula_or (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a ∨ Q a := isFormula_congr (isFormula_imp K (o153732 K h) h') fun _ => or_iff_not_imp_left.symm
theorem isFormula_iff (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a ↔ Q a := isFormula_congr (isFormula_and2 K (isFormula_imp K h h') (isFormula_imp K h' h)) fun _ => iff_def.symm
theorem isVector_of_coords2 (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → AdmissibleSubspaceSequence Δ fun b => x (σ b) (i b)) : Vec2 Γ x := h _ _ (m768693 K) _ (isIndex_fiber_snd K)
theorem isSet_of_mem {S : ∀ a, Set (ι a → ℂ)} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, Vec2 Δ x → IsFormula Δ fun b => x b ∈ S (σ b)) : DefinableSetFamily Γ S :=
  h _ _ (is_morphism_fst K) _ (is_vector_snd K)
theorem isMatrix_comp {x : ∀ a, κ a → ι a → ℂ} (m : HomogeneousSelfMap Γ Δ σ) (h : weights5 Γ x) : weights5 Δ fun b => x (σ b) := by
  unfold weights5 at h ⊢
  exact (flattenMatrix K m h :)
theorem isMatrix_row {x : ∀ a, κ a → ι a → ℂ} (h : weights5 Γ x) {j : ∀ a, κ a} (hj : Datum2 Γ j) : Vec2 Γ fun a => x a (j a) := by
  unfold weights5 at h
  exact isVector_of_coords2 K (x := fun a => x a (j a)) fun _ _ m _ hi => (isScalar_apply_comp K m h (isIndex_pair K (isIndex_comp K m hj) hi) :)
theorem is_formula_exists_nat_le (hn : bigN Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ m, bigN Δ m → IsFormula Δ fun b => Φ (σ b) (m b)) : IsFormula Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ _ (is_index_unit K) n hn).1 Φ (h _ _ (m768693 K) _ (isIndex_fiber_snd K))
theorem isFormula_exists_scalar {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ c, AdmissibleSubspaceSequence Δ c → IsFormula Δ fun b => Φ (σ b) (c b)) : IsFormula Γ fun a => ∃ c, Φ a c :=
  isFormula_congr (ex K (is_index_unit K) (R := fun a x => Φ a (x ())) (h _ _ (is_morphism_fst K) _ (isScalar_apply_comp K (morphism_id K) (is_vector_snd K (Γ := Γ) (ι := fun _ => Unit)) (i := fun _ => ())
    ⟨fun _ => 0, Primrec.const 0, fun _ => rfl⟩ :)))
    fun _ => ⟨fun ⟨_, k⟩ => ⟨_, k⟩, fun ⟨c, k⟩ => ⟨fun _ => c, k⟩⟩
theorem isFormula_forall_scalar {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ c, AdmissibleSubspaceSequence Δ c → IsFormula Δ fun b => Φ (σ b) (c b)) : IsFormula Γ fun a => ∀ c, Φ a c :=
  isFormula_congr (o153732 K (isFormula_exists_scalar K (Φ := fun a c => ¬ Φ a c) fun Δ σ m c hc => o153732 K (h Δ σ m c hc))) fun _ => not_exists_not
section
variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t
theorem isFormula_forall_index {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → IsFormula Δ fun b => Φ (σ b) (i b)) : IsFormula Γ fun a => ∀ i, Φ a i :=
  (K.formula_closure_rules.2.2 Γ ι t).1 Φ (h _ _ (m768693 K) _ (isIndex_fiber_snd K))
theorem isFormula_exists_index {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → IsFormula Δ fun b => Φ (σ b) (i b)) : IsFormula Γ fun a => ∃ i, Φ a i :=
  isFormula_congr (o153732 K (isFormula_forall_index K t (Φ := fun a i => ¬ Φ a i) fun Δ σ m i hi => o153732 K (h Δ σ m i hi))) fun _ => not_forall_not
theorem isFormula_exists_vector {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, Vec2 Δ x → IsFormula Δ fun b => Φ (σ b) (x b)) : IsFormula Γ fun a => ∃ x, Φ a x :=
  ex K t (h _ _ (is_morphism_fst K) _ (is_vector_snd K))
theorem isFormula_forall_vector {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, Vec2 Δ x → IsFormula Δ fun b => Φ (σ b) (x b)) : IsFormula Γ fun a => ∀ x, Φ a x :=
  is_formula_forall_of_extension K t (h _ _ (is_morphism_fst K) _ (is_vector_snd K))
theorem isScalar_sum {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → AdmissibleSubspaceSequence Δ fun b => Φ (σ b) (i b)) : AdmissibleSubspaceSequence Γ fun a => ∑ i, Φ a i :=
  (K.termClosure_of_core.2.2.2 Γ ι t Φ (isVector_of_coords2 K h)).1
theorem isScalar_prod {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → AdmissibleSubspaceSequence Δ fun b => Φ (σ b) (i b)) : AdmissibleSubspaceSequence Γ fun a => ∏ i, Φ a i :=
  (K.termClosure_of_core.2.2.2 Γ ι t Φ (isVector_of_coords2 K h)).2.1
theorem isVector_iterate {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, Vec2 Δ x → Vec2 Δ fun b => φ (σ b) (x b)) (hn : bigN Γ n) (hx : Vec2 Γ x) :
    Vec2 Γ fun a => (φ a)^[n a] (x a) := (K.termClosure_of_core.2.2.2 Γ ι t x hx).2.2.2.2.2 φ n (h _ _ (is_morphism_fst K) _ (is_vector_snd K)) hn
theorem isFormula_vector_eq_zero (hx : Vec2 Γ x) : IsFormula Γ fun a => x a = 0 :=
  isFormula_congr (isFormula_forall_index K t (Φ := fun a i => x a i = 0) fun _ _ m _ hi => (is_formula_eq_zero K (isScalar_apply_comp K m hx hi) :)) fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
theorem isFormula_exists_scalar_multiple {y : ∀ a, ι a → ℂ} (hx : Vec2 Γ x) (hy : Vec2 Γ y) : IsFormula Γ fun a => ∃ c : ℂ, y a = c • x a :=
  isFormula_congr (isFormula_exists_scalar K (Φ := fun a c => ∀ i, y a i = c * x a i) fun Δ σ m c hc =>
           isFormula_forall_index K (is_index_comp K m t) (Φ := fun b i => y (σ b) i = c b * x (σ b) i) fun _ _ m' _ hi =>
             (isFormula_scalar_eq K (isScalar_apply_comp K m' (flattenMatrix K m hy) hi) (isScalar_mul K (is_scalar_comp K m' hc) (isScalar_apply_comp K m' (flattenMatrix K m hx) hi)) :))
    fun _ => exists_congr fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
variable [∀ a, Fintype (κ a)] (t' : IsPrimrecBoundedIndex Γ κ)
include t'
theorem isFormula_forall_matrix {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    weights5 Δ x → IsFormula Δ fun b => Φ (σ b) (x b)) : IsFormula Γ fun a => ∀ x, Φ a x :=
  isFormula_congr (isFormula_forall_vector K (isType_prod K t' t) (Φ := fun a y => Φ a fun j i => y (j, i)) fun Δ σ m y hy => h Δ σ m (fun b j i => y b (j, i)) hy)
    fun _ => ⟨fun H x => H fun p => x p.1 p.2, fun H _ => H _⟩
theorem isFormula_exists_matrix {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    weights5 Δ x → IsFormula Δ fun b => Φ (σ b) (x b)) : IsFormula Γ fun a => ∃ x, Φ a x :=
  isFormula_congr (o153732 K (isFormula_forall_matrix K t t' (Φ := fun a x => ¬ Φ a x) fun Δ σ m x hx => o153732 K (h Δ σ m x hx))) fun _ => not_forall_not
end
theorem isScalar_word_prod (hn : bigN Γ n) (hx : Vec2 Γ x) {w : ∀ a, Fin (n a) → ι a} (hw : Datum2 Γ w) : AdmissibleSubspaceSequence Γ fun a => ∏ i, x a (w a i) :=
  isScalar_prod K (isType_fin K hn) (Φ := fun a i => x a (w a i)) fun _ _ m _ hi => (isScalar_apply_comp K m hx (isIndex_fin_apply2 K (isIndex_comp K m hw) hi) :)
theorem isScalar_word_poly_eval [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι) (hn : bigN Γ n) (hx : Vec2 Γ x) {c : ∀ a, (Fin (n a) → ι a) → ℂ} (hc : Vec2 Γ c) :
    AdmissibleSubspaceSequence Γ fun a => ∑ w, c a w * ∏ i, x a (w i) :=
  isScalar_sum K (isType_fin_arrow2 K t hn) (Φ := fun a w => c a w * ∏ i, x a (w i)) fun _ _ m _ hw => by
    have h1 := isScalar_apply_comp K m hc hw
    have h2 := isScalar_word_prod K (is_nat_comp K m hn) (flattenMatrix K m hx) hw
    exact (isScalar_mul K h1 h2 :)
theorem isVector_curry_left {g : ∀ a, ι a × κ a → ℂ} (v : Vec2 Γ g) {i : ∀ a, ι a} (h : Datum2 Γ i) : Vec2 Γ fun a p => g a (i a, p) :=
  isMatrix_row K (x := fun a i p => g a (i, p)) v h
end SmoothHypersurfaces2.Vojta.Definable2
