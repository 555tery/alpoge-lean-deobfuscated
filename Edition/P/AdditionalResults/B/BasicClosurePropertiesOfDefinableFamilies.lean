/- Reading edition
Collects elementary closure lemmas for definable predicates and families, covering Boolean
connectives, constants, successor, sum types, morphism pullbacks, coordinate projections,
quantifiers, membership, set inclusion, equality and images.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms
set_option autoImplicit false
noncomputable section
namespace Complexes.FormulaClosureLemmas
open MvPolynomial Complexes.FirstOrder3
variable {Γ Δ Θ : EncodedContext} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {P Q : Γ.α → Prop} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {N : Γ.α → ℕ}
theorem isFormula_of_iff2 (h : IsFormula Γ P) (e : ∀ a, P a ↔ Q a) : IsFormula Γ Q := h.imp fun _ k => ⟨k.1, fun a => (e a).symm.trans (k.2 a)⟩
theorem bound_const (c : ℕ) : bigN Γ fun _ => c := ⟨fun _ => c, Primrec.const c, fun _ => rfl⟩
theorem bound_succ (h : bigN Γ N) : bigN Γ fun a => N a + 1 := h.elim fun g k => ⟨fun x => g x + 1, Primrec.succ.comp k.1, fun a => congrArg (· + 1) (k.2 a)⟩
variable (K : GaloisBasis)
include K
theorem o153732 (h : IsFormula Γ P) : IsFormula Γ fun a => ¬ P a := (K.formula_closure_rules.1 Γ P P h).1
theorem isFormula_and2 (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a ∧ Q a := (K.formula_closure_rules.1 Γ P Q h).2 h'
theorem isFormula_imp (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a → Q a := isFormula_of_iff2 (o153732 K (isFormula_and2 K h (o153732 K h'))) fun _ => by tauto
theorem le {M : Γ.α → ℕ} (h : bigN Γ N) (h' : bigN Γ M) : IsFormula Γ fun a => N a ≤ M a := K.formula_closure_rules.2.1 _ _ ((K.num.1 Γ N M h h').2.2.2 _ Primrec.nat_le)
theorem sort_unit : IsPrimrecBoundedIndex Γ fun _ => Unit := (K.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem sort_fin_succ (h : bigN Γ N) : IsPrimrecBoundedIndex Γ fun a => Fin (N a + 1) := (K.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) _).2.1 (bound_succ h)
theorem sort_sum2 (h : IsPrimrecBoundedIndex Γ ι) (h' : IsPrimrecBoundedIndex Γ κ) : IsPrimrecBoundedIndex Γ fun a => ι a ⊕ κ a := (((K.sort_closure_properties Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem m768693 : HomogeneousSelfMap Γ (Γ.finiteIndex ι) Sigma.fst := (K.mor Γ ι).2.1
theorem morphism_sigma_fst2 : HomogeneousSelfMap Γ (Γ.flattenMatrix ι) Sigma.fst := (K.mor Γ ι).2.2.1
theorem family_snd : Vec2 (Γ.flattenMatrix ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
theorem morphism_comp3 (m : HomogeneousSelfMap Γ Δ σ) (m' : HomogeneousSelfMap Δ Θ τ) : HomogeneousSelfMap Γ Θ fun c => σ (τ c) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem isFormula_comp2 (m : HomogeneousSelfMap Γ Δ σ) (h : IsFormula Γ P) : IsFormula Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem definable_comp (m : HomogeneousSelfMap Γ Δ σ) {F : Γ.α → ℂ} (h : AdmissibleSubspaceSequence Γ F) : AdmissibleSubspaceSequence Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem sort_comp2 (m : HomogeneousSelfMap Γ Δ σ) (h : IsPrimrecBoundedIndex Γ ι) : IsPrimrecBoundedIndex Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem bound_comp (m : HomogeneousSelfMap Γ Δ σ) (h : bigN Γ N) : bigN Δ fun b => N (σ b) := ((K.mor Γ fun _ => ℕ).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 N h
theorem polyFamily_comp (m : HomogeneousSelfMap Γ Δ σ) {A : ∀ a, MvPolynomial (ι a) ℂ} (h : IsDefinablePolynomialFamily Γ A) : IsDefinablePolynomialFamily Δ fun b => A (σ b) :=
  ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem finiteIndex (m : HomogeneousSelfMap Γ Δ σ) {v : ∀ b, ι (σ b)} (h : Datum2 Δ v) : HomogeneousSelfMap (Γ.finiteIndex ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v h
variable {S T : ∀ a, Set (ι a → ℂ)} {x y : ∀ a, ι a → ℂ}
theorem constructible_comp (m : HomogeneousSelfMap Γ Δ σ) (h : DefinableSetFamily Γ S) : DefinableSetFamily Δ fun b => S (σ b) := isFormula_comp2 K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h
theorem flattenMatrix (m : HomogeneousSelfMap Γ Δ σ) (h : Vec2 Γ x) : Vec2 Δ fun b => x (σ b) :=
  definable_comp K (finiteIndex K (morphism_comp3 K m (m768693 K (ι := fun b => ι (σ b)))) (K.mor Δ fun b => ι (σ b)).2.2.2.1) h
theorem evalCoeffs {p : ∀ a, ι a ⊕ κ a → ℂ} (h : Vec2 Γ p) : Vec2 Γ fun a => p a ∘ .inl :=
  definable_comp K (finiteIndex K (ι := fun a => ι a ⊕ κ a) (m768693 K (ι := ι))
    ((K.sort_closure_properties (Γ.finiteIndex ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ ι).2.2.2.1).2.1) h
theorem family_comp_inr {p : ∀ a, ι a ⊕ κ a → ℂ} (h : Vec2 Γ p) : Vec2 Γ fun a => p a ∘ .inr :=
  definable_comp K (finiteIndex K (ι := fun a => ι a ⊕ κ a) (m768693 K (ι := κ))
    ((K.sort_closure_properties (Γ.finiteIndex κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ κ).2.2.2.1).2.2.1) h
theorem isFormula_eq_zero {F : Γ.α → ℂ} (h : AdmissibleSubspaceSequence Γ F) : IsFormula Γ fun a => F a = 0 :=
  isFormula_of_iff2 (K.termClosure_of_core.1 Γ _ _ h (K.termClosure_of_core.1 Γ F F h h).2.2.2.1).1 fun _ => by rw [sub_self]
variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t
theorem isFormula_forall_point2 {R : ∀ a, (ι a → ℂ) → Prop} (h : IsFormula (Γ.flattenMatrix ι) fun z => R z.1 z.2) : IsFormula Γ fun a => ∀ x, R a x := ((K.formula_closure_rules.2.2 Γ ι t).2 R h).1
theorem ex {R : ∀ a, (ι a → ℂ) → Prop} (h : IsFormula (Γ.flattenMatrix ι) fun z => R z.1 z.2) : IsFormula Γ fun a => ∃ x, R a x :=
  isFormula_of_iff2 (o153732 K (isFormula_forall_point2 K t (R := fun a x => ¬ R a x) (o153732 K h))) fun _ => not_forall_not
theorem isFormula_mem (h : DefinableSetFamily Γ S) (v : Vec2 Γ x) : IsFormula Γ fun a => x a ∈ S a := ((K.formula_closure_rules.2.2 Γ ι t).2 (fun a x => x ∈ S a) h).2 x v
theorem isFormula_family_eq2 (h : Vec2 Γ x) (h' : Vec2 Γ y) : IsFormula Γ fun a => x a = y a :=
  isFormula_of_iff2 ((K.formula_closure_rules.2.2 Γ ι t).1 (fun a i => x a i = y a i) (K.termClosure_of_core.1 _ _ _ h h').1) fun _ => funext_iff.symm
theorem nz : DefinableSetFamily Γ fun a => {x : ι a → ℂ | x ≠ 0} :=
  o153732 K (isFormula_of_iff2 ((K.formula_closure_rules.2.2 (Γ.flattenMatrix ι) _ (sort_comp2 K (morphism_sigma_fst2 K) t)).1 (fun z i => z.2 i = 0) (isFormula_eq_zero K (family_snd K))) fun _ => funext_iff.symm)
theorem isFormula_subset (h : DefinableSetFamily Γ S) (h' : DefinableSetFamily Γ T) : IsFormula Γ fun a => S a ⊆ T a := isFormula_forall_point2 K t (R := fun a x => x ∈ S a → x ∈ T a) (isFormula_imp K h h')
theorem isFormula_set_eq (h : DefinableSetFamily Γ S) (h' : DefinableSetFamily Γ T) : IsFormula Γ fun a => S a = T a := isFormula_of_iff2 (isFormula_and2 K (isFormula_subset K t h h') (isFormula_subset K t h' h)) fun _ => Set.Subset.antisymm_iff.symm
theorem family_sumElim2 {z : ∀ a, κ a → ℂ} (h : Vec2 Γ x) (h' : Vec2 Γ z) : Vec2 Γ fun a => Sum.elim (x a) (z a) := (K.termClosure_of_core.2.2.2 Γ ι t x h).2.2.2.1 κ z h'
theorem constructible_image [∀ a, Fintype (κ a)] (t' : IsPrimrecBoundedIndex Γ κ) {φ : ∀ a, (ι a → ℂ) → κ a → ℂ} (h : DefinableSetFamily Γ S) (v : Vec2 (Γ.flattenMatrix ι) fun z => φ z.1 z.2) :
    DefinableSetFamily Γ fun a => φ a '' S a :=
  ex K (Γ := Γ.flattenMatrix κ) (sort_comp2 K (morphism_sigma_fst2 K) t) (R := fun z x => x ∈ S z.1 ∧ φ z.1 x = z.2) (isFormula_and2 K (constructible_comp K (morphism_sigma_fst2 K) h)
    (isFormula_family_eq2 K (sort_comp2 K (morphism_comp3 K (morphism_sigma_fst2 K) (morphism_sigma_fst2 K)) t') (flattenMatrix K ((K.mor Γ ι).2.2.2.2.2 (Γ.flattenMatrix κ) _ (morphism_sigma_fst2 K)).2.2.1 v) (flattenMatrix K (morphism_sigma_fst2 K) (family_snd K))))
end Complexes.FormulaClosureLemmas
