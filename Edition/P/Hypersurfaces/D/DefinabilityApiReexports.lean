/- Reading edition
Re-exports closure properties of a definability structure, showing definable families stay
definable under options, sums, finite function types, bounded quantifiers, evaluation, and
option or sum eliminators.
-/

import P.AdditionalResults.D.DefinabilityRulesForIndexedFamilies

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces2.Vojta.DefinabilityApi
open MvPolynomial Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability

variable (K : GaloisBasis) {Γ Δ Θ : EncodedContext} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)]
  {n n' : Γ.α → ℕ} {x : ∀ a, ι a → ℂ} {F : Γ.α → ℂ}

theorem constants6 (c : ℕ) : bigN Γ fun _ => c := index_const Γ c
include K
theorem computable_comp3 (m : HomogeneousSelfMap Γ Δ σ) (m' : HomogeneousSelfMap Δ Θ τ) : HomogeneousSelfMap Γ Θ fun c => σ (τ c) := morphism_comp K m m'
theorem is_nat_comp (m : HomogeneousSelfMap Γ Δ σ) (h : bigN Γ n) : bigN Δ fun b => n (σ b) := (hSizeBound17 K m h :)
theorem is_index_sum (h : IsPrimrecBoundedIndex Γ ι) (h' : IsPrimrecBoundedIndex Γ κ) : IsPrimrecBoundedIndex Γ fun a => ι a ⊕ κ a := (((K.sort_closure_properties Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem isType_option (h : IsPrimrecBoundedIndex Γ ι) : IsPrimrecBoundedIndex Γ fun a => Option (ι a) := ((K.sort_closure_properties Γ ι ι fun _ => 0).2.2.1 h).1
theorem isType_fin_arrow (t : IsPrimrecBoundedIndex Γ ι) (hn : bigN Γ n) : IsPrimrecBoundedIndex Γ fun a => Fin (n a) → ι a := ((K.sort_closure_properties Γ ι ι n).2.2.1 t).2.1 hn
theorem isIndex_prod_components {v : ∀ a, ι a × κ a} (h : Datum2 Γ v) : (Datum2 Γ fun a => (v a).1) ∧ Datum2 Γ fun a => (v a).2 :=
  ((K.sort_closure_properties Γ ι κ fun _ => 0).2.2.2.2.1 _).1 h
theorem isIndex_fin_apply {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (hw : Datum2 Γ w) (hi : Datum2 Γ i) : Datum2 Γ fun a => w a (i a) :=
  (K.sort_closure_properties Γ ι (fun _ => Unit) n).2.2.2.2.2.1 w i hw hi
theorem isVector_of_coords (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → AdmissibleSubspaceSequence Δ fun b => x (σ b) (i b)) : Vec2 Γ x :=
  h _ _ (index_projection_morphism K Γ ι) _ (isIndex_snd K Γ ι)
theorem is_vector_fixed_row {p : ∀ a, κ a × ι a → ℂ} {r : ∀ a, κ a} (hp : Vec2 Γ p) (hr : Datum2 Γ r) : Vec2 Γ fun a k => p a (r a, k) :=
  isVector_of_coords K fun _ _ m _ hi => definable_comp_apply2 K m hp (hCofWeight K (hSizeBound17 K m hr) hi)
theorem isFormula_ne_zero (h : AdmissibleSubspaceSequence Γ F) : IsFormula Γ fun a => F a ≠ 0 := isFormula_not2 K (eq K h (definable_zero2 K Γ))
theorem isNat_pow2 (h : bigN Γ n) (h' : bigN Γ n') : bigN Γ fun a => n a ^ n' a := (K.num.1 Γ n n' h h').2.1
theorem is_scalar_nat_cast (h : bigN Γ n) : AdmissibleSubspaceSequence Γ fun a => (n a : ℂ) :=
  isScalar_congr (K.termClosure_of_core.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1) fun a => (Int.cast_natCast (n a)).symm
theorem is_scalar_unit_coordinate (Γ : EncodedContext) : AdmissibleSubspaceSequence (Γ.flattenMatrix fun _ => Unit) fun z => z.2 () :=
  (definable_apply K (family_snd2 K Γ fun _ => Unit) (index_const (Γ.flattenMatrix fun _ => Unit) ()) :)
theorem isFormula_exists_le (hn : bigN Γ n) {Φ : Γ.α → ℕ → Prop}
    (h : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ m : Δ.α → ℕ, bigN Δ m → IsFormula Δ fun b => Φ (σ b) (m b)) :
    IsFormula Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ (fun _ => Unit) (embed4 K Γ) n hn).1 Φ
    (h (Γ.finiteIndex fun _ => ℕ) Sigma.fst (index_projection_morphism K Γ fun _ => ℕ) (fun z => z.2) (isIndex_snd K Γ fun _ => ℕ))
theorem xc {Φ : Γ.α → ℂ → Prop}
    (h : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ c : Δ.α → ℂ, AdmissibleSubspaceSequence Δ c → IsFormula Δ fun b => Φ (σ b) (c b)) :
    IsFormula Γ fun a => ∃ c, Φ a c :=
  isFormula_congr (isFormula_exists_point K (embed4 K Γ) (P := fun z => Φ z.1 (z.2 ()))
    (h (Γ.flattenMatrix fun _ => Unit) Sigma.fst (morphism_sigma_fst K Γ fun _ => Unit) (fun z => z.2 ()) (is_scalar_unit_coordinate K Γ)))
    fun _ => ⟨fun ⟨c, h⟩ => ⟨fun _ => c, h⟩, fun ⟨x, h⟩ => ⟨x (), h⟩⟩

variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t
theorem is_formula_forall_vector {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, Vec2 Δ x → IsFormula Δ fun b => Φ (σ b) (x b)) :
    IsFormula Γ fun a => ∀ x, Φ a x :=
  isFormula_forall_vector2 K t (P := fun z => Φ z.1 z.2) (h _ _ (morphism_sigma_fst K Γ ι) _ (family_snd2 K Γ ι))
theorem is_formula_exists_vector {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, Vec2 Δ x → IsFormula Δ fun b => Φ (σ b) (x b)) :
    IsFormula Γ fun a => ∃ x, Φ a x :=
  isFormula_exists_point K t (P := fun z => Φ z.1 z.2) (h _ _ (morphism_sigma_fst K Γ ι) _ (family_snd2 K Γ ι))
theorem hActive {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → IsFormula Δ fun b => Φ (σ b) (i b)) :
    IsFormula Γ fun a => ∀ i, Φ a i :=
  isFormula_forall_index3 K t (P := fun z => Φ z.1 z.2) (h _ _ (index_projection_morphism K Γ ι) _ (isIndex_snd K Γ ι))
theorem isVector_sum_elim {z : ∀ a, κ a → ℂ} (hx : Vec2 Γ x) (hz : Vec2 Γ z) : Vec2 Γ fun a => Sum.elim (x a) (z a) :=
  (K.termClosure_of_core.2.2.2 Γ ι t x hx).2.2.2.1 κ z hz
theorem isVector_option_elim_one (hx : Vec2 Γ x) : Vec2 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.termClosure_of_core.2.2.2 Γ ι t x hx).2.2.1
theorem isVector_option_elim (hx : Vec2 Γ x) (hu : AdmissibleSubspaceSequence Γ F) : Vec2 Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  have s := ad K (isVector_option_elim_one K t hx) (segmentProfile K (hAbsBound4 K (index_projection_morphism K Γ fun a => Option (ι a)) (pathValue K hu (definable_one2 K Γ)))
    (isVector_option_elim_one K t (x := fun _ _ => 0) (definable_zero2 K _)))
  exact isScalar_congr s (by rintro ⟨a, _ | i⟩ <;> simp)

end SmoothHypersurfaces2.Vojta.DefinabilityApi
