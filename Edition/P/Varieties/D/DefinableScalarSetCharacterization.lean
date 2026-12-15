/- Reading edition
Characterizes local expansions of scalar sets through definable membership of pulled-back
values, and proves closure of definable values under sums, entry access, matrix inversion
and quantification.
-/

import P.Hypersurfaces.D.DefinabilityApiReexports

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E.FermionicMatrices
open MvPolynomial Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi

variable (K : GaloisBasis) {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {Z : Γ.α → Set ℂ}
include K

theorem isFormula_mem_of_admissible (m : HomogeneousSelfMap Γ Δ σ) (hDataZ : DefinableSetFamily Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) {F : Δ.α → ℂ} (h : AdmissibleSubspaceSequence Δ F) :
    IsFormula Δ fun b => F b ∈ Z (σ b) :=
  ((K.formula_closure_rules.2.2 Δ (fun _ => Unit) (embed4 K Δ)).2 (fun b x => x () ∈ Z (σ b)) (pS K m hDataZ :)).2 (fun b _ => F b)
    (hAbsBound4 K (index_projection_morphism K Δ fun _ => Unit) h :)

theorem local_expansion_of_pointwise_membership (h : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ c : Δ.α → ℂ, AdmissibleSubspaceSequence Δ c → IsFormula Δ fun b => c b ∈ Z (σ b)) :
    DefinableSetFamily Γ fun a => {u : Unit → ℂ | u () ∈ Z a} :=
  h (Γ.flattenMatrix fun _ => Unit) Sigma.fst (morphism_sigma_fst K Γ fun _ => Unit) (fun z => z.2 ()) (is_scalar_unit_coordinate K Γ)

theorem hasExpansion_family_of_pointwise {G : ∀ a, κ a → MvPolynomial (ι a) ℂ}
    (h : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ j : ∀ b, κ (σ b), Datum2 Δ j → IsDefinablePolynomialFamily Δ fun b => G (σ b) (j b)) :
    IsDefinablePolynomialFamily (Γ.finiteIndex κ) fun z => G z.1 z.2 := h _ _ (index_projection_morphism K Γ κ) _ (isIndex_snd K Γ κ)

theorem e2 (m : HomogeneousSelfMap Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : Vec2 Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    {j : ∀ b, ι (σ b)} (hi : Datum2 Δ i) (hj : Datum2 Δ j) : AdmissibleSubspaceSequence Δ fun b => g (σ b) (i b) (j b) := (definable_comp_apply2 K m hg (hCofWeight K hi hj :) :)

theorem row (m : HomogeneousSelfMap Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : Vec2 Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    (hi : Datum2 Δ i) : Vec2 Δ fun b => g (σ b) (i b) := (is_vector_fixed_row K (isVector_pullback K m hg :) hi :)

variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t

theorem admissible_sum_of_pointwise {x : ∀ a, ι a → ℂ} (h : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → AdmissibleSubspaceSequence Δ fun b => x (σ b) (i b)) :
    AdmissibleSubspaceSequence Γ fun a => ∑ i, x a i := (K.termClosure_of_core.2.2.2 Γ ι t x (isVector_of_coords K h)).1

theorem isFormula_mul_eq_one [∀ a, DecidableEq (ι a)] {g g' : ∀ a, Matrix (ι a) (ι a) ℂ} (hg : Vec2 Γ fun a (u : ι a × ι a) => g a u.1 u.2)
    (hg' : Vec2 Γ fun a (u : ι a × ι a) => g' a u.1 u.2) : IsFormula Γ fun a => g a * g' a = 1 := by
  refine isFormula_congr (P := fun a => ∀ i j, (i = j → ∑ k, g a i k * g' a k j = 1) ∧ (¬ i = j → ∑ k, g a i k * g' a k j = 0))
    (hActive K t fun Δ σ m i hi => hActive K (hOrth3 K m t :) fun Θ τ m' j hj => ?_) fun a => Matrix.ext_iff.symm.trans
      (forall₂_congr fun i j => by rw [Matrix.mul_apply, Matrix.one_apply]; by_cases e : i = j <;> simp [e])
  have M := computable_comp3 K m m'
  have s : AdmissibleSubspaceSequence Θ fun c => ∑ k, g (σ (τ c)) (i (τ c)) k * g' (σ (τ c)) k (j c) := admissible_sum_of_pointwise K (hOrth3 K M t :) fun Ξ ρ m'' k hk =>
    (segmentProfile K (e2 K (computable_comp3 K M m'' :) hg (hSizeBound17 K (computable_comp3 K m' m'' :) hi :) hk :) (e2 K (computable_comp3 K M m'' :) hg' hk (hSizeBound17 K m'' hj :) :) :)
  have d := isFormula_index_eq3 K (hSizeBound17 K m' hi :) hj
  exact (isFormula_and2 K (isFormula_imp K d (eq K s (definable_one2 K Θ))) (isFormula_imp K (isFormula_not2 K d) (eq K s (definable_zero2 K Θ))) :)

variable [∀ a, Fintype (κ a)] (t' : IsPrimrecBoundedIndex Γ κ) {Φ : ∀ a, (κ a → ι a → ℂ) → Prop}
  (h : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    (Vec2 Δ fun b (u : κ (σ b) × ι (σ b)) => x b u.1 u.2) → IsFormula Δ fun b => Φ (σ b) (x b))
include t' h

theorem isFormula_exists_matrix2 : IsFormula Γ fun a => ∃ x, Φ a x :=
  isFormula_congr (is_formula_exists_vector K (lift6 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun ⟨x, e⟩ => ⟨fun u => x u.1 u.2, e⟩, fun ⟨_, e⟩ => ⟨_, e⟩⟩

theorem isFormula_forall_matrix2 : IsFormula Γ fun a => ∀ x, Φ a x :=
  isFormula_congr (is_formula_forall_vector K (lift6 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun e _ => e _, fun e x => e fun u => x u.1 u.2⟩

end ProjectiveVarieties2.E.FermionicMatrices
