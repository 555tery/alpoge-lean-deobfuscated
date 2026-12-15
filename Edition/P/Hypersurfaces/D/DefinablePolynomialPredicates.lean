/- Reading edition
Shows that integer and complex polynomial families, their evaluations, partial
derivatives, coefficients, linear substitutions and bounded-height predicates are
definable, then combines these to establish several packaged definability statements.
-/

import P.Hypersurfaces.C.ComplexPolynomialEncodingFacts
import P.Hypersurfaces.D.DefinabilityCoreClosureLemmas
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace SmoothHypersurfaces2.Vojta.Definable2
open MvPolynomial Complexes.FirstOrder3
variable {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {ι : Γ.α → Type} [∀ a, NatCoded (ι a)] {n b : Γ.α → ℕ} {F G : Γ.α → ℂ} {x y : ∀ a, ι a → ℂ}
def isIntVector (Γ : EncodedContext) {ι : Γ.α → Type} [∀ a, NatCoded (ι a)] (c : ∀ a, ι a → ℤ) : Prop := Vec2 Γ fun a i => (c a i : ℂ)
def isIntPolyFamily (Γ : EncodedContext) {ι : Γ.α → Type} [∀ a, NatCoded (ι a)] (P : ∀ a, MvPolynomial (ι a) ℤ) : Prop := IsDefinablePolynomialFamily Γ fun a => complexify (P a)
theorem isScalar_congr (h : AdmissibleSubspaceSequence Γ F) (e : ∀ a, F a = G a) : AdmissibleSubspaceSequence Γ G := (_root_.funext e : F = G) ▸ h
theorem isPolyFamily_congr {A B : ∀ a, MvPolynomial (ι a) ℂ} (h : IsDefinablePolynomialFamily Γ A) (e : ∀ a, A a = B a) : IsDefinablePolynomialFamily Γ B := (_root_.funext e : A = B) ▸ h
variable (K : Complexes.FirstOrder3.GaloisBasis)
include K
theorem isScalar_add (h : AdmissibleSubspaceSequence Γ F) (h' : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => F a + G a := (K.termClosure_of_core.1 Γ F G h h').2.1
theorem isScalar_one : AdmissibleSubspaceSequence Γ fun _ => (1 : ℂ) := isScalar_congr (K.termClosure_of_core.2.1 Γ (fun _ => 1) (index_const (1 : ℤ))) fun _ => Int.cast_one
theorem isFormula_index_eq {i j : ∀ a, ι a} (h : Datum2 Γ i) (h' : Datum2 Γ j) : IsFormula Γ fun a => i a = j a :=
  K.formula_closure_rules.2.1 Γ _ (((K.sort_closure_properties Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.1 j h')
theorem isIndex_none : Datum2 Γ fun a => (none : Option (ι a)) := (K.sort_closure_properties Γ ι ι fun _ => 0).2.2.2.2.2.2.2
theorem isIndex_some {i : ∀ a, ι a} (h : Datum2 Γ i) : Datum2 Γ fun a => some (i a) := ((K.sort_closure_properties Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).1
theorem isScalar_encodeIndex {i : ∀ a, ι a} (h : Datum2 Γ i) (h' : bigN Γ n) : AdmissibleSubspaceSequence Γ fun a => ((hDist7 (n a) (i a) : ℤ) : ℂ) :=
  K.termClosure_of_core.2.1 Γ _ (((K.sort_closure_properties Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.2 n h')
theorem isIntVector_encodeIndex (h' : bigN Γ n) : isIntVector Γ fun a (i : ι a) => hDist7 (n a) i :=
  isVector_of_coords2 K (x := fun a (i : ι a) => ((hDist7 (n a) i : ℤ) : ℂ)) fun _ _ m _ hi => (isScalar_encodeIndex K hi (is_nat_comp K m h') :)
theorem isIntPolyFamily_comp (m : HomogeneousSelfMap Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℤ} (h : isIntPolyFamily Γ P) : isIntPolyFamily Δ fun c => P (σ c) := by
  unfold isIntPolyFamily at h ⊢
  exact (is_polynomial_comp K m h :)
variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t
theorem isFormula_exists_bounded_int_vector (hn : bigN Γ n) {Φ : ∀ a, (ι a → ℤ) → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ c : ∀ b, ι (σ b) → ℤ, isIntVector Δ c → IsFormula Δ fun b => Φ (σ b) (c b)) :
    IsFormula Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ n a) ∧ Φ a c := by
  have d := isIndex_fiber_snd K (Γ := Γ) (ι := fun _ => ℕ)
  have z := isIntVector_encodeIndex K (Γ := Γ.finiteIndex fun _ => ℕ) (ι := fun z => ι z.1) d
  have f := h (Γ.finiteIndex fun _ => ℕ) Sigma.fst (m768693 K) _ z
  exact (K.bdd Γ ι t n hn).2 Φ f
theorem isPolyFamily_wordPoly (hn : bigN Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℂ} (h : Vec2 Γ c) : IsDefinablePolynomialFamily Γ fun a => polyOfCoeffs9 (c a) := ((K.right_base_of_compatible_forms Γ ι t).1 n hn).2.1 c h
theorem isIntPolyFamily_wordPoly (hn : bigN Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℤ} (h : isIntVector Γ c) : isIntPolyFamily Γ fun a => wordPolynomial (c a) :=
  isPolyFamily_congr (isPolyFamily_wordPoly K t hn (c := fun a w => (c a w : ℂ)) h) fun a => wordPoly_intCast (c a)
theorem isFormula_exists_bounded_poly (hb : bigN Γ b) {Φ : ∀ a, MvPolynomial (ι a) ℤ → Prop}
    (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ P : ∀ c, MvPolynomial (ι (σ c)) ℤ, isIntPolyFamily Δ P → IsFormula Δ fun c => Φ (σ c) (P c)) : IsFormula Γ fun a => ∃ P, HasBoundedWordRepresentation (b a) P ∧ Φ a P := by
  have y := isType_fin_arrow2 K (isType_option2 K t) hb
  refine isFormula_congr (isFormula_exists_bounded_int_vector K y hb (Φ := fun a c => Φ a (wordPolynomial c)) fun Δ σ m c hc => ?_) fun a => exists_bounded_int_coeffs_iff (Φ a)
  have t' := is_index_comp K m t
  have b' := is_nat_comp K m hb
  have p := isIntPolyFamily_wordPoly K t' b' hc
  exact h Δ σ m _ p
theorem isScalar_eval {A : ∀ a, MvPolynomial (ι a) ℂ} (h : IsDefinablePolynomialFamily Γ A) (hx : Vec2 Γ x) : AdmissibleSubspaceSequence Γ fun a => eval (x a) (A a) :=
  (K.termClosure_of_core.2.2.2 Γ ι t x hx).2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem isPolyFamily_pderiv {A : ∀ a, MvPolynomial (ι a) ℂ} (h : IsDefinablePolynomialFamily Γ A) {i : ∀ a, ι a} (hi : Datum2 Γ i) : IsDefinablePolynomialFamily Γ fun a => pderiv (i a) (A a) := ((K.right_base_of_compatible_forms Γ ι t).2 A h).1 i hi
theorem isScalar_aeval_int {P : ∀ a, MvPolynomial (ι a) ℤ} (h : isIntPolyFamily Γ P) (hx : Vec2 Γ x) : AdmissibleSubspaceSequence Γ fun a => aeval (x a) (P a) :=
  isScalar_congr (isScalar_eval K t (A := fun a => complexify (P a)) h hx) fun a => eval_mapToComplex (x a) (P a)
theorem isIntPolyFamily_pderiv {P : ∀ a, MvPolynomial (ι a) ℤ} (h : isIntPolyFamily Γ P) {i : ∀ a, ι a} (hi : Datum2 Γ i) : isIntPolyFamily Γ fun a => pderiv (i a) (P a) :=
  isPolyFamily_congr (isPolyFamily_pderiv K t (A := fun a => complexify (P a)) h hi) fun a => pderiv_mapToComplex (i a) (P a)
theorem isFormula_exists_coeff_eq {A : ∀ a, MvPolynomial (ι a) ℂ} (h : IsDefinablePolynomialFamily Γ A) (h' : AdmissibleSubspaceSequence Γ F) : IsFormula Γ fun a => ∃ m, (A a).coeff m = F a := by
  have s := ((K.right_base_of_compatible_forms Γ ι t).2 A h).2.1
  have v : Vec2 Γ fun a (_ : Unit) => F a := (is_scalar_comp K (m768693 K (Γ := Γ) (ι := fun _ => Unit)) h' :)
  exact (hMeetEq K (is_index_unit K) s v :)
theorem isVector_option_elim2 (h : AdmissibleSubspaceSequence Γ F) (hx : Vec2 Γ x) : Vec2 Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  classical
  have v : Vec2 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.termClosure_of_core.2.2.2 Γ ι t x hx).2.2.1
  refine isVector_of_coords2 K (x := fun a (o : Option (ι a)) => o.elim (F a) (x a)) fun Δ σ m o ho => ?_
  have a1 := is_scalar_comp K m h
  have a2 := isScalar_apply_comp K m v ho
  have a3 := isFormula_index_eq K ho (isIndex_none K (Γ := Δ) (ι := fun c => ι (σ c)))
  refine isScalar_congr ((K.termClosure_of_core.1 Δ _ _ a1 a2).2.2.2.2.2 _ a3) fun c => ?_
  show (if o c = none then F (σ c) else (o c).elim 1 (x (σ c))) = (o c).elim (F (σ c)) (x (σ c))
  cases o c <;> simp

theorem isFormula_boundedValue (hb : bigN Γ b) (hy : Vec2 Γ y) (h : AdmissibleSubspaceSequence Γ F) : IsFormula Γ fun a => Val (b a) (y a) (F a) :=
  isFormula_exists_bounded_poly K t hb (Φ := fun a P => aeval (y a) P = F a) fun Δ σ m P hP => by
    have t' := is_index_comp K m t
    have y' := flattenMatrix K m hy
    have a1 := isScalar_aeval_int K t' hP y'
    have a2 := is_scalar_comp K m h
    exact (isFormula_scalar_eq K a1 a2 :)
theorem isFormula_boundedRelation (hb : bigN Γ b) (hy : Vec2 Γ y) (h : AdmissibleSubspaceSequence Γ F) : IsFormula Γ fun a => HasBoundedRationalExpression (b a) (y a) (F a) :=
  isFormula_exists_scalar K (Φ := fun a s => s ≠ 0 ∧ Val (b a) (y a) s ∧ Val (b a) (y a) (s * F a)) fun Δ σ m s hs => by
    have t' := is_index_comp K m t
    have b' := is_nat_comp K m hb
    have y' := flattenMatrix K m hy
    have f := isScalar_mul K hs (is_scalar_comp K m h)
    have a := isFormula_and2 K (o153732 K (is_formula_eq_zero K hs)) (isFormula_and2 K (isFormula_boundedValue K t' b' y' hs) (isFormula_boundedValue K t' b' y' f))
    exact a
theorem isFormula_boundedAnnihilating (hb : bigN Γ b) (hy : Vec2 Γ y) (h : AdmissibleSubspaceSequence Γ F) : IsFormula Γ fun a => HasBoundedAlgebraicRelation (b a) (y a) (F a) :=
  isFormula_exists_vector K (isType_fin K hb) (Φ := fun a c => c ≠ 0 ∧ (∀ k, Val (b a) (y a) (c k)) ∧ ∑ k, c k * F a ^ (k : ℕ) = 0) fun Δ σ m c hc => by
    have b' := is_nat_comp K m hb
    have f := isType_fin K b'
    have a1 := o153732 K (isFormula_vector_eq_zero K f hc)
    have a2 : IsFormula Δ fun z => ∀ k, Val (b (σ z)) (y (σ z)) (c z k) :=
      isFormula_forall_index K f (Φ := fun z k => Val (b (σ z)) (y (σ z)) (c z k)) fun Θ τ m' k hk => by
        have M := computable_comp3 K m m'
        have t₂ := is_index_comp K M t
        have b₂ := is_nat_comp K M hb
        have y₂ := flattenMatrix K M hy
        have c₂ := isScalar_apply_comp K m' hc hk
        exact (isFormula_boundedValue K t₂ b₂ y₂ c₂ :)
    have a3 : AdmissibleSubspaceSequence Δ fun z => ∑ k, c z k * F (σ z) ^ (k : ℕ) :=
      isScalar_sum K f (Φ := fun z k => c z k * F (σ z) ^ (k : ℕ)) fun Θ τ m' k hk => by
        have M := computable_comp3 K m m'
        have c₂ := isScalar_apply_comp K m' hc hk
        have k' : bigN Θ fun z => (k z).1 := (isIndex_fin_iff K (n := fun z => b (σ (τ z)))).1 hk
        have f₂ := is_scalar_comp K M h
        exact (isScalar_mul K c₂ (isScalar_pow K f₂ k') :)
    have a := isFormula_and2 K a1 (isFormula_and2 K a2 (is_formula_eq_zero K a3))
    exact a
theorem isFormula_boundedGeneric (hb : bigN Γ b) (hy : Vec2 Γ y) : IsFormula Γ fun a => GridBoundary (b a) (y a) := by
  refine isFormula_congr (o153732 K (isFormula_exists_bounded_poly K t hb (Φ := fun a P => aeval (y a) P = 0 ∧ ¬ ∀ x : ι a → ℂ, aeval x P = 0) fun Δ σ m P hP => ?_)) fun a => no_vanishing_bounded_poly_iff (b a) (y a)
  have t' := is_index_comp K m t
  have y' := flattenMatrix K m hy
  have a1 := is_formula_eq_zero K (isScalar_aeval_int K t' hP y')
  have a2 : IsFormula Δ fun z => ∀ x : ι (σ z) → ℂ, aeval x (P z) = 0 :=
    isFormula_forall_vector K t' (Φ := fun z x => aeval x (P z) = 0) fun Θ τ m' x hx => by
      have t₂ := is_index_comp K m' t'
      have P₂ := isIntPolyFamily_comp K m' hP
      exact (is_formula_eq_zero K (isScalar_aeval_int K t₂ P₂ hx) :)
  exact (isFormula_and2 K a1 (o153732 K a2) :)
theorem isFormula_boundedRelative (hb : bigN Γ b) (hy : Vec2 Γ y) (h : AdmissibleSubspaceSequence Γ F) (hx : Vec2 Γ x) : IsFormula Γ fun a => HasBoundedImplicitDerivative (b a) (y a) (F a) (x a) := by
  have o := isType_option2 K t
  have e := isVector_option_elim2 K t h hy
  obtain ⟨z, hz, hzEq⟩ : ∃ z : ∀ a, Option (ι a) → ℂ, Vec2 Γ z ∧ ∀ a, z a = fun o : Option (ι a) => o.elim (F a) (y a) := ⟨_, e, fun _ => rfl⟩
  refine isFormula_congr (isFormula_exists_bounded_poly K o hb (Φ := fun a R => aeval (z a) R = 0 ∧ aeval (z a) (pderiv none R) ≠ 0 ∧
    ∀ i, aeval (z a) (pderiv (some i) R) + x a i * aeval (z a) (pderiv none R) = 0) fun Δ σ m R hR => ?_) fun a => by rw [hzEq]; exact Iff.rfl
  have t' := is_index_comp K m t
  have o' := isType_option2 K t'
  have z' := flattenMatrix K m hz
  have a1 := is_formula_eq_zero K (isScalar_aeval_int K o' hR z')
  have d := isScalar_aeval_int K o' (isIntPolyFamily_pderiv K o' hR (isIndex_none K (Γ := Δ) (ι := fun c => ι (σ c)))) z'
  have a3 : IsFormula Δ fun c => ∀ i, aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0 :=
    isFormula_forall_index K t' (Φ := fun c i => aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0) fun Θ τ m' i hi => by
      have M := computable_comp3 K m m'
      have o₂ := is_index_comp K M o
      have z₂ := flattenMatrix K M hz
      have R₂ := isIntPolyFamily_comp K m' hR
      have s := isIndex_some K hi
      have hAnalytic50 := isScalar_aeval_int K o₂ (isIntPolyFamily_pderiv K o₂ R₂ s) z₂
      have hFormula10 := isScalar_apply_comp K M hx hi
      have hDenom := is_scalar_comp K m' d
      exact (is_formula_eq_zero K (isScalar_add K hAnalytic50 (isScalar_mul K hFormula10 hDenom)) :)
  have a := isFormula_and2 K a1 (isFormula_and2 K (o153732 K (is_formula_eq_zero K d)) a3)
  exact a
end SmoothHypersurfaces2.Vojta.Definable2

namespace SmoothHypersurfaces2.Vojta.Definable2
open MvPolynomial Complexes.FirstOrder3
variable (K : Complexes.FirstOrder3.GaloisBasis) {Γ : EncodedContext} {n : Γ.α → ℕ} (hn : bigN Γ n)
include K hn

theorem isPolyFamily_layeredForm {d N : Γ.α → ℕ} (hd : bigN Γ d) {y : ∀ a, FormCertificateIndex (n a) (d a) (N a) → ℂ} (hy : Vec2 Γ y) : IsDefinablePolynomialFamily Γ fun a => formOfCoefficients (y a) := by
  refine ⟨⟨d, hd, fun a => totalDegree_layeredForm_le (y a)⟩, ?_⟩
  have m := is_morphism_fst K (Γ := Γ) (ι := fun a => Fin (n a))
  have f := is_index_comp K m (isType_fin K hn)
  have d' := is_nat_comp K m hd
  have c := flattenMatrix K m (evalCoeffs K hy)
  have x := is_vector_snd K (Γ := Γ) (ι := fun a => Fin (n a))
  have a := isScalar_word_poly_eval K f d' x c
  exact isScalar_congr a fun z => eval_layeredForm (y z.1) z.2

theorem isFormula_jacobianCertificate {d N : Γ.α → ℕ} (hd : bigN Γ d) (hN : bigN Γ N) {y : ∀ a, FormCertificateIndex (n a) (d a) (N a) → ℂ} (hy : Vec2 Γ y) : IsFormula Γ fun a => HasJacobianPowerIdentity (y a) := by
  have f := isType_fin K hn
  have p := isPolyFamily_layeredForm K hn hd hy
  have r := is_vector_comp_inr K hy
  refine isFormula_congr (isFormula_forall_index K f (Φ := fun a i => ∀ x : Fin (n a) → ℂ, x i ^ N a = ∑ j, eval x (polyOfCoeffs9 fun w => y a (.inr ((i, j), w))) * eval x (pderiv j (formOfCoefficients (y a))))
    fun Δ σ m i hi => ?_) fun a => jacobian_certificate_iff (y a)
  have f₁ := is_index_comp K m f
  refine isFormula_forall_vector K f₁ (Φ := fun c x => x (i c) ^ N (σ c) = ∑ j, eval x (polyOfCoeffs9 fun w => y (σ c) (.inr ((i c, j), w))) * eval x (pderiv j (formOfCoefficients (y (σ c)))))
    fun Θ τ m' x hx => ?_
  have M := computable_comp3 K m m'
  have f₂ := is_index_comp K M f
  have i₂ := isIndex_comp K m' hi
  have N₂ := is_nat_comp K M hN
  have a1 := isScalar_pow K (isScalar_apply K hx i₂) N₂
  have a2 : AdmissibleSubspaceSequence Θ fun c => ∑ j, eval (x c) (polyOfCoeffs9 fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (formOfCoefficients (y (σ (τ c))))) :=
    isScalar_sum K f₂ (Φ := fun c j => eval (x c) (polyOfCoeffs9 fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (formOfCoefficients (y (σ (τ c))))))
      fun Λ ρ m'' j hj => by
        have M' := computable_comp3 K M m''
        have f₃ := is_index_comp K M' f
        have N₃ := is_nat_comp K M' hN
        have x₃ := flattenMatrix K m'' hx
        have i₃ := isIndex_comp K m'' i₂
        have r₃ := flattenMatrix K M' r
        have p₃ := is_polynomial_comp K M' p
        have q := isIndex_pair K i₃ hj
        have c := isVector_curry_left K r₃ q
        have hAnalytic50 := isScalar_eval K f₃ (isPolyFamily_wordPoly K f₃ N₃ c) x₃
        have hFormula10 := isScalar_eval K f₃ (isPolyFamily_pderiv K f₃ p₃ hj) x₃
        exact (isScalar_mul K hAnalytic50 hFormula10 :)
  exact (isFormula_scalar_eq K a1 a2 :)

theorem isPolyFamily_subst {g : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : weights5 Γ g) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : IsDefinablePolynomialFamily Γ F) :
    IsDefinablePolynomialFamily Γ fun a => subst (Matrix.of (g a)) (F a) := by
  have f := isType_fin K hn
  obtain ⟨N, hN, h⟩ := hF.1
  refine ⟨⟨N, hN, fun a => (totalDegree_subst_le _ _).trans (h a)⟩, ?_⟩
  have m := is_morphism_fst K (Γ := Γ) (ι := fun a => Fin (n a))
  have f₁ := is_index_comp K m f
  have g₁ := isMatrix_comp K m hg
  have F₁ := is_polynomial_comp K m hF
  have x := is_vector_snd K (Γ := Γ) (ι := fun a => Fin (n a))
  have v : Vec2 (Γ.flattenMatrix fun a => Fin (n a)) fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j :=
    isVector_of_coords2 K (Γ := Γ.flattenMatrix fun a => Fin (n a)) (x := fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j) fun Δ σ m' i hi => by
      have f₂ := is_index_comp K m' f₁
      have r := isMatrix_row K (isMatrix_comp K m' g₁) hi
      have x₂ := flattenMatrix K m' x
      refine isScalar_sum K f₂ (Φ := fun c j => g (σ c).1 (i c) j * (σ c).2 j) fun Θ τ m'' j hj => ?_
      have hAnalytic50 := isScalar_apply_comp K m'' r hj
      have hFormula10 := isScalar_apply_comp K m'' x₂ hj
      exact (isScalar_mul K hAnalytic50 hFormula10 :)
  have a := isScalar_eval K f₁ F₁ v
  exact isScalar_congr a fun z => eval_linear_change_eq_subst (g z.1) (F z.1) z.2

theorem isFormula_inverse_matrix_pair {g g' : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : weights5 Γ g) (hg' : weights5 Γ g') :
    IsFormula Γ fun a => ∀ i k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0) := by
  have f := isType_fin K hn
  refine isFormula_forall_index K f (Φ := fun a i => ∀ k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0)) fun Δ σ m i hi => ?_
  have f₁ := is_index_comp K m f
  refine isFormula_forall_index K f₁ (Φ := fun c k => (i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 1) ∧ (¬ i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 0))
    fun Θ τ m' k hk => ?_
  have M := computable_comp3 K m m'
  have f₂ := is_index_comp K M f
  have i₂ := isIndex_comp K m' hi
  have e := isFormula_index_eq K i₂ hk
  have s : AdmissibleSubspaceSequence Θ fun c => ∑ j, g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c) :=
    isScalar_sum K f₂ (Φ := fun c j => g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c)) fun Λ ρ m'' j hj => by
      have M' := computable_comp3 K M m''
      have g₃ := isMatrix_comp K M' hg
      have g₄ := isMatrix_comp K M' hg'
      have i₃ := isIndex_comp K m'' i₂
      have k₃ := isIndex_comp K m'' hk
      have hAnalytic50 := isScalar_apply K (isMatrix_row K g₃ i₃) hj
      have hFormula10 := isScalar_apply K (isMatrix_row K g₄ hj) k₃
      exact (isScalar_mul K hAnalytic50 hFormula10 :)
  have a := isFormula_and2 K (isFormula_imp K e (isFormula_scalar_eq K s (isScalar_one K))) (isFormula_imp K (o153732 K e) (is_formula_eq_zero K s))
  exact a

theorem isFormula_exists_bounded_basis_change {ι : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι) {b p : Γ.α → ℕ} (hb : bigN Γ b) (hp : bigN Γ p) {y : ∀ a, ι a → ℂ} (hy : Vec2 Γ y)
    {u : ∀ a, Fin (p a) → ℂ} (hu : Vec2 Γ u) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : IsDefinablePolynomialFamily Γ F) :
    IsFormula Γ fun a => ∃ g g' : Matrix (Fin (n a)) (Fin (n a)) ℂ, g * g' = 1 ∧ (∀ i j, HasBoundedAlgebraicRelation (b a) (y a) (g i j)) ∧ ∀ α, HasBoundedAlgebraicRelation (b a) (u a) ((subst g (F a)).coeff α) := by
  have f := isType_fin K hn
  refine isFormula_congr (isFormula_exists_matrix K f f (Φ := fun a g => ∃ g' : Fin (n a) → Fin (n a) → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧
    (∀ i j, HasBoundedAlgebraicRelation (b a) (y a) (g i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of g) (F a)).coeff m = v) → HasBoundedAlgebraicRelation (b a) (u a) v) fun Δ σ m g hg => ?_)
    fun a => exists_inverse_pair_iff_matrix (b a) (F a) (y a) (u a)
  have f₁ := is_index_comp K m f
  have n₁ := is_nat_comp K m hn
  have F₁ := is_polynomial_comp K m hF
  have s := isPolyFamily_subst K n₁ hg F₁
  have a2 : IsFormula Δ fun c => ∀ i j, HasBoundedAlgebraicRelation (b (σ c)) (y (σ c)) (g c i j) :=
    isFormula_forall_index K f₁ (Φ := fun c i => ∀ j, HasBoundedAlgebraicRelation (b (σ c)) (y (σ c)) (g c i j)) fun Θ τ m' i hi => by
      have M := computable_comp3 K m m'
      have f₂ := is_index_comp K M f
      have r := isMatrix_row K (isMatrix_comp K m' hg) hi
      refine isFormula_forall_index K f₂ (Φ := fun c j => HasBoundedAlgebraicRelation (b (σ (τ c))) (y (σ (τ c))) (g (τ c) (i c) j)) fun Λ ρ m'' j hj => ?_
      have M' := computable_comp3 K M m''
      have t₃ := is_index_comp K M' t
      have b₃ := is_nat_comp K M' hb
      have y₃ := flattenMatrix K M' hy
      have v := isScalar_apply_comp K m'' r hj
      exact (isFormula_boundedAnnihilating K t₃ b₃ y₃ v :)
  have a3 : IsFormula Δ fun c => ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → HasBoundedAlgebraicRelation (b (σ c)) (u (σ c)) v :=
    isFormula_forall_scalar K (Φ := fun c v => (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → HasBoundedAlgebraicRelation (b (σ c)) (u (σ c)) v) fun Θ τ m' v hCoeff => by
      have M := computable_comp3 K m m'
      have f₂ := is_index_comp K M f
      have s₂ := is_polynomial_comp K m' s
      have p₂ := is_index_comp K M (isType_fin K hp)
      have b₂ := is_nat_comp K M hb
      have hFinite := flattenMatrix K M hu
      have hAnalytic50 := isFormula_exists_coeff_eq K f₂ s₂ hCoeff
      have hFormula10 := isFormula_boundedAnnihilating K p₂ b₂ hFinite hCoeff
      exact (isFormula_imp K hAnalytic50 hFormula10 :)
  have hChain := isFormula_and2 K a2 a3
  refine isFormula_exists_matrix K f₁ f₁ (Φ := fun c g' => (∀ i k, (i = k → ∑ j, g c i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g c i j * g' j k = 0)) ∧
    (∀ i j, HasBoundedAlgebraicRelation (b (σ c)) (y (σ c)) (g c i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → HasBoundedAlgebraicRelation (b (σ c)) (u (σ c)) v) fun Θ τ m' g' hg' => ?_
  have n₂ := is_nat_comp K m' n₁
  have g₂ := isMatrix_comp K m' hg
  have hAnalytic50 := isFormula_inverse_matrix_pair K n₂ g₂ hg'
  have hFormula10 := is_formula_comp K m' hChain
  exact (isFormula_and2 K hAnalytic50 hFormula10 :)
end SmoothHypersurfaces2.Vojta.Definable2

namespace SmoothHypersurfaces2.Vojta.Definable2
open MvPolynomial Complexes.FirstOrder3
theorem hFirstProduct (K : Complexes.FirstOrder3.GaloisBasis) : BoundedValueFormulas := fun _ _ _ _ t _ _ _ hb hy h => ⟨isFormula_boundedValue K t hb hy h, isFormula_boundedRelation K t hb hy h, isFormula_boundedAnnihilating K t hb hy h⟩
theorem independence_and_derivative_formulas2 (K : Complexes.FirstOrder3.GaloisBasis) : IndependenceAndDerivativeFormulas := fun _ _ _ _ t _ _ hb hy => ⟨isFormula_boundedGeneric K t hb hy, fun _ _ h hx => isFormula_boundedRelative K t hb hy h hx⟩
theorem hWidthLe (K : Complexes.FirstOrder3.GaloisBasis) : JacobianEncodingFormulas := by
  intro Γ n d N y hn hd hN hy
  have f := isType_fin K hn
  have a := scaleChain K (isType_fin_arrow2 K f hd) (isType_prod K (isType_prod K f f) (isType_fin_arrow2 K (isType_option2 K f) hN))
  exact ⟨a, isPolyFamily_layeredForm K hn hd hy, isFormula_jacobianCertificate K hn hd hN hy⟩
theorem hDepthLe (K : Complexes.FirstOrder3.GaloisBasis) (fr : BoundedJacobianDataFormulas) : BoundedFormRepresentationFormulas := by
  intro Γ ι _ _ t E b n y F hE hb hn hy hF
  unfold HasBoundedFormRepresentation
  refine is_formula_exists_nat_le K hb fun Δ σ m p hp => ?_
  have f := isType_fin K hp
  refine isFormula_exists_vector K f fun Θ τ m' u hu => ?_
  have M := computable_comp3 K m m'
  have t₂ := is_index_comp K M t
  have E₂ := is_nat_comp K M hE
  have b₂ := is_nat_comp K M hb
  have n₂ := is_nat_comp K M hn
  have p₂ := is_nat_comp K m' hp
  have y₂ := flattenMatrix K M hy
  have F₂ := is_polynomial_comp K M hF
  have a1 := fr Θ _ t₂ _ _ _ _ u E₂ b₂ p₂ y₂ hu
  have a2 := isFormula_exists_bounded_basis_change K n₂ t₂ b₂ p₂ y₂ hu F₂
  exact (isFormula_and2 K a1 a2 :)
end SmoothHypersurfaces2.Vojta.Definable2
