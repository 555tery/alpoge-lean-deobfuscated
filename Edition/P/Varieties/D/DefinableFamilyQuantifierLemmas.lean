/- Reading edition
Shows reindexing of scaled expansions, bounded natural quantifiers over definable
families, membership consequences of local expansions of scalar sets, and existence of
definable invertible matrices with vanishing rows.
-/

import P.Hypersurfaces.D.DefinabilityApiReexports

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E.DiagonalCoefficientSums
open MvPolynomial Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi

variable (K : GaloisBasis) {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, NatCoded (J a)] [∀ a, NatCoded (V a)] {n e N : Γ.α → ℕ} {Z : Γ.α → Set ℂ} {t : Γ.α → ℂ}
include K
theorem hPointwise6 (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : HomogeneousSelfMap Γ Δ σ) (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : Datum2 Δ j) : IsDefinablePolynomialFamily Δ fun b => G (σ b) (j b) :=
  (isPolynomial_pullback K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem expansion_reindex_family (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : HomogeneousSelfMap Γ Δ σ) (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) : IsDefinablePolynomialFamily (Δ.finiteIndex fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (hPointwise6 K G (computable_comp3 K m (index_projection_morphism K Δ fun b => J (σ b))) h (isIndex_snd K Δ fun b => J (σ b)) :)
theorem forall_le_definable (hn : bigN Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ m : Δ.α → ℕ, bigN Δ m → IsFormula Δ fun b => Φ (σ b) (m b)) :
    IsFormula Γ fun a => ∀ m ≤ n a, Φ a m :=
  isFormula_congr (isFormula_not2 K (isFormula_exists_le K hn (Φ := fun a m => ¬ Φ a m) fun Δ σ m k hk => isFormula_not2 K (h Δ σ m k hk))) fun _ => by simp
theorem bigN_succ (h : bigN Γ n) : bigN Γ fun a => n a + 1 := (isNat_add2 K h (constants6 1) :)
theorem unit_univ_local_expansion (Γ : EncodedContext) : DefinableSetFamily Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := isFormula_congr (eq K (definable_zero2 K _) (definable_zero2 K _)) fun _ => by simp
theorem mem_of_local_expansion_set (h : DefinableSetFamily Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (ht : AdmissibleSubspaceSequence Γ t) : IsFormula Γ fun a => t a ∈ Z a :=
  (mem_hom_iff_intertwines K (embed4 K Γ) h (x := fun a _ => t a) (hAbsBound4 K (index_projection_morphism K Γ fun _ => Unit) ht) :)
theorem isFormula_exists_power_relation (h : DefinableSetFamily Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (he : bigN Γ e) (ht : AdmissibleSubspaceSequence Γ t) :
    IsFormula Γ fun a => ∃ c : Fin (e a + 1) → ℂ, (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ) := by
  have e1 := bigN_succ K he
  refine is_formula_exists_vector K (sort_fin2 K e1) (Φ := fun a c => (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ)) fun Δ σ m c hc => ?_
  have y := sort_fin2 K (is_nat_comp K m e1)
  have a := hActive K y (Φ := fun b k => c b k ∈ Z (σ b)) fun Θ τ m' k hk => mem_of_local_expansion_set K (Z := fun b => Z (σ (τ b))) (pS K (computable_comp3 K m m') h) (definable_comp_apply2 K m' hc hk)
  have b := scaleChain K y (F := fun z => c z.1 z.2 * t (σ z.1) ^ (z.2 : ℕ)) (segmentProfile K hc (scale2 K (hAbsBound4 K (computable_comp3 K m (index_projection_morphism K Δ _)) ht) (hSplitBound K (isIndex_snd K Δ _))))
  exact isFormula_and2 K a (eq K (scale2 K (hAbsBound4 K m ht) (is_nat_comp K m e1)) b)
theorem periodPoints2 [∀ a, Fintype (J a)] (y : IsPrimrecBoundedIndex Γ J) (hN : bigN Γ N) (G : ∀ a, J a → MvPolynomial (Fin (N a)) ℂ) (hG : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) (R : Γ.α → ℂ → Prop)
    (hR : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ t, AdmissibleSubspaceSequence Δ t → IsFormula Δ fun b => R (σ b) (t b)) : IsFormula Γ fun a => ∃ P P' : Matrix (Fin (N a)) (Fin (N a)) ℂ, P * P' = 1 ∧
      ∀ i, (∀ j, eval (P i) (G a j) = 0) ∧ ∀ j, R a (P i j) ∧ R a (P' i j) := by
  have v := sort_fin2 K hN
  refine isFormula_congr (is_formula_exists_vector K (lift6 K v v) (Φ := fun a p => ∃ p' : Fin (N a) × Fin (N a) → ℂ, ∀ i, (∀ j, eval (fun l => p (i, l)) (G a j) = 0) ∧
    ∀ j, (∑ l, p (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R a (p (i, j)) ∧ R a (p' (i, j))) fun Δ σ m p hp => ?_) fun a =>
      ⟨fun ⟨P, P', e, h⟩ => ⟨fun u => P u.1 u.2, fun u => P' u.1 u.2, fun i => ⟨(h i).1, fun j => ⟨congrFun (congrFun e i) j, (h i).2 j⟩⟩⟩,
        fun ⟨p, p', h⟩ => ⟨.of fun i j => p (i, j), .of fun i j => p' (i, j), Matrix.ext fun i j => ((h i).2 j).1, fun i => ⟨(h i).1, fun j => ((h i).2 j).2⟩⟩⟩
  refine is_formula_exists_vector K (hOrth3 K m (lift6 K v v)) (Φ := fun b p' => ∀ i, (∀ j, eval (fun l => p b (i, l)) (G (σ b) j) = 0) ∧
    ∀ j, (∑ l, p b (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R (σ b) (p b (i, j)) ∧ R (σ b) (p' (i, j))) fun Δ₁ σ₁ m₁ p' hp' => ?_
  have m1 := computable_comp3 K m m₁
  refine hActive K (hOrth3 K m1 v) (Φ := fun b i => (∀ j, eval (fun l => p (σ₁ b) (i, l)) (G (σ (σ₁ b)) j) = 0) ∧
    ∀ j, (∑ l, p (σ₁ b) (i, l) * p' b (l, j) = if i = j then 1 else 0) ∧ R (σ (σ₁ b)) (p (σ₁ b) (i, j)) ∧ R (σ (σ₁ b)) (p' b (i, j))) fun Δ₂ σ₂ m₂ i hi => ?_
  have rho_inv_mul_rho := computable_comp3 K m1 m₂
  have row := is_vector_fixed_row K (isVector_pullback K (computable_comp3 K m₁ m₂) hp) hi
  have a := hActive K (hOrth3 K rho_inv_mul_rho y) (Φ := fun b j => eval (fun l => p (σ₁ (σ₂ b)) (i b, l)) (G (σ (σ₁ (σ₂ b))) j) = 0) fun thirdGenerator σ₃ m₃ j hj =>
    eq K (definable_eval K (hOrth3 K (computable_comp3 K rho_inv_mul_rho m₃) v) (hPointwise6 K G (computable_comp3 K rho_inv_mul_rho m₃) hG hj) (isVector_pullback K m₃ row)) (definable_zero2 K _)
  refine isFormula_and2 K a (hActive K (hOrth3 K rho_inv_mul_rho v) (Φ := fun b j => (∑ l, p (σ₁ (σ₂ b)) (i b, l) * p' (σ₂ b) (l, j) = if i b = j then 1 else 0) ∧
    R (σ (σ₁ (σ₂ b))) (p (σ₁ (σ₂ b)) (i b, j)) ∧ R (σ (σ₁ (σ₂ b))) (p' (σ₂ b) (i b, j))) fun thirdGenerator σ₃ m₃ j hj => ?_)
  have hBound2_2 := computable_comp3 K rho_inv_mul_rho m₃
  have w := index_projection_morphism K thirdGenerator fun b => Fin (N (σ (σ₁ (σ₂ (σ₃ b)))))
  have b := scaleChain K (hOrth3 K hBound2_2 v) (F := fun z => p (σ₁ (σ₂ (σ₃ z.1))) (i (σ₃ z.1), z.2) * p' (σ₂ (σ₃ z.1)) (z.2, j z.1))
    (segmentProfile K (isVector_pullback K m₃ row) (definable_comp_apply2 K (computable_comp3 K (computable_comp3 K m₂ m₃) w) hp' (hCofWeight K (isIndex_snd K thirdGenerator _) (hSizeBound17 K w hj))))
  have one_le_second_constant := hSizeBound17 K m₃ hi
  have c := (K.termClosure_of_core.1 thirdGenerator _ _ (definable_one2 K thirdGenerator) (definable_zero2 K thirdGenerator)).2.2.2.2.2 (fun b => i (σ₃ b) = j b) (isFormula_index_eq3 K one_le_second_constant hj)
  exact isFormula_and2 K (eq K b c) (isFormula_and2 K (hR _ _ hBound2_2 _ (definable_comp_apply2 K m₃ row hj)) (hR _ _ hBound2_2 _ (definable_comp_apply2 K (computable_comp3 K m₂ m₃) hp' (hCofWeight K one_le_second_constant hj))))
end ProjectiveVarieties2.E.DiagonalCoefficientSums
