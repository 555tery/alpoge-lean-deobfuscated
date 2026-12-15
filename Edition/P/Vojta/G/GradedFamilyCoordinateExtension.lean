/- Reading edition
Appends base coordinates to a graded family, showing algebraic size bounds persist and
generated subfields grow only algebraically, then assembles these into the main height
transfer statement.
-/

module
public import P.Vojta.H.HeightTransferAndDerivationBounds
public import P.Vojta.A.AmbientTensorValuationExtension
public import P.Vojta.E.ElementaryAlgebraicSizeOperations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.HeightTransfer2
open StatementData MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.TensorValuationExtension
open Fintype (card)

private def appendCoords {E : IndependentParameterField} {γ : Type} (c : γ → E.K) (s : Finset E.τ) : γ ⊕ s → E.K :=
  Sum.elim c fun i => E.y i

private theorem self_lt_apply {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

private theorem two_mul_add_two_le {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  calc 2 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private theorem algOfSize_mono10 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem derivativeGrowthOnSizedElements_mono {E : IndependentParameterField} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L L' : Set E.K} {g g' : ℕ} (h : DerivativeGrowthOnSizedElements E O strict D L g) (hL : L' ⊆ L) (hg : g' ≤ g) :
    DerivativeGrowthOnSizedElements E O strict D L' g' :=
  fun f hf hs => h f (hL hf) (algOfSize_mono10 hg hs)

private theorem alg_of_size_appendCoords {E : IndependentParameterField} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.StructuralData g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) (l : γ ⊕ s) : AlgOfSize2 m E.y (appendCoords c s l) := by
  rcases l with i | ⟨j, -⟩
  · exact algOfSize_mono10 (by omega) (hF.2.2 i)
  · exact algOfSize_mono10 (by omega) (Size2.ElementaryAlgebraicSizeBounds.alg_of_size_parameter2 E.y j)

private theorem gradedFamily_appendCoords {E : IndependentParameterField} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.StructuralData g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) : E.StructuralData m (appendCoords c s) := by
  refine ⟨hF.1.trans (by omega), ?_, alg_of_size_appendCoords hF hm s⟩
  rw [Fintype.card_sum, Fintype.card_coe]
  have := hF.2.1
  have := hF.1
  have := Finset.card_le_univ s
  omega

private theorem gradedFamily_insert_coord {E : IndependentParameterField} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.StructuralData g c)
    (hm : 2 * g + 1 ≤ m) [DecidableEq E.τ] {a : E.τ} {s : Finset E.τ} (ha : a ∉ s) :
    E.StructuralData m (fun o : Option (γ ⊕ s) => o.elim (E.y a) (appendCoords c s)) := by
  refine ⟨hF.1.trans (by omega), ?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
    have := hF.2.1
    have := hF.1
    have h := Finset.card_le_univ (insert a s)
    rw [Finset.card_insert_of_notMem ha] at h
    omega
  · rintro (_ | l)
    · exact algOfSize_mono10 (by omega) (Size2.ElementaryAlgebraicSizeBounds.alg_of_size_parameter2 E.y a)
    · exact alg_of_size_appendCoords hF hm s l

private theorem gen_le_gen_appendCoords {E : IndependentParameterField} {γ : Type} (c : γ → E.K) (s : Finset E.τ) :
    gen c ≤ gen (appendCoords c s) :=
  IntermediateField.adjoin_le_iff.2 fun _ ⟨i, hi⟩ =>
    IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, hi⟩

private theorem gen_appendCoords_empty_le {E : IndependentParameterField} {γ : Type} (c : γ → E.K) :
    gen (appendCoords c ∅) ≤ gen c := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · exact absurd hj (Finset.notMem_empty j)

private theorem gen_appendCoords_insert_le {E : IndependentParameterField} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] (a : E.τ)
    (s : Finset E.τ) : gen (appendCoords c (insert a s)) ≤ gen (fun o : Option (γ ⊕ s) => o.elim (E.y a) (appendCoords c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inl i), rfl⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inr ⟨j, hj⟩), rfl⟩

private theorem gen_insert_le_algClosure {E : IndependentParameterField} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] {a : E.τ}
    {s : Finset E.τ} (ha : IsAlgebraic (gen (appendCoords c s)) (E.y a)) :
    gen (appendCoords c (insert a s)) ≤ relativeAlgebraicClosure2 (gen (appendCoords c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact le_relative_algebraic_closure _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact mem_relative_algebraic_closure_iff.2 ha
    · exact le_relative_algebraic_closure _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨j, hj⟩, rfl⟩)

private theorem isAlgebraic_of_algOfSize3 {E : IndependentParameterField} {ι : Type} {w : ι → E.K} (hy : ∀ i, E.y i ∈ gen w) {g : ℕ}
    {f : E.K} (hf : AlgOfSize2 g E.y f) : IsAlgebraic (gen w) f := by
  have h0 : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) f := by
    obtain ⟨H, hHNonneg, -, hH⟩ := hf
    by_contra hna
    have hind : AlgebraicIndependent ℚ fun o : Option E.τ => o.elim f E.y :=
      AlgebraicIndependent.option_iff.2 ⟨E.indep, hna⟩
    have hMapZero : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
      (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
    exact hHNonneg (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using hMapZero))
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le fun _ ⟨i, hi⟩ => hi ▸ hy i
  exact IsAlgebraic.tower_top_of_subalgebra_le hle h0

theorem transfer_statement_holds : GlobalDerivationExtensionReduction := by
  intro G G' hIndexJ hA hS E _ O g γ _ c hq hF strict D hB
  classical
  have hG : Good G := hIndexJ.1
  have hlt : ∀ x, x < G x := self_lt_apply hG
  have key : ∀ s : Finset E.τ, ∀ ℓ, 2 * g + 1 ≤ ℓ → G^[2 * s.card] ℓ ≤ G' g →
      ∃ D₁ : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D₁ x = D x) ∧
        DerivativeGrowthOnSizedElements E O strict D₁ (gen (appendCoords c s)) ℓ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ℓ _ hℓ
      exact ⟨D, fun _ _ => rfl, derivativeGrowthOnSizedElements_mono hB (gen_appendCoords_empty_le c) (by simpa using hℓ)⟩
    | insert a s ha ih =>
      intro ℓ hLower15 hℓ
      have h1 : ℓ ≤ G ℓ := (hlt ℓ).le
      have h2 : G ℓ ≤ G (G ℓ) := (hlt _).le
      have hEllSpec : G^[2 * s.card] (G (G ℓ)) ≤ G' g := by
        rw [Finset.card_insert_of_notMem ha, show 2 * (s.card + 1) = 2 * s.card + 1 + 1 by ring,
          Function.iterate_succ_apply, Function.iterate_succ_apply] at hℓ
        exact hℓ
      obtain ⟨D₁, hDBound, hB₁⟩ := ih (G (G ℓ)) (hLower15.trans (h1.trans h2)) hEllSpec
      by_cases halg : IsAlgebraic (gen (appendCoords c s)) (E.y a)
      · refine ⟨D₁, hDBound, ?_⟩
        have hC := hA E O ℓ _ (appendCoords c s) hq (gradedFamily_appendCoords hF hLower15 s) strict D₁ (derivativeGrowthOnSizedElements_mono hB₁ le_rfl h2)
        exact derivativeGrowthOnSizedElements_mono hC (fun x hx => mem_relative_algebraic_closure_iff.1 (gen_insert_le_algClosure c halg hx)) le_rfl
      · have hC := hA E O (G ℓ) _ (appendCoords c s) hq (gradedFamily_appendCoords hF (hLower15.trans h1) s) strict D₁ hB₁
        obtain ⟨D₂, hNondeg3, hB₂⟩ := hS E O ℓ (γ ⊕ s) (fun o => o.elim (E.y a) (appendCoords c s))
          (gradedFamily_insert_coord hF hLower15 ha) halg strict D₁ hC
        exact ⟨D₂, fun x hx => (hNondeg3 x (gen_le_gen_appendCoords c s hx)).trans (hDBound x hx),
          derivativeGrowthOnSizedElements_mono hB₂ (gen_appendCoords_insert_le c a s) le_rfl⟩
  have hmono : Monotone fun n => G^[n] g := hG.1.monotone_iterate_of_le_map (hlt g).le
  have hn : card E.τ ≤ g := hF.1
  have hfin : G^[2 * (Finset.univ : Finset E.τ).card] (G (2 * g + 1)) ≤ G' g := by
    rw [Finset.card_univ, ← Function.iterate_succ_apply]
    calc G^[(2 * card E.τ).succ] (2 * g + 1) ≤ G^[(2 * card E.τ).succ] (G g) :=
          (hG.1.iterate _) (by have := two_mul_add_two_le hG g; omega)
      _ = G^[2 * card E.τ + 2] g := (Function.iterate_succ_apply _ _ _).symm
      _ ≤ G^[G^[99] g] g := hmono (by
          have hIterate2 : G^[1] g ≤ G^[99] g := hmono (by norm_num)
          have := two_mul_add_two_le hG g
          simp only [Function.iterate_one] at hIterate2
          omega)
      _ = jump2 G g := rfl
      _ ≤ G' g := by simpa using hIndexJ.2 g
  obtain ⟨D₁, hDBound, hB₁⟩ := key Finset.univ (G (2 * g + 1)) (hlt _).le hfin
  have hC := hA E O (2 * g + 1) _ (appendCoords c Finset.univ) hq (gradedFamily_appendCoords hF le_rfl _) strict D₁ hB₁
  refine ⟨D₁, hDBound, fun f _ hf => hC f ?_ (algOfSize_mono10 (by omega) hf)⟩
  exact isAlgebraic_of_algOfSize3
    (fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨i, Finset.mem_univ i⟩, rfl⟩) hf

end ArithmeticCore.V.Main7.HeightTransfer2
