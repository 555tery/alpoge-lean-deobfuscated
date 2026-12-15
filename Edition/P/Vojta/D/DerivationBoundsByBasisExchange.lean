/- Reading edition
Extends a relative transcendence basis with selected base generators and transfers
algebraic size bounds to that basis to control derivatives.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Derivations2
open Fintype (card)

namespace DerivationSizeTransferStatement

theorem bounded_mono72 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono72 h hb, he⟩

theorem is_algebraic_adjoin_of_alg_of_size6 {τ K : Type} [Field K] [CharZero K] {y : τ → K} {x : K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hx : AlgOfSize2 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, he⟩ := hx
  by_contra hT
  have hi : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    AlgebraicIndependent.option_iff.mpr ⟨hy, hT⟩
  have hz : aeval (fun o : Option τ => o.elim x y) (map (algebraMap ℤ ℚ) H) = 0 := by
    rw [aeval_map_algebraMap]
    exact he
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by
    rw [algebraicIndependent_iff.mp hi _ hz, map_zero]))

theorem is_transcendence_basis_of_alg_of_size2 {τ ι K : Type} [Field K] [CharZero K] {y : τ → K} {b : ι → K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hb : IsTranscendenceBasis ℚ b) (hbs : ∀ i, AlgOfSize2 g y (b i)) :
    IsTranscendenceBasis ℚ y := by
  rw [hy.isTranscendenceBasis_iff_isAlgebraic, hb.isAlgebraic_iff]
  exact fun i => is_algebraic_adjoin_of_alg_of_size6 hy (hbs i)

theorem alg_of_size_change_transcendence_basis {G : ℕ → ℕ} (hD : Size2.HasTranscendenceBound G) (E : IndependentParameterField) {ι : Type} [Fintype ι] {b : ι → E.K}
    (hb : IsTranscendenceBasis ℚ b) {g : ℕ} {t : E.K} (hτ : card E.τ ≤ g) (hι : card ι + 1 ≤ g)
    (ht : AlgOfSize2 g E.y t) (hbs : ∀ i, AlgOfSize2 g E.y (b i)) : AlgOfSize2 (G g) b t := by
  refine hD E g (Option ι) (fun o => o.elim t b) ⟨hτ, by simpa using hι, ?_⟩ ?_
  · rintro (_ | i)
    exacts [ht, hbs i]
  · intro hi
    have := hb.isAlgebraic
    exact (AlgebraicIndependent.option_iff.mp hi).2 (Algebra.IsAlgebraic.isAlgebraic t)

theorem exists_pair_det_eq_vanishingProduct (X : DerivationFrame) {γ : Type} [Fintype γ] (c : γ → X.K) (hc : X.κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ), m ≤ card γ ∧ IsTranscendenceBasis ℚ (Sum.elim X.T (c ∘ j)) := by
  have hmem : ∀ k, c k ∈ X.κ := fun k => hc ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let f : γ → X.κ := fun k => ⟨c k, hmem k⟩
  have imported_bound_spec : ∀ z : X.κ, z ∈ IntermediateField.adjoin ℚ (Set.range f) := by
    intro z
    have hMapEq12 : (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val = gen c := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : X.K) ∈ (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val := by
      rw [hMapEq12, ← hc]
      exact z.2
    obtain ⟨u, hu, he⟩ := (IntermediateField.mem_map _).mp hz
    rwa [show u = z from Subtype.ext he] at hu
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range f)) X.κ :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, imported_bound_spec z⟩ : IntermediateField.adjoin ℚ (Set.range f))⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨t, htSpec, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range f)
  choose j₀ hjZero using fun z : t => htSpec z.2
  have hinj : Function.Injective j₀ := fun a a' h => Subtype.ext (by rw [← hjZero a, ← hjZero a', h])
  have : Finite t := Finite.of_injective j₀ hinj
  let e := Finite.equivFin t
  refine ⟨Nat.card t, j₀ ∘ e.symm, ?_, ?_⟩
  · rw [← Fintype.card_fin (Nat.card t)]
    exact Fintype.card_le_of_injective _ (hinj.comp e.symm.injective)
  · have hb := (ht.comp_equiv e.symm).sumElim_comp X.basis
    convert hb using 2
    funext k
    simp only [Function.comp_apply, IntermediateField.algebraMap_apply]
    rw [← hjZero (e.symm k)]

end DerivationSizeTransferStatement

open DerivationSizeTransferStatement in
theorem derivation_bound_of_basis_exchange : DerivationSizeTransferStatement := by
  intro G G' hGG' hL g X τ γ ι _ _ _ y c w D hS hDAux2 hDT x hx
  obtain ⟨hMAux8, -, hSize5, -, -, -, -, hDerivationAux, -⟩ := hL
  obtain ⟨hG, hG'⟩ := hGG'
  have hLinearGrowth : ∀ n, n + 1 ≤ G n := fun n => by
    have := Nat.le_self_pow (by omega : n + 2 ≠ 0) (n + 2)
    have := hG.2 n
    omega
  obtain ⟨m, j, hm, hb⟩ := exists_pair_det_eq_vanishingProduct X c hS.base
  have hcard := hS.card_le
  let E₀ : IndependentParameterField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E₁ : IndependentParameterField := { K := X.K, τ := Fin X.s ⊕ Fin m, y := Sum.elim X.T (c ∘ j), indep := hb.1 }
  have hc₁ : card E₁.τ = X.s + m := by simp [E₁]
  have h₁ := hLinearGrowth g
  have h₂ := hLinearGrowth (G g)
  have h₃ := hLinearGrowth (G (G g))
  have hbs : ∀ i, AlgOfSize2 g y (E₁.y i) := by
    rintro (i | k)
    exacts [hS.size.2.2 i, hS.size.1 (j k)]
  have hy : ∀ i, AlgOfSize2 (G g) y (y i) := fun i => (hMAux8 E₀ g x x hx hx).2.2.2.2.1 i
  have up : ∀ t, AlgOfSize2 (G g) y t → AlgOfSize2 (G (G g)) E₁.y t := fun t ht =>
    alg_of_size_change_transcendence_basis hSize5 E₀ hb (by change card τ ≤ G g; omega) (by simp; omega) ht
      fun i => alg_of_size_mono2 (by omega) (hbs i)
  have hCoeff2 : AlgOfSize2 (G (G (G g))) E₁.y (D x) := by
    refine hDerivationAux E₁ (G (G g)) D x ⟨by omega, by omega, ?_⟩ (up x (alg_of_size_mono2 (by omega) hx))
    rintro (i | k)
    exacts [up _ (alg_of_size_mono2 (by omega) (hDT i)), up _ (alg_of_size_mono2 (by omega) (hDAux2 (j k)))]
  have hyMem : IsTranscendenceBasis ℚ y := is_transcendence_basis_of_alg_of_size2 hS.indep hb hbs
  have hInvSmul : AlgOfSize2 (G (G (G (G g)))) y (D x) :=
    alg_of_size_change_transcendence_basis hSize5 E₁ hyMem (by omega) (by omega) hCoeff2 fun i => alg_of_size_mono2 (by omega) (up _ (hy i))
  refine alg_of_size_mono2 ?_ hInvSmul
  have auxiliaryBlockCompatibility : id ≤ G := fun n => by have := hLinearGrowth n; simp only [id]; omega
  have hLeIterate2 := Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 95 (G^[4] g)
  rw [id, ← Function.iterate_add_apply] at hLeIterate2
  exact hLeIterate2.trans (hG' g)

end ArithmeticCore.V.Vojta.Field
