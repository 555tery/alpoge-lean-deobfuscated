/- Reading edition
Shows that applying a list of derivations to a weighted element raises its weight level by
at most the list length times the second endpoint cut weight, using induction on the list.
-/

module
public import P.Vojta.D.DerivativeSpanHeightsAndFirstIntegrals

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix
open Fintype (card)

private theorem endpointCutWeight_succ_bounds (a k : ℕ) :
    a * endpointCutWeight a k ≤ endpointCutWeight a (k + 1) ∧ 2 * endpointCutWeight a k ≤ endpointCutWeight a (k + 1) := by
  unfold endpointCutWeight
  rw [pow_succ]
  constructor
  · calc a * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _
  · calc 2 * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _

private theorem small_mono_right {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (h : ArithmeticCore.UniformSelection.PolyNorms.Small2 X b P) : ArithmeticCore.UniformSelection.PolyNorms.Small2 X b' P := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₁.trans hb, h₂.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem locallyRealizable_mono {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.Admissible4 a X L k) (hL : L ≤ L') (hc : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) :
    𝒢.Admissible4 a X L' k' := by
  obtain ⟨hs, hLimitEq, hX, hH⟩ := h
  refine ⟨hs, hLimitEq.trans hL, hX, fun H hHeightEq hHs => hH H hHeightEq (small_mono_right (by omega) ?_ hHs)⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)

private theorem weightedSimplex_iterateDerivList (hR : GermBasicProperties) {𝒢 : Germ ℚ} {a X L : ℕ} {κ : Type}
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (hRealizable5 : 𝒢.Admissible4 a X L 4) (hWitness : 𝒢.GridBoundary X L v) {f : 𝒢.K}
    (hf : 𝒢.weightedSimplex X L f) :
    ∀ ℓ : List κ, ℓ.length ≤ a → 𝒢.weightedSimplex X (L + ℓ.length * endpointCutWeight a 2) (iteratedDeriv2 v ℓ f)
  | [], _ => by simpa [iteratedDeriv2] using hf
  | i :: ℓ, hlen => by
    have hlen' : ℓ.length + 1 ≤ a := by simpa using hlen
    have ih := weightedSimplex_iterateDerivList hR hRealizable5 hWitness hf ℓ (by omega)
    have hX : 1 ≤ X := by have := hRealizable5.2.2.1; omega
    have h23 : a * endpointCutWeight a 2 ≤ endpointCutWeight a 3 ∧ 2 * endpointCutWeight a 2 ≤ endpointCutWeight a 3 := endpointCutWeight_succ_bounds a 2
    have hCutWeight3 : a * endpointCutWeight a 3 ≤ endpointCutWeight a 4 ∧ 2 * endpointCutWeight a 3 ≤ endpointCutWeight a 4 := endpointCutWeight_succ_bounds a 3
    have hmul : (ℓ.length + 1) * endpointCutWeight a 2 ≤ a * endpointCutWeight a 2 := Nat.mul_le_mul_right _ hlen'
    rw [add_mul, one_mul] at hmul
    have hr : 𝒢.Admissible4 a X (L + ℓ.length * endpointCutWeight a 2) 2 :=
      locallyRealizable_mono hRealizable5 (by omega) (by omega)
    have hVZero : ∀ k, 𝒢.weightedSimplex X (L + ℓ.length * endpointCutWeight a 2) (v i (𝒢.T k)) := fun k =>
      (hR ℚ 𝒢 a X L).1 X _ _ hX le_rfl (by omega) (hWitness.2 i k)
    have h := (hR ℚ 𝒢 a X (L + ℓ.length * endpointCutWeight a 2)).2.2.2.2.2.1 _ (v i) hr ih hVZero
    have e : L + (i :: ℓ).length * endpointCutWeight a 2 = L + ℓ.length * endpointCutWeight a 2 + endpointCutWeight a 2 := by
      simp only [List.length_cons, add_mul, one_mul, add_assoc]
    rw [e]
    exact h

theorem iterated_derivation_weight_bound : DerivativeBasisAssembly := by
  intro hR hHoms 𝒢 a X L j κ ν _ _ v Ψ hRealizable5 hν hj hWitness hΨ
  have hX : 1 ≤ X := by have := hRealizable5.2.2.1; omega
  have h23 : a * endpointCutWeight a 2 ≤ endpointCutWeight a 3 ∧ 2 * endpointCutWeight a 2 ≤ endpointCutWeight a 3 := endpointCutWeight_succ_bounds a 2
  have hCutWeight3 : a * endpointCutWeight a 3 ≤ endpointCutWeight a 4 ∧ 2 * endpointCutWeight a 3 ≤ endpointCutWeight a 4 := endpointCutWeight_succ_bounds a 3
  have hreg : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l,
      𝒢.weightedSimplex X (L + endpointCutWeight a 3) (iteratedDeriv2 v ℓ (Ψ l)) := by
    intro ℓ hℓ l
    have hmul : ℓ.length * endpointCutWeight a 2 ≤ a * endpointCutWeight a 2 := Nat.mul_le_mul_right _ (hℓ.trans hj)
    exact (hR ℚ 𝒢 a X _).1 X _ _ hX le_rfl (by omega)
      (weightedSimplex_iterateDerivList hR hRealizable5 hWitness (hΨ l) ℓ (by omega))
  refine ⟨hreg, ?_⟩
  have hRealizable : 𝒢.Admissible4 a X (L + endpointCutWeight a 3) 2 := locallyRealizable_mono hRealizable5 (by omega) (by omega)
  classical
  let S : Set (List κ) := {ℓ | ℓ.length < j}
  let _ : Fintype S := (List.finite_length_lt κ j).fintype
  have hS : ∀ (s : S) l, 𝒢.weightedSimplex X (L + endpointCutWeight a 3) (iteratedDeriv2 v s.1 (Ψ l)) :=
    fun s l => hreg s.1 (le_of_lt s.2) l
  let g : S → ν → ℚ := fun s => 𝒢.z.val ∘ iteratedDeriv2 v s.1 ∘ Ψ
  let M : Matrix S ν 𝒢.K := Matrix.of fun s l => iteratedDeriv2 v s.1 (Ψ l)
  have hSpanEq6 : derivativeSpan v Ψ j = Submodule.span 𝒢.K (Set.range M.row) := by
    unfold derivativeSpan
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have hSpanRat : 𝒢.specializedDerivativeSpan v Ψ j = Submodule.span ℚ (Set.range g) := by
    unfold Germ.specializedDerivativeSpan
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have hRow : (M.map 𝒢.z.val).row = g := rfl
  obtain ⟨τ, e, he, hSpan, hli⟩ := exists_linearIndependent' ℚ g
  have : Finite τ := Finite.of_injective e he
  let _ : Fintype τ := Fintype.ofFinite τ
  let q := (Fintype.equivFin τ).symm
  refine ⟨card τ, fun i => (e (q i)).1, fun i => (e (q i)).2, ?_, hli.comp q q.injective, ?_⟩
  · let N : Matrix (Fin (card τ)) ν 𝒢.K := Matrix.of fun i l => iteratedDeriv2 v (e (q i)).1 (Ψ l)
    have hRowIndep2 : LinearIndependent ℚ (N.map 𝒢.z.val).row := hli.comp q q.injective
    have hFullRank : N.rank = card τ := by
      rw [← (hHoms ℚ 𝒢 a X _ hRealizable).1 _ _ N hν (fun i l => hS _ l), hRowIndep2.rank_matrix,
        Fintype.card_fin]
    have hRankM2 : M.rank = card τ := by
      rw [← (hHoms ℚ 𝒢 a X _ hRealizable).1 _ _ M hν (fun s l => hS s l),
        rank_eq_finrank_span_row, hRow, ← hSpan, finrank_span_eq_card hli]
    have hle : Submodule.span 𝒢.K (Set.range N.row) ≤ Submodule.span 𝒢.K (Set.range M.row) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e (q i), rfl⟩
    change Submodule.span 𝒢.K (Set.range N.row) = derivativeSpan v Ψ j
    rw [hSpanEq6]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← rank_eq_finrank_span_row, ← rank_eq_finrank_span_row, hFullRank, hRankM2]
  · rw [hSpanRat, ← hSpan]
    congr 1
    exact q.surjective.range_comp (g ∘ e)

end ArithmeticCore.V.AtlasAssembly
