/- Reading edition
Transfers algebraic size bounds through injective maps and reindexing, and proves field
generation by checking membership after an algebra embedding.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.exists_differential_basis_generators
open MvPolynomial ArithmeticCore.V.Vojta

theorem aeval_comp_ring_hom_int {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (w : σ → A)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem alg_of_size_of_injective_map {τ A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : Function.Injective φ) {y : τ → A} {x : A} {g : ℕ} (h : AlgOfSize2 g (fun t => φ (y t)) (φ x)) :
    AlgOfSize2 g y x := by
  obtain ⟨H, hHNe6, hHBound10, hH⟩ := h
  refine ⟨H, hHNe6, hHBound10, hφ ?_⟩
  rw [map_zero, ← aeval_comp_ring_hom_int, ← hH]
  refine congrArg (fun v => aeval v H) (funext fun o => ?_)
  cases o <;> rfl

theorem alg_of_size_map_of_exceptional_singleton {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {x : A} {g : ℕ}
    (h : Exceptional2 g fun _ : Unit => x) (y : τ → B) : AlgOfSize2 g y (φ x) := by
  obtain ⟨H, hHNe6, hHBound10, hH⟩ := h
  refine ⟨rename (fun _ => none) H, fun h0 => hHNe6 (rename_injective _ (fun _ _ _ => rfl)
    (h0.trans (map_zero _).symm)), hHBound10.rename _, ?_⟩
  rw [aeval_rename]
  have h1 := aeval_comp_ring_hom_int φ (fun _ : Unit => x) H
  rw [hH, map_zero] at h1
  exact h1

theorem alg_of_size_two_coord {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : AlgOfSize2 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, (bounded_X _).sub2 (bounded_X _), by simp⟩
  have h1 := congrArg (MvPolynomial.eval fun o : Option τ => if o = none then (1 : ℤ) else 0) h
  simp at h1

theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize2 g y a) : AlgOfSize2 g (y ∘ e) a := by
  obtain ⟨H, hHNe6, hHBound10, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => hHNe6 ?_, hHBound10.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem adjoin_eq_top_of_map_mem_adjoin {F L E ι : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    (v : L →ₐ[F] E) (x : ι → L) (h : ∀ y, v y ∈ IntermediateField.adjoin F (Set.range fun i => v (x i))) :
    IntermediateField.adjoin F (Set.range x) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : v y ∈ (IntermediateField.adjoin F (Set.range x)).map v := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact h y
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
  rwa [v.toRingHom.injective hzy] at hz

end ArithmeticResults.LogCotangent2.exists_differential_basis_generators
