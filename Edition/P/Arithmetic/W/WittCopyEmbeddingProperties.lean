/- Reading edition
Shows that embedding one copy into the product coordinates transports relation spaces,
commutes with Frobenius lifts and preserves upper weight bounds.
-/

module
public import P.Arithmetic.A.AuxiliaryIdealAndEmbeddingStatements
public import P.CoordinateModels.R.ReindexingAndWeightFiltrations

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget
open AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding (mapCoordIndex ev_genericWitt_eq_rename wittMap_rename_genericWitt rename_mem_weightedSubmodule indexWeight_mapDomain_reindex)

namespace copyEmbeddingProperties

section importedLogarithmicGeneralBound
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {depPrime : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem ev_reindex_eq_comp_rename (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) (z : CoordinateFamily p ι S) :
    ev K depPrime (fun k => z (φ k)) = (ev K dep z).comp (rename (mapCoordIndex φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_X, ev_X]
  rfl

theorem rename_mem_weight_at_least3 (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : CoordPolynomial K depPrime}
    (hQ : Q ∈ weightAtLeast p depPrime K (fun k => ω (φ k)) γ) : rename (mapCoordIndex φ h) Q ∈ weightAtLeast p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ indexWeight p ω _
  rw [indexWeight_mapDomain_reindex]
  exact hQ (mem_support_iff.2 hb)

end importedLogarithmicGeneralBound

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
theorem embed_copy_eq_rename2 :
    embedCopy p K d r m i =
      rename (mapCoordIndex (fun y : Constraint r => (y, i)) (depPrime := auxVarDepth r m) (dep := constraintDepth d r m) fun _ => rfl) :=
  ev_genericWitt_eq_rename (p := p) _

theorem map_embed_copy_witt_variable (y : Constraint r) :
    WittVector.map (embedCopy p K d r m i).toRingHom (wittVariables p (auxVarDepth r m) K y) = wittVariables p (constraintDepth d r m) K (y, i) := by
  rw [embed_copy_eq_rename2]
  exact wittMap_rename_genericWitt _ y

theorem map_embed_copy_comp_map_const :
    (WittVector.map (p := p) (embedCopy p K d r m i).toRingHom).comp (WittVector.map (p := p) (C : K →+* CoordPolynomial K (auxVarDepth r m))) =
      WittVector.map (p := p) (C : K →+* CoordPolynomial K (constraintDepth d r m)) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (embedCopy p K d r m i).commutes (x.coeff n)

theorem map_embed_copy_relation_family2 (ρ : Fin d → Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) :
    CoordinateFamily.map (embedCopy p K d r m i : CoordPolynomial K (auxVarDepth r m) →+* CoordPolynomial K (constraintDepth d r m)) (evaluatedRelations p K r m (ρ i)) =
      fun j => wittRelationFamily3 p K d r m ρ (j, i) := by
  funext j
  simp only [CoordinateFamily.map, evaluatedRelations, wittRelationFamily3]
  rw [eval₂_comp_left]
  have h := map_embed_copy_comp_map_const p K d r m i
  simp only [AlgHom.toRingHom_eq_coe] at h
  rw [h]
  congr 1
  funext y
  exact map_embed_copy_witt_variable p K d r m i y

theorem map_relation_space_le_product_space (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) :
    (relationSubmodule2 p K r m k (ρ i)).map (embedCopy p K d r m i).toLinearMap ≤ productRelationSpace p K d r m k ρ := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (mapCoordIndex (fun j : Fin 5 => (j, i))
    (depPrime := fun _ : Fin 5 => m + 1) (dep := fun _ : Fin 5 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_mem_weight_at_least3 (ω := 1) _ _ hA'.1, rename_mem_weightedSubmodule (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_map_eq, map_embed_copy_relation_family2, ev_reindex_eq_comp_rename (depPrime := fun _ : Fin 5 => m + 1)
    (dep := fun _ : Fin 5 × Fin d => m + 1) (fun j : Fin 5 => (j, i)) (fun _ => rfl) (wittRelationFamily3 p K d r m ρ),
    AlgHom.comp_apply]

theorem embed_copy_frobenius_lift2 (f : MvPolynomial (Constraint r) K) :
    embedCopy p K d r m i (wittFrobeniusSubstitution p (auxVarDepth r m) K f) = wittFrobeniusSubstitution p (constraintDepth d r m) K (rename (fun y => (y, i)) f) := by
  have key : (embedCopy p K d r m i).comp (wittFrobeniusSubstitution p (auxVarDepth r m) K) =
      (wittFrobeniusSubstitution p (constraintDepth d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow,
      ← map_embed_copy_witt_variable p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
theorem embed_copy_mem_weight_at_most2 (τ : Constraint r → ℝ) (x : ℝ) (Q : CoordPolynomial K (auxVarDepth r m)) (hQ : Q ∈ weightAtMost p (auxVarDepth r m) K τ x) :
    embedCopy p K d r m i Q ∈ weightAtMost p (constraintDepth d r m) K (fun y => τ y.1) x := by
  rw [embed_copy_eq_rename2]
  exact rename_mem_weightedSubmodule (ω := fun y : Constraint r × Fin d => τ y.1) _ hQ

end copyEmbeddingProperties

open copyEmbeddingProperties in
theorem copy_embedding_properties : copyEmbeddingProperties := fun p _ K _ d r m k ρ i =>
  ⟨map_relation_space_le_product_space p K d r m i k ρ, embed_copy_frobenius_lift2 p K d r m i,
    fun τ x Q hQ => embed_copy_mem_weight_at_most2 p K d r m i τ x Q hQ⟩

end ArithmeticCore.Gadget.MonicPolynomialData
