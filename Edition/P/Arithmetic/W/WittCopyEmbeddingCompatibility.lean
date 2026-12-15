/- Reading edition
Identifies the copy embedding with coordinate renaming and proves that it preserves
relation space membership, Frobenius lifts and upper weight bounds.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatements
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding (mapCoordIndex ev_genericWitt_eq_rename
    wittMap_rename_genericWitt rename_mem_weightedSubmodule indexWeight_mapDomain_reindex)

section importedLogarithmicGeneralBound
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {depPrime : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem witt_eval_reindex_eq_comp_rename (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) (z : CoordinateFamily p ι S) :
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

section copy
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

theorem embed_copy_eq_rename :
    wittCoordinateInclusion p K d r m i = rename (mapCoordIndex (fun y : AuxVar2 r => (y, i)) (depPrime :=
        auxVarDepth r m) (dep := copiedAuxVarDepth d r m) fun _ => rfl) :=
  ev_genericWitt_eq_rename (p := p) _

theorem map_embed_copy_witt_variables (y : AuxVar2 r) :
    WittVector.map (wittCoordinateInclusion p K d r m i).toRingHom (wittVariables p (auxVarDepth r m) K y) =
        wittVariables p (copiedAuxVarDepth d r m) K (y, i) := by
  rw [embed_copy_eq_rename]
  exact wittMap_rename_genericWitt _ y

theorem map_embed_copy_relation_family :
    CoordinateFamily.map (wittCoordinateInclusion p K d r m i : CoordPolynomial K (auxVarDepth r m) →+* CoordPolynomial K
        (copiedAuxVarDepth d r m)) (wittRelationValues2 p K r m) = fun j => copiedWittRelations p K d r m (j, i) := by
  funext j
  simp only [CoordinateFamily.map, wittRelationValues2, copiedWittRelations]
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact map_embed_copy_witt_variables p K d r m i y

theorem map_relation_space_le_copies (k : ℕ) : (auxRelationSpace p K r m k).map (wittCoordinateInclusion p K
    d r m i).toLinearMap ≤ copiedRelationSpace p K d r m k := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (mapCoordIndex (fun j : Fin 7 => (j, i))
    (depPrime := fun _ : Fin 7 => m + 1) (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_mem_weight_at_least3 (ω := 1) _ _ hA'.1, rename_mem_weightedSubmodule (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_map_eq, map_embed_copy_relation_family, witt_eval_reindex_eq_comp_rename (depPrime := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl) (copiedWittRelations p K d r m),
    AlgHom.comp_apply]

theorem embed_copy_frobenius_lift (f : MvPolynomial (AuxVar2 r) K) :
    wittCoordinateInclusion p K d r m i (wittFrobeniusSubstitution p (auxVarDepth r m) K f) =
        wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) K (rename (fun y => (y, i)) f) := by
  have key : (wittCoordinateInclusion p K d r m i).comp (wittFrobeniusSubstitution p (auxVarDepth r m) K) =
      (wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow,
      ← map_embed_copy_witt_variables p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem embed_copy_mem_weight_at_most (τ : AuxVar2 r → ℝ) (x : ℝ) (Q : CoordPolynomial K (auxVarDepth r m)) (hQ :
    Q ∈ weightAtMost p (auxVarDepth r m) K τ x) :
    wittCoordinateInclusion p K d r m i Q ∈ weightAtMost p (copiedAuxVarDepth d r m) K (fun y => τ y.1) x := by
  rw [embed_copy_eq_rename]
  exact rename_mem_weightedSubmodule (ω := fun y : AuxVar2 r × Fin d => τ y.1) _ hQ

end copy

theorem copy_embedding_properties : copyEmbeddingProperties := fun p _ d r m k i =>
  ⟨map_relation_space_le_copies p _ d r m i k, embed_copy_frobenius_lift p _ d r m i, fun τ x Q hQ =>
      embed_copy_mem_weight_at_most p _ d r m i τ x Q hQ⟩

end ArithmeticCore.A
