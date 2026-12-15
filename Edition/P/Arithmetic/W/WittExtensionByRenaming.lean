/- Reading edition
Proves that compatible variable renamings preserve Witt symbols, Frobenius lifts,
evaluations, relation spaces, weight bounds and the first Witt null space.
-/

import P.Arithmetic.B.BinaryPeriodReductionStatements
import P.Arithmetic.W.WittCopyEmbeddingCompatibility

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding (mapCoordIndex ev_genericWitt_eq_rename
    wittMap_rename_genericWitt rename_mem_weightedSubmodule)

namespace WittExtensionCompatibility

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι ι' κ κ' : Type} {K : Type} [Field K]

abbrev mapConstantDepthCoordIndex (n : ℕ) (f : ι → ι') : CoordIndex (fun _ : ι => n) → CoordIndex (fun _ : ι' => n) :=
  mapCoordIndex (depPrime := fun _ : ι => n) (dep := fun _ : ι' => n) f fun _ => rfl

theorem map_symbol_eq_symbol_rename (f : ι → ι') (ρ₀ : MvPolynomial ι ℤ) :
    WittVector.map (rename (mapConstantDepthCoordIndex n f) :
        CombinationSystem p n ι →ₐ[PrimeCoordinates.PrimeFieldClosure p] CombinationSystem p n ι').toRingHom
        (symbol p n ρ₀) =
      symbol p n (rename f ρ₀) := by
  rw [symbol, symbol, eval₂_comp_left, eval₂_rename]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l
    exact wittMap_rename_genericWitt (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (depPrime :=
        fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl) l

theorem rename_frobenius_lift (f : ι → ι') (x : MvPolynomial ι K) :
    rename (mapConstantDepthCoordIndex n f) (wittFrobeniusSubstitution p (fun _ : ι => n) K x) =
        wittFrobeniusSubstitution p (fun _ : ι' => n) K (rename f x) := by
  have h : (rename (mapConstantDepthCoordIndex n f)).comp (wittFrobeniusSubstitution p (fun _ : ι => n) K) =
      (wittFrobeniusSubstitution p (fun _ : ι' => n) K).comp (rename f) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow]
    congr 1
    have := congrArg (fun w => WittVector.coeff w 0) (wittMap_rename_genericWitt (p := p) (K := K) (depPrime := fun _ : ι => n)
      (dep := fun _ : ι' => n) (φ := f) (fun _ => rfl) l)
    simpa [WittVector.map_coeff] using this
  exact DFunLike.congr_fun h x

theorem rename_ev_of_coeff_eq (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (CombinationSystem p n ι)) (r' : κ' →
    WittVector p (CombinationSystem p n ι'))
    (hr : ∀ i j, rename (mapConstantDepthCoordIndex n f) ((r i).coeff j) = (r' (g i)).coeff j) (Q :
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : κ => n) :
    rename (mapConstantDepthCoordIndex n f) (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) r Q) =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ' => n) r' (rename (mapConstantDepthCoordIndex n g) Q) := by
  have h : (rename (mapConstantDepthCoordIndex n f)).comp (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) r) =
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ' => n) r').comp (rename (mapConstantDepthCoordIndex n g)) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev_X, rename_X, ev_X]
    exact hr v.1.1 v.1.2
  exact DFunLike.congr_fun h Q

theorem rename_mem_relation_space (k : ℕ) (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (CombinationSystem p n ι))
    (r' : κ' → WittVector p (CombinationSystem p n ι')) (hr : ∀ i j, rename (mapConstantDepthCoordIndex n f)
        ((r i).coeff j) = (r' (g i)).coeff j)
    (P : CombinationSystem p n ι) (hP : P ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k r) :
    rename (mapConstantDepthCoordIndex n f) P ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k r' := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hP
  refine Submodule.mem_map.2 ⟨rename (mapConstantDepthCoordIndex n g) Q, Submodule.mem_inf.2 ⟨?_, ?_⟩,
      (rename_ev_of_coeff_eq f g r r' hr Q).symm⟩
  · exact ArithmeticCore.A.rename_mem_weight_at_least3 g (fun _ => rfl) (Submodule.mem_inf.1 hQ).1
  · exact rename_mem_weightedSubmodule (φ := g) (fun _ => rfl) (Submodule.mem_inf.1 hQ).2

theorem map_mem_submodule_mul {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    {M N : Submodule K A} {M' N' : Submodule K B} (hM : ∀ x ∈ M, φ x ∈ M') (hN : ∀ x ∈ N, φ x ∈ N')
    {x : A} (hx : x ∈ M * N) : φ x ∈ M' * N' := by
  have h := Submodule.mem_map_of_mem (f := φ.toLinearMap) hx
  rw [Submodule.map_mul] at h
  exact mul_le_mul' ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hM y hy)
    ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hN y hy) h

theorem eval_map_int_eq_symbol (ρ₀ : MvPolynomial ι ℤ) :
    eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p))
        (map (Int.castRingHom (NumberFields.ResidueClosureWittVectors p)) ρ₀) =
      symbol p n ρ₀ := by
  rw [eval₂_map, symbol]
  congr 1
  exact RingHom.ext_int _ _

end WittExtensionCompatibility

open WittExtensionCompatibility in
theorem witt_extension_compatibility : WittExtensionCompatibility := by
  intro p _ n k ι ι' κ κ' f g ρ ρ' u u' e τ' γ hρ hu he φ
  have hφ : φ = rename (mapConstantDepthCoordIndex n f) := by
    have h := ev_genericWitt_eq_rename (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (depPrime :=
        fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl)
    exact h
  have hr : ∀ i j, rename (mapConstantDepthCoordIndex n f) ((symbol p n (ρ i)).coeff j) = (symbol p n (ρ' (g i))).coeff j := by
    intro i j
    rw [hρ, ← map_symbol_eq_symbol_rename f (ρ i), WittVector.map_coeff]
    rfl
  have hrel : ∀ P ∈ truncatedRelationSpace p n k ρ, φ P ∈ truncatedRelationSpace p n k ρ' := by
    intro P hP
    rw [hφ]
    exact map_mem_submodule_mul _ (rename_mem_relation_space k f g _ _ hr) (fun x hx => rename_mem_weightedSubmodule (φ :=
        f) (fun _ => rfl) hx) hP
  refine ⟨hrel, fun x => ?_, fun D P hP => ?_, fun P hP => ?_⟩
  · rw [hφ, frobeniusSymbol, frobeniusSymbol, rename_frobenius_lift, map_rename]
  · rw [hφ]
    exact rename_mem_weightedSubmodule (φ := f) (fun _ => rfl) hP
  · rw [hφ]
    have hr' : ∀ i j, rename (mapConstantDepthCoordIndex n f) ((eval₂ (WittVector.map C) (wittVariables p (fun _ : ι =>
        n) (PrimeCoordinates.PrimeFieldClosure p))
        (map (Int.castRingHom (NumberFields.ResidueClosureWittVectors p)) (ρ i))).coeff j) =
        (eval₂ (WittVector.map C) (wittVariables p (fun _ : ι' => n) (PrimeCoordinates.PrimeFieldClosure p))
          (map (Int.castRingHom (NumberFields.ResidueClosureWittVectors p)) (ρ' (g i)))).coeff j := by
      intro i j
      rw [eval_map_int_eq_symbol, eval_map_int_eq_symbol]
      exact hr i j
    have hU : rename (mapConstantDepthCoordIndex n f) (wittFrobeniusSubstitution p (fun _ : ι =>
        n) (PrimeCoordinates.PrimeFieldClosure p) (X u)) =
        wittFrobeniusSubstitution p (fun _ : ι' => n) (PrimeCoordinates.PrimeFieldClosure p) (X (f u)) := by
      rw [rename_frobenius_lift, rename_X]
    simp only [NumberFields.wittNullSpace, null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf, hu, he,
      pow_one] at hP ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hP
    refine ⟨⟨rename_mem_weightedSubmodule (φ := f) (fun _ => rfl) h1, rename_mem_weightedSubmodule (φ :=
        f) (fun _ => rfl) h2⟩, fun _ => ?_⟩
    refine map_mem_submodule_mul _ (fun x hx => ?_) (fun x hx => rename_mem_weightedSubmodule (φ := f) (fun _ => rfl) hx) (h3 ())
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (rename_mem_relation_space k f g _ _ hr' z hz)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hU]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)

end ArithmeticCore.Flat
