/- Reading edition
Shows that embedding a polynomial ring into a chosen copy commutes with renaming, Witt
variables, Frobenius and relation families, and preserves weight filtrations and relation
subspaces.
-/

import P.ExplicitBounds.A.AlgebraicStepDefinitions
import P.ExplicitBounds.W.WittPolynomialWeightFiltration
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithBounds.WittPolynomials
open AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding (mapCoordIndex ev_genericWitt_eq_rename
    wittMap_rename_genericWitt rename_mem_weightedSubmodule
  indexWeight_mapDomain_reindex multiIndexWeight_single)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Renaming

variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {depPrime : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem ev_comp_rename_mapCoordIndex (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) (z : CoordinateFamily p ι S) :
    ev K depPrime (fun k => z (φ k)) = (ev K dep z).comp (rename (mapCoordIndex φ h)) :=
  MvPolynomial.algHom_ext fun _ => by simp only [AlgHom.comp_apply, rename_X, ev_X]; rfl

private theorem rename_mem_weightAtLeast (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : CoordPolynomial K depPrime} (hQ : Q ∈ weightAtLeast p depPrime K (fun k => ω (φ k)) γ) :
    rename (mapCoordIndex φ h) Q ∈ weightAtLeast p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ indexWeight p ω _
  rw [indexWeight_mapDomain_reindex]
  exact hQ (mem_support_iff.2 hb)

end Renaming

private theorem frobenius_map_int_eq_coeff_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) ℤ) :
    wittFrobeniusSubstitution p (uniformDepth r m) K (map (Int.castRingHom K) f) =
      (aeval (wittVariables p (uniformDepth r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (CoordPolynomial K (uniformDepth r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (CoordPolynomial K (uniformDepth r m)) p := ExpChar.prime Fact.out
  have h : (wittFrobeniusSubstitution p (uniformDepth r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoordPolynomial K (uniformDepth r m)) p m).comp
        (WittVector.constantCoeff.comp (aeval (wittVariables p (uniformDepth r m) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast C a, map_intCast, map_intCast]) fun l => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, wittFrobeniusSubstitution, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, iterateFrobenius_def] at this
  exact this

theorem frobenius_rel_mem_relationSubspace (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7) (hk : 1 ≤ k) :
    wittFrobeniusSubstitution p (uniformDepth r m) (PrimeFieldClosure p) (map (Int.castRingHom _)
        (ArithmeticCore.HeightElimination.rel r j)) ∈
      relationSubspace p (PrimeFieldClosure p) r m k := by
  have : CharP (PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeFieldClosure p)).injective p
  let v : CoordIndex fun _ : Fin 7 => m + 1 := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin 7 => m + 1).support =
      {Finsupp.single v (p ^ m)} :=
    support_X_pow v _
  have hSingleWeightOne : indexWeight p 1 (Finsupp.single v (p ^ m)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [multiIndexWeight_single, coordWeight]
    simp [v, pow_succ]
    field_simp
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightedDegGeOne (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, hSingleWeightOne]
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, hSingleWeightOne]
    exact_mod_cast hk
  · rw [frobenius_map_int_eq_coeff_pow, AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

section Copy

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
private theorem embedCopy_eq_rename :
    embedCopy p K d r m i = rename (mapCoordIndex (fun y : ArithmeticCore.HeightElimination.AuxVar2 r =>
        (y, i)) (depPrime := uniformDepth r m)
      (dep := uniformDepthProd d r m) fun _ => rfl) :=
  ev_genericWitt_eq_rename (p := p) _

private theorem map_embedCopy_wittVariables (y : ArithmeticCore.HeightElimination.AuxVar2 r) :
    WittVector.map (embedCopy p K d r m i).toRingHom (wittVariables p (uniformDepth r m) K y) =
      wittVariables p (uniformDepthProd d r m) K (y, i) := by
  rw [embedCopy_eq_rename]
  exact wittMap_rename_genericWitt _ y

private theorem map_embedCopy_relationFamily :
    CoordinateFamily.map (embedCopy p K d r m i : CoordPolynomial K (uniformDepth r m) →+* CoordPolynomial K (uniformDepthProd d r m))
      (relationWittTuple p K r m) = fun j => relationFamilyProd p K d r m (j, i) := by
  funext j
  unfold CoordinateFamily.map relationWittTuple relationFamilyProd
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact map_embedCopy_wittVariables p K d r m i y

end Copy

theorem relationSubspace_map_le (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d) :
    (relationSubspace p (PrimeFieldClosure p) r m k).map (embedCopy p (PrimeFieldClosure p) d r m i).toLinearMap ≤
      relationSubspaceProd p (PrimeFieldClosure p) d r m k := by
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  let φ := mapCoordIndex (fun j : Fin 7 => (j, i)) (depPrime := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl
  refine ⟨rename φ A, ⟨rename_mem_weightAtLeast (ω := 1) _ _ hA.1, rename_mem_weightedSubmodule (ω := 1) _ hA.2⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ev_map_eq,
    map_embedCopy_relationFamily, ev_comp_rename_mapCoordIndex (depPrime := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl),
    AlgHom.comp_apply]

theorem embedCopy_frobenius (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d)
    (f : MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) (PrimeFieldClosure p)) :
    embedCopy p _ d r m i (wittFrobeniusSubstitution p (uniformDepth r m) _ f) =
      wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (rename (fun y => (y, i)) f) := by
  have key : (embedCopy p (PrimeFieldClosure p) d r m i).comp (wittFrobeniusSubstitution p (uniformDepth r m) _) =
      (wittFrobeniusSubstitution p (uniformDepthProd d r m) _).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow,
      ← map_embedCopy_wittVariables p _ d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem embedCopy_mem_weightAtMost (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d) (τ :
    ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) (x :
    ℝ)
    (Q : CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m)) (hQ : Q ∈ weightAtMost p (uniformDepth r m) _ τ x) :
    embedCopy p _ d r m i Q ∈ weightAtMost p (uniformDepthProd d r m) _ (fun y => τ y.1) x := by
  rw [embedCopy_eq_rename]
  exact rename_mem_weightedSubmodule (ω := fun y : ArithmeticCore.HeightElimination.AuxVar2 r × Fin d => τ y.1) _ hQ

end ArithBounds.AlgebraicStep
