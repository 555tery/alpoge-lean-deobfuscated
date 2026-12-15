/- Reading edition
Extends coefficient automorphisms to a scalar extension, identifies their common fixed
elements, and proves invariant subspaces are spanned by elements from the original field.
-/

module
public import P.Arithmetic.F.FieldBaseChangeAndTranscendence
public import P.AdditionalResults.S.SemilinearDescentByFiniteStabilizers

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open IntermediateField Module

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]

variable (F K k L) in
theorem exists_extended_automorphism_action : ∃ act : (k ≃ₐ[F] k) →* (L ≃ₐ[K] L),
    ∀ (s : k ≃ₐ[F] k) (c : k), act s (algebraMap k L c) = algebraMap k L (s c) := by
  let φ (s : k ≃ₐ[F] k) : L →ₐ[K] L :=
    ⟨(Algebra.pushoutDesc L (IsScalarTower.toAlgHom F K L)
      ((IsScalarTower.toAlgHom F k L).comp s.toAlgHom) fun _ _ => mul_comm _ _).toRingHom,
      fun x => Algebra.pushoutDesc_left (R := F) (R' := k) L _ _ _ x⟩
  have hφ (s : k ≃ₐ[F] k) (c : k) : φ s (algebraMap k L c) = algebraMap k L (s c) :=
    (Algebra.pushoutDesc_right (R := F) (S := K) L (IsScalarTower.toAlgHom F K L)
      ((IsScalarTower.toAlgHom F k L).comp s.toAlgHom) (fun _ _ => mul_comm _ _) c :)
  have ext (f g : L →ₐ[K] L) (h : ∀ c, f (algebraMap k L c) = g (algebraMap k L c)) : f = g :=
    AlgHom.restrictScalars_injective F <| Algebra.IsPushout.algHom_ext (R := F) (S := K) (R' := k) (S' := L)
      (h₁ := AlgHom.ext fun c => h c) (h₂ := AlgHom.ext fun x => by simp)
  have hmul (s t : k ≃ₐ[F] k) : φ (s * t) = (φ s).comp (φ t) :=
    ext _ _ fun c => by simp only [hφ, AlgHom.comp_apply, AlgEquiv.mul_apply]
  have hBase4 : φ 1 = AlgHom.id K L := ext _ _ fun c => by simp only [hφ, AlgEquiv.one_apply, AlgHom.id_apply]
  have inv (s : k ≃ₐ[F] k) : (φ s).comp (φ s⁻¹) = AlgHom.id K L := by rw [← hmul, mul_inv_cancel, hBase4]
  have inv' (s : k ≃ₐ[F] k) : (φ s⁻¹).comp (φ s) = AlgHom.id K L := by rw [← hmul, inv_mul_cancel, hBase4]
  exact ⟨{ toFun s := AlgEquiv.ofAlgHom (φ s) (φ s⁻¹) (inv s) (inv' s)
           map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun hBase4 x
           map_mul' s t := AlgEquiv.ext fun x => DFunLike.congr_fun (hmul s t) x }, hφ⟩

variable (F K k L) in
private noncomputable def baseChangeBasis : Module.Basis (Module.Basis.ofVectorSpaceIndex F K) k L :=
  (Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout F K k L)).out.basis
    (Module.Basis.ofVectorSpace F K)

private theorem baseChangeBasis_apply (i : Module.Basis.ofVectorSpaceIndex F K) :
    baseChangeBasis F K k L i = algebraMap K L (Module.Basis.ofVectorSpace F K i) := by
  simp [baseChangeBasis, IsBaseChange.basis_apply]

section Action

variable {act : (k ≃ₐ[F] k) →* (L ≃ₐ[K] L)}
  (hact : ∀ (s : k ≃ₐ[F] k) (c : k), act s (algebraMap k L c) = algebraMap k L (s c))
include hact

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] in
private theorem act_smul (s : k ≃ₐ[F] k) (c : k) (x : L) : act s (c • x) = s c • act s x := by
  rw [Algebra.smul_def, map_mul, hact, Algebra.smul_def]

private theorem repr_automorphism_action (s : k ≃ₐ[F] k) (u : L) :
    (baseChangeBasis F K k L).repr (act s u) =
      Finsupp.mapRange s (map_zero s) ((baseChangeBasis F K k L).repr u) := by
  suffices act s u = Finsupp.linearCombination k (baseChangeBasis F K k L) (Finsupp.mapRange s (map_zero s)
      ((baseChangeBasis F K k L).repr u)) by
    rw [this, Module.Basis.repr_linearCombination]
  conv_lhs => rw [← (baseChangeBasis F K k L).linearCombination_repr u]
  simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum,
    act_smul hact, baseChangeBasis_apply]

end Action

variable [IsGalois F k] {act : (k ≃ₐ[F] k) →* (L ≃ₐ[K] L)}
  (hact : ∀ (s : k ≃ₐ[F] k) (c : k), act s (algebraMap k L c) = algebraMap k L (s c))
include hact

theorem fixed_iff_mem_algebraMap_range {u : L} : (∀ s, act s u = u) ↔ u ∈ Set.range (algebraMap K L) := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ s => hx ▸ (act s).commutes x⟩
  rw [← RingHom.coe_range, SetLike.mem_coe, ← (baseChangeBasis F K k L).linearCombination_repr u,
    Finsupp.linearCombination_apply]
  refine sum_mem fun i _ => ?_
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed ((baseChangeBasis F K k L).repr u i)).2
    fun s => by simpa [repr_automorphism_action hact] using congrArg (fun v => (baseChangeBasis F K k L).repr v i) (h s)
  refine ⟨a • Module.Basis.ofVectorSpace F K i, ?_⟩
  simp [baseChangeBasis_apply, ← ha, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

theorem span_descended_eq_of_invariant (V : Submodule k L) (hV : ∀ s, ∀ u ∈ V, act s u ∈ V) :
    Submodule.span k (algebraMap K L '' {h : K | algebraMap K L h ∈ V}) = V := by
  classical
  let σ : (k ≃ₐ[F] k) →* (k ≃+* k) :=
    { toFun := AlgEquiv.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let ρ : (k ≃ₐ[F] k) →* Module.End ℤ L :=
    { toFun g := (act g).toAddMonoidHom.toIntLinearMap
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp }
  have key := coordinateData.V.galois_descent σ ρ (fun g a w => act_smul hact g a w) (fun a => by
      refine ((minpoly F a).rootSet k).toFinite.subset ?_
      rintro _ ⟨g, rfl⟩
      refine (Polynomial.mem_rootSet).2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩
      change Polynomial.aeval ((g : k →ₐ[F] k) a) _ = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])
    (fun w => ⟨((baseChangeBasis F K k L).repr w).support.image ((baseChangeBasis F K k L).repr w), fun g hg => by
      change act g w = w
      refine (baseChangeBasis F K k L).repr.injective ?_
      rw [repr_automorphism_action hact]
      ext i
      by_cases hi : i ∈ ((baseChangeBasis F K k L).repr w).support
      · exact hg _ (Finset.mem_image_of_mem _ hi)
      · simp [Finsupp.notMem_support_iff.1 hi]⟩) V hV
  conv_rhs => rw [key]
  congr 1
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, fun g => (act g).commutes x⟩
  · rintro ⟨hu, hfix⟩
    obtain ⟨x, rfl⟩ := (fixed_iff_mem_algebraMap_range hact).1 hfix
    exact ⟨x, hu, rfl⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
