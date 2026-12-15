/- Reading edition
Shows that scalar extension preserves integrality, pole bounds, and regular differentials,
and compares dimensions of finite subspaces under base change.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace FunctionFieldBaseChange

open Module IntermediateField

theorem finrank_le_of_exceptional_generator {k k' M M' : Type} [Field k] [Field k'] [Algebra k k'] [AddCommGroup M]
    [Module k M] [AddCommGroup M'] [Module k M'] [Module k' M'] [IsScalarTower k k' M']
    {ε : M →ₗ[k] M'} (h : IsBaseChange k' ε) (N : Submodule k M) (N' : Submodule k' M')
    [FiniteDimensional k N] [FiniteDimensional k' N'] (hN : ∀ x ∈ N, ε x ∈ N') :
    finrank k N ≤ finrank k' N' := by
  classical
  let b := Module.finBasis k N
  let v : Fin (finrank k N) → M := fun i => (b i : M)
  have hWitness : LinearIndependent k v := b.linearIndependent.map' N.subtype N.ker_subtype
  have hs : LinearIndepOn k id (Set.range v) := (linearIndepOn_id_range_iff hWitness.injective).2 hWitness
  let B := Basis.extend hs
  let B' := IsBaseChange.basis B h
  let j : Fin (finrank k N) → hs.extend (Set.subset_univ _) :=
    fun i => ⟨v i, hs.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩
  have hj : Function.Injective j := fun a c hac =>
    hWitness.injective (by have h' := congrArg Subtype.val hac; exact h')
  have hli : LinearIndependent k' (fun i => ε (v i)) := by
    have := B'.linearIndependent.comp j hj
    convert this using 1
    funext i
    simp [B', B, j, IsBaseChange.basis_apply, Basis.coe_extend]
  let w : Fin (finrank k N) → N' := fun i => ⟨ε (v i), hN _ (b i).2⟩
  have hw : LinearIndependent k' w := LinearIndependent.of_comp N'.subtype hli
  simpa using hw.fintype_card_le_finrank

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

theorem mem_hom_iff_intertwines (x y : K) (hy : y ∈ Algebra.adjoin k {x}) :
    algebraMap K K' y ∈ Algebra.adjoin k' {algebraMap K K' x} := by
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.1 hz]
    exact Algebra.subset_adjoin rfl
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' K']
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

def hom (x : K) : Algebra.adjoin k {x} →+* Algebra.adjoin k' {algebraMap K K' x} where
  toFun y := ⟨algebraMap K K' y, mem_hom_iff_intertwines x y.1 y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem isIntegral_algebraMap_adjoin (x f : K) (x' : K') (hx : algebraMap K K' x = x')
    (hf : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k' {x'}) (algebraMap K K' f) := by
  subst hx
  refine IsIntegral.map_of_comp_eq (hom (k := k) (k' := k') x) (algebraMap K K') ?_ hf
  ext y
  rfl

theorem algebraMap_mem_poleBoundedSpace (φ : K) (m : ℕ) (f : K) (hf : f ∈ MilnorWood2.polePowerSpace k φ m) :
    algebraMap K K' f ∈ MilnorWood2.polePowerSpace k' (algebraMap K K' φ) m := by
  have : MilnorWood2.polePowerSpace k φ m ≤
      ((MilnorWood2.polePowerSpace k' (algebraMap K K' φ) m).restrictScalars k).comap
        (IsScalarTower.toAlgHom k K K').toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨h1, h2⟩
    refine Submodule.subset_span ⟨isIntegral_algebraMap_adjoin φ y _ rfl h1, ?_⟩
    have := isIntegral_algebraMap_adjoin (k := k) (k' := k') φ⁻¹ (y / φ ^ m) _ (map_inv₀ (algebraMap K K') φ) h2
    rwa [map_div₀, map_pow] at this
  exact this hf

theorem kaehlerMap_mem_of_mem (ω : Ω[K⁄k]) (hω : ω ∈ regularFormsAtAllValuationRings k K) :
    KaehlerDifferential.map k k' K K' ω ∈ regularFormsAtAllValuationRings k' K' := by
  simp only [regularFormsAtAllValuationRings, Submodule.mem_iInf] at hω ⊢
  intro W hW
  let O := W.comap (algebraMap K K')
  have hO : ∀ c : k, algebraMap k K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k k' K']
    exact hW _
  have hle : SmoothCurveData.formsOn2 k (O : Set K) ≤
      ((SmoothCurveData.formsOn2 k' (W : Set K')).restrictScalars k).comap
        ((KaehlerDifferential.map k k' K K').restrictScalars k) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, u, hu, rfl⟩
    show KaehlerDifferential.map k k' K K' (c • KaehlerDifferential.D k K u) ∈
      SmoothCurveData.formsOn2 k' (W : Set K')
    rw [LinearMap.map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul K' c (KaehlerDifferential.D k' K' (algebraMap K K' u))]
    exact Submodule.subset_span ⟨_, hc, _, hu, rfl⟩
  exact hle (hω O hO)

end

end FunctionFieldBaseChange

theorem genus_base_change_of_inputs : GenusInvarianceOfBaseChange := by
  intro _ _ hFG _ hEF k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hadj g hg
  obtain ⟨hProj3, hFinrank8, hdeg⟩ := hEF k K k' K' hK halg hadj
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  have : Algebra.IsPushout k k' K K' := hProj3.symm
  have : FiniteDimensional k (regularFormsAtAllValuationRings k K) := ((hFG k K).2 hK).1
  have : FiniteDimensional k' (regularFormsAtAllValuationRings k' K') := ((hFG k' K').2 hFinrank8).1
  have hg' : HasRiemannRochGenus k' K' (Module.finrank k' (regularFormsAtAllValuationRings k' K')) :=
    ((hFG k' K').1 _).2 ⟨hFinrank8, rfl⟩
  have hKAux6 : Module.finrank k (regularFormsAtAllValuationRings k K) = g := (((hFG k K).1 g).1 hg).2
  have h1 : g ≤ Module.finrank k' (regularFormsAtAllValuationRings k' K') := hKAux6 ▸
    FunctionFieldBaseChange.finrank_le_of_exceptional_generator (KaehlerDifferential.isBaseChange k k' K K') _ _
      fun ω hω => FunctionFieldBaseChange.kaehlerMap_mem_of_mem ω hω
  obtain ⟨⟨φ, hφ⟩, imported_bound_spec⟩ := hg
  obtain ⟨hStepError, hAux28, hRealization⟩ := imported_bound_spec φ hφ
  obtain ⟨hGeneric, hDegBound⟩ := hdeg φ hStepError
  have hφ' : algebraMap K K' φ ∉ (algebraMap k' K').range := by
    rintro ⟨c, hc⟩
    exact hGeneric (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨_, _, hDerivAux5⟩ := hg'.2 _ hφ'
  set g' := Module.finrank k' (regularFormsAtAllValuationRings k' K')
  have hn : 0 < Module.finrank (IntermediateField.adjoin k {φ}) K := Module.finrank_pos
  obtain ⟨m, hm, hm', hProductBound3⟩ :=
    (hRealization.and (hDerivAux5.and (Filter.eventually_ge_atTop (g + g' + 1)))).exists
  rw [hDegBound] at hm'
  have hmn : m ≤ m * Module.finrank (IntermediateField.adjoin k {φ}) K :=
    Nat.le_mul_of_pos_right m hn
  have : FiniteDimensional k (MilnorWood2.polePowerSpace k φ m) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k' (MilnorWood2.polePowerSpace k' (algebraMap K K' φ) m) :=
    Module.finite_of_finrank_pos (by omega)
  have h2 := FunctionFieldBaseChange.finrank_le_of_exceptional_generator
    (Algebra.IsPushout.out (R := k) (S := k') (R' := K) (S' := K'))
    (MilnorWood2.polePowerSpace k φ m) (MilnorWood2.polePowerSpace k' (algebraMap K K' φ) m)
    fun f hf => FunctionFieldBaseChange.algebraMap_mem_poleBoundedSpace φ m f hf
  have : g' = g := by
    change _ ≤ Module.finrank k' (MilnorWood2.polePowerSpace k' (algebraMap K K' φ) m) at h2
    omega
  exact this ▸ hg'

end ArithmeticCore.SmoothCurveData
