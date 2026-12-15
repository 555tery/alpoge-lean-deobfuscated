/- Reading edition
Constructs a basis indexed by nongap orders and proves that formal smoothness of a
standard filtration ring persists under coefficient change to a field.
-/

import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.S.StandardFiltrationGeneratorExpansions

noncomputable section

open scoped LaurentSeries TensorProduct

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.Expansion2.IntegralClosureAndPointCriteria.FiltrationBaseChange

open ArithmeticCore.MilnorWood2.Genus2

variable {R : Type} [CommRing R] {g : ℕ}

def nongapGenerator (C : SaturatedFiltration R g) (l : {l : ℕ // l ∉ C.order_nonpos_and_gap_encard_eq}) : C.ring :=
  ⟨C.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩

private theorem coe_smul_subalgebra2 {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : (c • y).1 = c • y.1 := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, algebraMap_eq_single_zero, HahnSeries.single_zero_mul_eq_smul]

theorem nongap_generators_independent {C : SaturatedFiltration R g} (hC : C.IsStandard) : LinearIndependent R (nongapGenerator C) := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) hs
  simp only [AddSubmonoidClass.coe_finsetSum, coe_smul_subalgebra2, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, nongapGenerator] at h
  rw [Finset.sum_eq_single i ?_ (fun h => absurd hi h), hC.coeffSingle i.1 i.2 i.1 i.2] at h
  · simpa using h
  · intro j _ hji
    have hNonzero : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [hC.coeffSingle j.1 j.2 i.1 i.2]
    simp [hNonzero]

theorem top_le_span_nongap_generators {C : SaturatedFiltration R g} (hC : C.IsStandard) :
    (⊤ : Submodule R C.ring) ≤ Submodule.span R (Set.range (nongapGenerator C)) := by
  classical
  intro y _
  let S := (LaurentFiltrations.Expansion2.BasisReduction.scaledRootExpansionStatement.finite_nonzero_nonpos_coeffs y.1).toFinset
  let w : ℕ → C.ring := fun l => if h : l ∈ C.order_nonpos_and_gap_encard_eq then 0 else y.1.coeff (-(l : ℤ)) • nongapGenerator C ⟨l, h⟩
  have hw : ∀ l, w l ∈ Submodule.span R (Set.range (nongapGenerator C)) := fun l => by
    by_cases h : l ∈ C.order_nonpos_and_gap_encard_eq
    · simp only [w, h, ↓reduceDIte]; exact zero_mem _
    · simp only [w, h, ↓reduceDIte]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hw' : ∀ l, (w l).1 = y.1.coeff (-(l : ℤ)) • C.f l := fun l => by
    by_cases h : l ∈ C.order_nonpos_and_gap_encard_eq
    · simp only [w, h, ↓reduceDIte, ZeroMemClass.coe_zero, hC.zero l h, smul_zero]
    · simp only [w, h, ↓reduceDIte, coe_smul_subalgebra2, nongapGenerator]
  have hy : y.1 = ∑ l ∈ S, y.1.coeff (-(l : ℤ)) • C.f l := by
    conv_lhs => rw [(LaurentFiltrations.Expansion2.BasisReduction.scaledRootExpansionStatement.mem_ring_iff_eq_finsum_coeff_smul C hC y.1).1 y.2]
    refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, S]
    intro h0
    exact hl (by simp [h0])
  have hz : (∑ l ∈ S, w l) = y := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, hy]
    exact Finset.sum_congr rfl fun l _ => hw' l)
  rw [← hz]
  exact Submodule.sum_mem _ fun l _ => hw l

def nongapBasis {C : SaturatedFiltration R g} (hC : C.IsStandard) : Module.Basis {l : ℕ // l ∉ C.order_nonpos_and_gap_encard_eq} R C.ring :=
  Module.Basis.mk (nongap_generators_independent hC) (top_le_span_nongap_generators hC)

theorem nongap_basis_apply {C : SaturatedFiltration R g} (hC : C.IsStandard) (l : {l : ℕ // l ∉ C.order_nonpos_and_gap_encard_eq}) :
    nongapBasis hC l = nongapGenerator C l := by
  simp [nongapBasis]

def filtrationRingMap (C : SaturatedFiltration R g) {L : Type} [CommRing L] (ρ : R →+* L) : C.ring →+* (C.map ρ).ring :=
  ((ArithmeticCore.MilnorWood2.Genus2.BaseChange.mapRingHom3 ρ).comp (C.ring.val : C.ring →+* R⸨X⸩)).codRestrict
    (C.map ρ).ring fun y => ArithmeticCore.MilnorWood2.Genus2.BaseChange.map_mem_filtration_ring ρ y.2

theorem formally_smooth_filtration_map {R : Type} [CommRing R] {g : ℕ} (C : SaturatedFiltration R g)
    (hC : C.IsStandard) [Algebra.FormallySmooth R C.ring] {L : Type} [Field L] (ρ : R →+* L) :
    Algebra.FormallySmooth L (C.map ρ).ring := by
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (C.map ρ).ring := ((algebraMap L (C.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (C.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : C.ring →ₐ[R] (C.map ρ).ring :=
    { filtrationRingMap C ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [algebraMap_eq_single_zero, ArithmeticCore.MilnorWood2.Genus2.BaseChange.map_single2, algebraMap_eq_single_zero] }
  let e₀ : L ⊗[R] C.ring →ₐ[L] (C.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let b_le_T2 := Algebra.TensorProduct.basis L (nongapBasis hC)
  have hWitness : ∀ i, e₀ (b_le_T2 i) = ⟨(C.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, nongap_basis_apply]
    rfl
  have hli : LinearIndependent L fun i => e₀ (b_le_T2 i) := by
    have h := nongap_generators_independent (ArithmeticCore.MilnorWood2.Genus2.BaseChange.isStandard_map2 ρ hC)
    have heq : (fun i : {l : ℕ // l ∉ C.order_nonpos_and_gap_encard_eq} => e₀ (b_le_T2 i)) = nongapGenerator (C.map ρ) :=
      funext fun i => by rw [hWitness]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (b_le_T2 i)) ∘ₗ b_le_T2.repr.toLinearMap :=
      b_le_T2.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (b_le_T2 i)) ∘ₗ b_le_T2.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (b_le_T2 i)) from hli).comp
        b_le_T2.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (C.map ρ).ring ≤ e₀.range.map (C.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩)

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.Expansion2.IntegralClosureAndPointCriteria.FiltrationBaseChange
