/- Reading edition
Identifies each two-chart quotient with a common space of valuation-indexed families
modulo integral families and diagonal functions, establishing independence of the affine
cover.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace affine_cover_quotient_invariant

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def rep (k K : Type) [Field k] [Field K] [Algebra k K] :
    Submodule k (ValuationSubring K → K) where
  carrier := {r | {W : ValuationSubring K | Over k W ∧ r W ∉ W}.Finite}
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Pi.zero_apply, zero_mem, not_true_eq_false, and_false,
      Set.setOf_false, Set.finite_empty]
  add_mem' := by
    intro r s hr hs
    refine (Set.Finite.union hr hs).subset ?_
    rintro W ⟨hW, h⟩
    by_contra h'
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not] at h'
    exact h (add_mem (h'.1 hW) (h'.2 hW))
  smul_mem' := by
    intro c r hr
    refine Set.Finite.subset hr ?_
    rintro W ⟨hW, h⟩
    refine ⟨hW, fun h' => h ?_⟩
    simp only [Pi.smul_apply, Algebra.smul_def]
    exact mul_mem (hW c) h'

def integralFamilySubmodule (k K : Type) [Field k] [Field K] [Algebra k K] :
    Submodule k (ValuationSubring K → K) where
  carrier := {r | ∀ W : ValuationSubring K, Over k W → r W ∈ W}
  zero_mem' := fun W _ => zero_mem W
  add_mem' := fun hr hs W hW => add_mem (hr W hW) (hs W hW)
  smul_mem' := fun c r hr W hW => by
    simp only [Pi.smul_apply, Algebra.smul_def]
    exact mul_mem (hW c) (hr W hW)

def diagonalEmbedding (k K : Type) [Field k] [Field K] [Algebra k K] : K →ₗ[k] ValuationSubring K → K :=
  LinearMap.pi fun _ => LinearMap.id

def null (k K : Type) [Field k] [Field K] [Algebra k K] : Submodule k (ValuationSubring K → K) :=
  integralFamilySubmodule k K ⊔ LinearMap.range (diagonalEmbedding k K)

abbrev nullQuotient (k K : Type) [Field k] [Field K] [Algebra k K] : Type :=
  rep k K ⧸ (null k K).comap (rep k K).subtype

open Classical in
def restrictedDiagonal (A : Subalgebra k K) : K →ₗ[k] ValuationSubring K → K where
  toFun f W := if (A : Set K) ⊆ W then f else 0
  map_add' f g := by
    funext W
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext W
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem over_of_subalgebra_subset {A : Subalgebra k K} {W : ValuationSubring K} (h : (A : Set K) ⊆ W) : Over k W :=
  fun c => h (A.algebraMap_mem c)

theorem sup_subset_valuationSubring {A B : Subalgebra k K} {W : ValuationSubring K} (hA : (A : Set K) ⊆ W)
    (hB : (B : Set K) ⊆ W) : ((A ⊔ B : Subalgebra k K) : Set K) ⊆ W := by
  let V : Subalgebra k K := { W.toSubring with algebraMap_mem' := over_of_subalgebra_subset hA }
  exact (sup_le (show A ≤ V from fun x hx => hA hx) (show B ≤ V from fun x hx => hB hx) :
    A ⊔ B ≤ V)

theorem mem_of_support_monomials_mem2 (hO : DedekindOverringProperties) {A : Subalgebra k K} (hA : IsAffineDedekindModel A) (C : Subalgebra k K)
    (hAC : A ≤ C) (f : K) (h : ∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) : f ∈ C :=
  (hO K A.toSubring hA.isDedekind hA.fraction).1 C.toSubring (fun _ hx => hAC hx) f h

theorem approx (hP : ApproximationConditions) {A : Subalgebra k K} (hA : IsAffineDedekindModel A)
    (r : ValuationSubring K → K) (hr : {W : ValuationSubring K | Over k W ∧ r W ∉ W}.Finite) :
    ∃ f : K, ∀ W : ValuationSubring K, (A : Set K) ⊆ W → r W - f ∈ W := by
  classical
  let S := hr.toFinset.filter fun W : ValuationSubring K => (A : Set K) ⊆ W
  obtain ⟨f, h1, h2⟩ := hP K A.toSubring hA.isDedekind hA.fraction S r 1
    (fun P hP => (Finset.mem_filter.mp hP).2)
  refine ⟨f, fun W hW => ?_⟩
  by_cases hS : W ∈ S
  · have := neg_mem (h1 W hS)
    rwa [one_mul, neg_sub] at this
  · have hRhoLeTheta : r W ∈ W := by
      by_contra h
      exact hS (Finset.mem_filter.mpr ⟨hr.mem_toFinset.mpr ⟨over_of_subalgebra_subset hW, h⟩, hW⟩)
    exact sub_mem hRhoLeTheta (h2 W hS hW)

theorem mem_integralFamilies_iff {r : ValuationSubring K → K} :
    r ∈ integralFamilySubmodule k K ↔ ∀ W : ValuationSubring K, Over k W → r W ∈ W :=
  Iff.rfl

theorem diagonal_apply2 (f : K) (W : ValuationSubring K) : diagonalEmbedding k K f W = f :=
  rfl

open Classical in
theorem restrictedDiagonal_apply (A : Subalgebra k K) (f : K) (W : ValuationSubring K) :
    restrictedDiagonal A f W = if (A : Set K) ⊆ W then f else 0 :=
  rfl

theorem patchState_mem_rep (hF : ∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite)
    (A : Subalgebra k K) (f : K) : restrictedDiagonal A f ∈ rep k K := by
  refine Set.Finite.subset (hF f) ?_
  rintro W ⟨hW, h⟩
  refine ⟨hW, fun hf => h ?_⟩
  rw [restrictedDiagonal_apply]
  split_ifs
  · exact hf
  · exact zero_mem W

theorem patchState_mem_null_iff (hO : DedekindOverringProperties) {A B : Subalgebra k K} (hc : CoveringAffinePair A B) {f : K}
    (hf : f ∈ A ⊔ B) : restrictedDiagonal A f ∈ null k K ↔ f ∈ A.toSubmodule ⊔ B.toSubmodule := by
  constructor
  · intro h
    obtain ⟨y, hy, z, ⟨g, rfl⟩, hsum⟩ := Submodule.mem_sup.mp h
    have e1 : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → y W + g = f := fun W hAAux4 => by
      have := congrFun hsum W
      rwa [Pi.add_apply, diagonal_apply2, restrictedDiagonal_apply, if_pos hAAux4] at this
    have e2 : ∀ W : ValuationSubring K, ¬ (A : Set K) ⊆ W → y W + g = 0 := fun W hAAux4 => by
      have := congrFun hsum W
      rwa [Pi.add_apply, diagonal_apply2, restrictedDiagonal_apply, if_neg hAAux4] at this
    have hfg : f - g ∈ A := mem_of_support_monomials_mem2 hO hc.1 A le_rfl _ fun W hAAux4 => by
      rw [show f - g = y W by linear_combination -(e1 W hAAux4)]
      exact mem_integralFamilies_iff.mp hy W (over_of_subalgebra_subset hAAux4)
    have hg : g ∈ B := mem_of_support_monomials_mem2 hO hc.2.1 B le_rfl _ fun W hWMem => by
      by_cases hAAux4 : (A : Set K) ⊆ W
      · rw [show g = f - y W by linear_combination e1 W hAAux4]
        exact sub_mem (sup_subset_valuationSubring hAAux4 hWMem hf) (mem_integralFamilies_iff.mp hy W (over_of_subalgebra_subset hAAux4))
      · rw [show g = -y W by linear_combination e2 W hAAux4]
        exact neg_mem (mem_integralFamilies_iff.mp hy W (over_of_subalgebra_subset hWMem))
    exact Submodule.mem_sup.mpr ⟨f - g, hfg, g, hg, sub_add_cancel f g⟩
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    refine Submodule.mem_sup.mpr ⟨restrictedDiagonal A (a + b) - diagonalEmbedding k K b, ?_, diagonalEmbedding k K b, ⟨b, rfl⟩,
      sub_add_cancel _ _⟩
    refine mem_integralFamilies_iff.mpr fun W hW => ?_
    by_cases hAAux4 : (A : Set K) ⊆ W
    · rw [Pi.sub_apply, restrictedDiagonal_apply, if_pos hAAux4, diagonal_apply2, add_sub_cancel_right]
      exact hAAux4 ha
    · have hWMem := (hc.2.2 W hW).resolve_left hAAux4
      rw [Pi.sub_apply, restrictedDiagonal_apply, if_neg hAAux4, diagonal_apply2, zero_sub]
      exact neg_mem (hWMem hb)

theorem nonempty_linearEquiv_nullQuotient (hO : DedekindOverringProperties) (hP : ApproximationConditions)
    (hF : ∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite)
    (A B : Subalgebra k K) (hc : CoveringAffinePair A B) : Nonempty (H A B ≃ₗ[k] nullQuotient k K) := by
  let φ : (A ⊔ B).toSubmodule →ₗ[k] nullQuotient k K :=
    ((null k K).comap (rep k K).subtype).mkQ ∘ₗ
      ((restrictedDiagonal A).codRestrict (rep k K) (patchState_mem_rep hF A)) ∘ₗ (A ⊔ B).toSubmodule.subtype
  have hKer : LinearMap.ker φ =
      (A.toSubmodule ⊔ B.toSubmodule).submoduleOf (A ⊔ B).toSubmodule := by
    ext x
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap]
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, LinearMap.codRestrict_apply]
    exact patchState_mem_null_iff hO hc x.2
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨r, hr⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨f1, h1⟩ := approx hP hc.1 r hr
    have hr' : {W : ValuationSubring K | Over k W ∧ r W - f1 ∉ W}.Finite := by
      refine (Set.Finite.union hr (hF f1)).subset ?_
      rintro W ⟨hW, h⟩
      by_contra h'
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not] at h'
      exact h (sub_mem (h'.1 hW) (h'.2 hW))
    obtain ⟨g, h2⟩ := approx hP hc.2.1 (fun W => r W - f1) hr'
    have hg : g ∈ A ⊔ B := mem_of_support_monomials_mem2 hO hc.1 (A ⊔ B) le_sup_left g fun W hW => by
      have hAAux4 : (A : Set K) ⊆ W := fun x hx => hW (le_sup_left (a := A) (b := B) hx)
      have hWMem : (B : Set K) ⊆ W := fun x hx => hW (le_sup_right (a := A) (b := B) hx)
      rw [show g = (r W - f1) - (r W - f1 - g) by ring]
      exact sub_mem (h1 W hAAux4) (h2 W hWMem)
    refine ⟨⟨-g, neg_mem hg⟩, ?_⟩
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    simp only [Submodule.coe_subtype, Submodule.coe_sub, LinearMap.codRestrict_apply]
    refine Submodule.mem_sup.mpr ⟨restrictedDiagonal A (-g) - r + diagonalEmbedding k K (f1 + g), ?_,
      diagonalEmbedding k K (-(f1 + g)), ⟨_, rfl⟩,
      by rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]⟩
    refine mem_integralFamilies_iff.mpr fun W hW => ?_
    by_cases hAAux4 : (A : Set K) ⊆ W
    · rw [Pi.add_apply, Pi.sub_apply, restrictedDiagonal_apply, if_pos hAAux4, diagonal_apply2,
        show -g - r W + (f1 + g) = -(r W - f1) by ring]
      exact neg_mem (h1 W hAAux4)
    · have hWMem := (hc.2.2 W hW).resolve_left hAAux4
      rw [Pi.add_apply, Pi.sub_apply, restrictedDiagonal_apply, if_neg hAAux4, diagonal_apply2,
        show (0 : K) - r W + (f1 + g) = -(r W - f1 - g) by ring]
      exact neg_mem (h2 W hWMem)
  exact ⟨(Submodule.quotEquivOfEq _ _ hKer.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

end affine_cover_quotient_invariant

theorem affine_cover_quotient_invariant : IndependenceOfLocalApproximation := by
  intro hO hP hPl k K _ _ _ _ hK A B A' B' hc hc'
  have hF := (hPl k K hK).1
  obtain ⟨e⟩ := affine_cover_quotient_invariant.nonempty_linearEquiv_nullQuotient hO hP hF A B hc
  obtain ⟨e'⟩ := affine_cover_quotient_invariant.nonempty_linearEquiv_nullQuotient hO hP hF A' B' hc'
  exact ⟨e.trans e'.symm⟩

end ArithmeticCore.SmoothCurveData
