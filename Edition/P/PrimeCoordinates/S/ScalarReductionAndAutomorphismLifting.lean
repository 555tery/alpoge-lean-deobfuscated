/- Reading edition
Extends coefficient reduction to linear endomorphisms and automorphisms, then lifts
automorphisms with prescribed basis images when kernel elements are divisible by a fixed
nilpotent.
-/

module

public import Mathlib

@[expose] public section

open Filter Finsupp
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.CoordinateLinearActions

section Reduction
variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def mapFinsuppCoefficients (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero
def reduceEnd (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => mapFinsuppCoefficients φ (f (single l 1))

theorem frobeniusLift_add (a b : ℕ →₀ R) : mapFinsuppCoefficients φ (a + b) = mapFinsuppCoefficients φ a +
    mapFinsuppCoefficients φ b := by ext; simp [mapFinsuppCoefficients]
theorem frobeniusLift_smul (c : R) (a : ℕ →₀ R) : mapFinsuppCoefficients φ (c • a) =
    φ c • mapFinsuppCoefficients φ a := by ext; simp [mapFinsuppCoefficients]
theorem frobeniusLift_single (l : ℕ) (c : R) : mapFinsuppCoefficients φ (single l c) = single l (φ c) := mapRange_single
theorem reduceEnd_basis (f : Module.End R (ℕ →₀ R)) (l : ℕ) : reduceEnd φ f (single l 1) = mapFinsuppCoefficients φ (f (single l 1)) := by
  simp [reduceEnd]
theorem reduceEnd_frobeniusLift (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) : reduceEnd φ f (mapFinsuppCoefficients φ a) =
    mapFinsuppCoefficients φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [mapFinsuppCoefficients]
  | add a b ha hb => rw [frobeniusLift_add, map_add, ha, hb, map_add, frobeniusLift_add]
  | single l c =>
    rw [frobeniusLift_single, ← smul_single_one, map_smul, reduceEnd_basis, ← smul_single_one l c, map_smul, frobeniusLift_smul]
theorem reduceEnd_one : reduceEnd φ 1 = 1 := by
  ext l : 2
  simp [reduceEnd_basis, frobeniusLift_single]
theorem reduceEnd_mul (f f' : Module.End R (ℕ →₀ R)) : reduceEnd φ (f * f') = reduceEnd φ f * reduceEnd φ f' := by
  ext l : 2
  simp [reduceEnd_basis, reduceEnd_frobeniusLift]
theorem reduceEnd_comp_eq_id {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    reduceEnd φ f ∘ₗ reduceEnd φ f' = LinearMap.id :=
  (reduceEnd_mul φ f f').symm.trans ((congrArg (reduceEnd φ) h).trans (reduceEnd_one φ))
def reduceEquiv (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (reduceEnd φ g.toLinearMap) (reduceEnd φ g.symm.toLinearMap)
    (reduceEnd_comp_eq_id φ g.comp_symm) (reduceEnd_comp_eq_id φ g.symm_comp)
theorem reduceEquiv_apply (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) : reduceEquiv φ g a = reduceEnd φ g.toLinearMap a := rfl

structure NilpotentSectionData where
  sec : K → R
  sec_zero : sec 0 = 0
  sec_one : sec 1 = 1
  baseChange5 : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : NilpotentSectionData φ)
def NilpotentSectionData.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.sec_zero
theorem NilpotentSectionData.frobeniusLift_lift (a : ℕ →₀ K) : mapFinsuppCoefficients φ (T.lift a) =
    a := by ext; simp [mapFinsuppCoefficients, NilpotentSectionData.lift, T.baseChange5]
theorem NilpotentSectionData.lift_basis (l : ℕ) : T.lift (single l 1) = single l 1 := by simp [NilpotentSectionData.lift, T.sec_one]
theorem NilpotentSectionData.support_lift_subset (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support := support_mapRange

theorem NilpotentSectionData.exists_finite_approx_smul {a : ℕ →₀ R} (h : mapFinsuppCoefficients φ a = 0) : ∃ b, a = T.π • b := by
  have dvd : ∀ l, ∃ c, a l = T.π * c := fun l => T.dvd _ (by simpa [mapFinsuppCoefficients] using DFunLike.congr_fun h l)
  choose c hc using dvd
  classical
  refine ⟨onFinset a.support (fun l => if l ∈ a.support then c l else 0) fun l hl => by_contra fun h =>
    hl (ite_eq_right h), Finsupp.ext fun l => ?_⟩
  rw [Finsupp.smul_apply, onFinset_apply]
  split_ifs with hl
  · exact hc l
  · rw [smul_zero, notMem_support_iff.1 hl]

include T in
theorem NilpotentSectionData.isUnit_of_reduceEnd_eq_one {f : Module.End R (ℕ →₀ R)} (h : reduceEnd φ f = 1) : IsUnit f := by
  have step : ∀ a, ∃ b, (f - 1) a = T.π • b := fun a => T.exists_finite_approx_smul <| by
    have := reduceEnd_frobeniusLift φ f a
    rw [h] at this
    ext l
    simpa [mapFinsuppCoefficients, sub_eq_zero] using (DFunLike.congr_fun this l).symm
  have pow : ∀ k a, ∃ b, ((f - 1) ^ k) a = T.π ^ k • b := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := step b
      exact ⟨c, by rw [pow_succ', Module.End.mul_apply, hb, map_smul, hc, smul_smul, pow_succ]⟩
  obtain ⟨k, hk⟩ := T.nil
  have nil : IsNilpotent (f - 1) := ⟨k, LinearMap.ext fun a => by
    obtain ⟨b, hb⟩ := pow k a
    rw [hb, hk, zero_smul, LinearMap.zero_apply]⟩
  simpa using nil.isUnit_add_one

include T in
theorem NilpotentSectionData.exists_differential_equiv_rat (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ →
    ℕ →₀ R) (hWitness : ∀ l, mapFinsuppCoefficients φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), reduceEquiv φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let f : Module.End R (ℕ →₀ R) := linearCombination R v
  let f' : Module.End R (ℕ →₀ R) := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hf : reduceEnd φ f = h.toLinearMap := by
    ext l : 2
    simp [reduceEnd_basis, f, hWitness]
  have hf' : reduceEnd φ f' = h.symm.toLinearMap := by
    ext l : 2
    simp [reduceEnd_basis, f', T.frobeniusLift_lift]
  have right : IsUnit (f * f') := T.isUnit_of_reduceEnd_eq_one (by rw [reduceEnd_mul, hf, hf']; ext; simp)
  have left : IsUnit (f' * f) := T.isUnit_of_reduceEnd_eq_one (by rw [reduceEnd_mul, hf, hf']; ext; simp)
  rw [Module.End.isUnit_iff] at right left
  have bij : Function.Bijective f := ⟨.of_comp (f := f') left.1, .of_comp (g := f') right.2⟩
  refine ⟨LinearEquiv.ofBijective f bij, LinearEquiv.toLinearMap_injective hf, fun l => by simp [f]⟩
end Reduction

theorem exists_finitary_equiv_of_independent {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K) (h : LinearIndependent K a)
    (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K), (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧
      ∀ l, g (single (i l) 1) = a l := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∀ l, (a l).support ⊆ s ∧ i l ∈ s := by
    cases nonempty_fintype σ
    refine ⟨Finset.univ.biUnion fun l => insert (i l) (a l).support, fun l => ⟨fun k hk => ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_of_mem hk⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_self _ _⟩
  let V := supported K K (s : Set ℕ)
  let C := supported K K (s : Set ℕ)ᶜ
  have compl : IsCompl V C := ⟨disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← supported_union, Set.union_compl_self, supported_univ]⟩
  let v : σ → V := fun l => ⟨single (i l) 1, single_mem_supported K 1 (hs l).2⟩
  let w : σ → V := fun l => ⟨a l, (hs l).1⟩
  have hWitness : LinearIndependent K v :=
    .of_comp V.subtype ((linearIndependent_single_one K ℕ).comp i i.injective)
  have hw : LinearIndependent K w := .of_comp V.subtype h
  have : FiniteDimensional K (Submodule.span K (Set.range v)) := .span_of_finite _ (Set.finite_range v)
  obtain ⟨g₀, hg₀⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span hWitness).equiv (Module.Basis.span hw) (Equiv.refl σ))
  have move : ∀ l, g₀ (v l) = w l := fun l => by
    have := hg₀ (Module.Basis.span hWitness l)
    rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at this
    exact this.symm
  let E := V.prodEquivOfIsCompl C compl
  refine ⟨E.symm ≪≫ₗ g₀.prodCongr (.refl K C) ≪≫ₗ E, ?_, fun l => ?_⟩
  · filter_upwards [s.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
    have := Submodule.prodEquivOfIsCompl_symm_apply_right V C compl ⟨single n 1, single_mem_supported K 1 hn⟩
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp
  · have := Submodule.prodEquivOfIsCompl_symm_apply_left V C compl (v l)
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp [move, w]

end AuxiliaryTheory.PrimeCoordinates.CoordinateLinearActions
