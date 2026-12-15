/- Reading edition
Identifies Witt pullback with coordinate renaming and proves compatibility with weight
bounds, evaluation, addition, derivatives, Frobenius lifts and relation spaces.
-/

module
public import P.Arithmetic.Q.QuantitativeWittRelationInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

def coordMap6 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : CoordIndex fun _ : σ => n) : CoordIndex fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem coordMap_injective2 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (coordMap6 n e) := by
  intro v w h
  have h₁ := congrArg (fun u : CoordIndex fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : CoordIndex fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem indexWeight_mapDomain2 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ) (a : WittMultiIndex fun _ : σ => n) :
    indexWeight p ω (Finsupp.mapDomain (coordMap6 n e) a) = indexWeight p (ω ∘ e) a := by
  simp only [indexWeight, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : CoordIndex fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * coordWeight p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem exists_of_mem_support_rename {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (CoordIndex fun _ : σ => n) R} {b : WittMultiIndex fun _ : ι => n}
    (hb : b ∈ (rename (coordMap6 n e) A).support) : ∃ a ∈ A.support, b = Finsupp.mapDomain (coordMap6 n e) a := by
  classical
  rw [support_rename_of_injective (coordMap_injective2 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem rename_mem_weightAtMost2 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : JetCoeffIndex K n σ}
    (hA : A ∈ weightAtMost p _ K (ω ∘ e) γ) : rename (coordMap6 n e) A ∈ weightAtMost p _ K ω γ := by
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_support_rename he hb
  rw [indexWeight_mapDomain2]
  exact mem_weightAtMost_iff.1 hA a ha

theorem rename_mem_weightAtLeast {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : JetCoeffIndex K n σ}
    (hA : A ∈ weightAtLeast p _ K (ω ∘ e) γ) : rename (coordMap6 n e) A ∈ weightAtLeast p _ K ω γ := by
  refine mem_weightedDegGeOne.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_support_rename he hb
  rw [indexWeight_mapDomain2]
  exact mem_weightedDegGeOne.1 hA a ha

omit [Fact p.Prime] in
theorem rename_coeff_wittVariables {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (coordMap6 n e) ((wittVariables p (fun _ : σ => n) R s).coeff j) = (wittVariables p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem map_coeff_wittVariables {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((wittVariables p (fun _ : σ => n) R s).coeff j) = (wittVariables p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem pull_eq_rename (e : σ → ι) : pull p K n e = rename (coordMap6 n e) := by
  refine algHom_ext fun v => ?_
  have hIdxLt : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [wittVariables, WittVector.coeff_mk, hIdxLt, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem ev_rename_fst {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : CoordinateFamily p ι S) (A : JetCoeffIndex K n σ) :
    ev K _ x (rename (coordMap6 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem pull_ev {κ : Type} (e : σ → ι) (r : CoordinateFamily p κ (JetCoeffIndex K n σ)) (F : JetCoeffIndex K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i => WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def renameCoeffs (e : σ → ι) : CoordPolynomial (JetCoeffIndex K n σ) (fun _ : σ => n) →+* CoordPolynomial (JetCoeffIndex K n ι) (fun _ : ι => n) :=
  (rename (R := JetCoeffIndex K n ι) (coordMap6 n e)).toRingHom.comp (MvPolynomial.map (rename (R := K) (coordMap6 n e)).toRingHom)

theorem additionPullback_rename (e : σ → ι) (A : JetCoeffIndex K n σ) :
    wittAdditionPullback p _ K (rename (coordMap6 n e) A) = renameCoeffs K e (wittAdditionPullback p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (renameCoeffs K e) (CoordinateFamily.map (C : JetCoeffIndex K n σ →+* CoordPolynomial (JetCoeffIndex K n σ) (fun _ : σ => n))
      (wittVariables p (fun _ : σ => n) K) s) = CoordinateFamily.map (C : JetCoeffIndex K n ι →+* CoordPolynomial (JetCoeffIndex K n ι) (fun _ : ι => n))
      (wittVariables p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [CoordinateFamily.map, WittVector.map_coeff, renameCoeffs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, rename_coeff_wittVariables]
  have h₂ : ∀ s : σ, WittVector.map (renameCoeffs K e) (wittVariables p (fun _ : σ => n) (JetCoeffIndex K n σ) s) =
      wittVariables p (fun _ : ι => n) (JetCoeffIndex K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, renameCoeffs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_coeff_wittVariables, rename_coeff_wittVariables]
  have key : (wittAdditionPullback p (fun _ : ι => n) K).toRingHom.comp (rename (coordMap6 n e)).toRingHom =
      (renameCoeffs K e).comp (wittAdditionPullback p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [renameCoeffs, wittAdditionPullback, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, wittAdditionPullback, ev, aeval_X]
      rw [← WittVector.map_coeff (renameCoeffs K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem pull_derivative {e : σ → ι} (he : Function.Injective e) (I : WittMultiIndex fun _ : σ => n) (A : JetCoeffIndex K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (coordMap6 n e) I) (pull p K n e A) := by
  rw [pull_eq_rename]
  show rename (coordMap6 n e) ((wittAdditionPullback p _ K A).coeff I) = (wittAdditionPullback p _ K (rename (coordMap6 n e) A)).coeff _
  rw [additionPullback_rename]
  simp only [renameCoeffs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (coordMap_injective2 he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem pull_frobeniusLift [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (wittFrobeniusSubstitution p _ K h) = wittFrobeniusSubstitution p _ K (rename e h) := by
  rw [pull_eq_rename]
  have key : (rename (coordMap6 n e)).comp (wittFrobeniusSubstitution p (fun _ : σ => n) K) = (wittFrobeniusSubstitution p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, rename_X, map_pow, rename_coeff_wittVariables]
  exact DFunLike.congr_fun key h

theorem map_relationSpace_le {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : CoordinateFamily p κ (JetCoeffIndex K n σ))
    (r' : CoordinateFamily p κ' (JetCoeffIndex K n ι)) (k : ℕ) (hOneLeE4 : Function.Injective e')
    (hr : ∀ i, ArithmeticCore.UniformSelection.Core.WittCoeffAgreement n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (ArithmeticCore.relationSpace p K n k r).map (pull p K n e).toLinearMap ≤ ArithmeticCore.relationSpace p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (coordMap6 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact rename_mem_weightAtLeast p K hOneLeE4 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact rename_mem_weightAtMost2 p K hOneLeE4 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [ev_rename_fst, pull_ev]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end ArithmeticCore.UniformSelection.IsSplitGadget

theorem ArithmeticCore.UniformSelection.IsSplitGadget.split_gadget_property_all_levels : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    ArithmeticCore.UniformSelection.SplitGadget.HasInjectivePullbackProperties p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (coordMap6 n e) I, ?_, fun A => pull_derivative p K he I A⟩,
    fun S _ _ x A => by rw [pull_eq_rename]; exact ev_rename_fst p K e x A, fun h => pull_frobeniusLift p K e h,
    fun e' r r' k hOneLeE4 hr => map_relationSpace_le p K e e' r r' k hOneLeE4 hr⟩
  · rw [pull_eq_rename]
    exact rename_mem_weightAtMost2 p K he τ γ hA
  · rw [indexWeight_mapDomain2, Pi.one_comp]
