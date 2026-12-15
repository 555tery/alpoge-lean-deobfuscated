/- Reading edition
Shows that injective renaming of Witt coordinates preserves weight bounds and commutes
with differential operators and Frobenius lifts, then establishes compatibility with
relation spaces.
-/

import P.ExplicitBounds.W.WittWeightsAndTruncatedTaylorOperators

open scoped BigOperators
noncomputable section

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def renameWittCoord {σ ι : Type} (n : ℕ) (e : σ → ι) (v : CoordIndex fun _ : σ => n) : CoordIndex fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

private theorem rename_witt_coord_injective {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (renameWittCoord n e) := fun v w h => by
  have h₁ := congrArg (fun u : CoordIndex fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : CoordIndex fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem index_weight_map_domain (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : WittMultiIndex fun _ : σ => n) : indexWeight p ω (Finsupp.mapDomain (renameWittCoord n e) a) = indexWeight p (ω ∘ e) a := by
  simp only [indexWeight, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index
    (h := fun (i : CoordIndex fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * coordWeight p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem exists_support_of_mem_rename {R : Type} [CommRing R] {σ ι : Type} {n : ℕ}
    {e : σ → ι} (he : Function.Injective e) {A : MvPolynomial (CoordIndex fun _ : σ => n) R}
    {b : WittMultiIndex fun _ : ι => n} (hb : b ∈ (rename (renameWittCoord n e) A).support) :
    ∃ a ∈ A.support, b = Finsupp.mapDomain (renameWittCoord n e) a := by
  classical
  rw [support_rename_of_injective (rename_witt_coord_injective he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem rename_mem_weightAtMost2 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : Construction6.TruncWittPoly K n σ} (hA : A ∈ weightAtMost p _ K (ω ∘ e) γ) : rename (renameWittCoord n e) A ∈ weightAtMost
        p _ K ω γ := by
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_support_of_mem_rename he hb
  rw [index_weight_map_domain]
  exact mem_weightAtMost_iff.1 hA a ha

private theorem rename_mem_weight_at_least {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : Construction6.TruncWittPoly K n σ} (hA : A ∈ weightAtLeast p _ K (ω ∘ e) γ) : rename (renameWittCoord n e) A ∈ weightAtLeast
        p _ K ω γ := by
  refine mem_weightedDegGeOne.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_support_of_mem_rename he hb
  rw [index_weight_map_domain]
  exact mem_weightedDegGeOne.1 hA a ha

omit [Fact p.Prime] in
private theorem rename_witt_variables_coeff {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (renameWittCoord n e) ((wittVariables p (fun _ : σ => n) R s).coeff j) =
      (wittVariables p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
private theorem map_witt_variables_coeff {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ)
    (j : ℕ) : MvPolynomial.map g ((wittVariables p (fun _ : σ => n) R s).coeff j) =
      (wittVariables p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem witt_reindex_eq_rename (e : σ → ι) : Construction6.renameWittVariables p K n e = rename (renameWittCoord n e) := by
  refine algHom_ext fun v => ?_
  have hIndexLtN : v.1.2 < n := v.2
  simp only [Construction6.renameWittVariables, ev, aeval_X, rename_X, wittVariables, WittVector.coeff_mk, hIndexLtN, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem ev_rename_fst {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : CoordinateFamily p ι S)
    (A : Construction6.TruncWittPoly K n σ) : ev K _ x (rename (renameWittCoord n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

private theorem rename_witt_variables_eval {κ : Type} (e : σ → ι) (r : CoordinateFamily p κ (Construction6.TruncWittPoly K n σ)) (F :
    Construction6.TruncWittPoly K n κ) :
    Construction6.renameWittVariables p K n e (ev K _ r F) =
      ev K _ (fun i => WittVector.map (Construction6.renameWittVariables p K n e).toRingHom (r i)) F := by
  have key : (Construction6.renameWittVariables p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i =>
        WittVector.map (Construction6.renameWittVariables p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

private def renameBothWittFactors (e : σ → ι) :
    CoordPolynomial (Construction6.TruncWittPoly K n σ)
        (fun _ : σ => n) →+* CoordPolynomial (Construction6.TruncWittPoly K n ι) (fun _ : ι => n) :=
  (rename (R := Construction6.TruncWittPoly K n ι) (renameWittCoord n e)).toRingHom.comp
    (MvPolynomial.map (rename (R := K) (renameWittCoord n e)).toRingHom)

private theorem witt_addition_pullback_rename (e : σ → ι) (A : Construction6.TruncWittPoly K n σ) :
    wittAdditionPullback p _ K (rename (renameWittCoord n e) A) = renameBothWittFactors K e (wittAdditionPullback p _ K A) := by
  have h₁ (s : σ) : WittVector.map (renameBothWittFactors K e)
      (CoordinateFamily.map (C : Construction6.TruncWittPoly K n σ →+* CoordPolynomial (Construction6.TruncWittPoly K n σ)
          (fun _ : σ => n)) (wittVariables p (fun _ : σ => n) K) s) =
      CoordinateFamily.map (C : Construction6.TruncWittPoly K n ι →+* CoordPolynomial (Construction6.TruncWittPoly K n ι)
          (fun _ : ι => n)) (wittVariables p (fun _ : ι => n) K)
        (e s) := by
    ext j
    simp only [CoordinateFamily.map, WittVector.map_coeff, renameBothWittFactors, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_C, rename_C, rename_witt_variables_coeff]
  have h₂ (s : σ) : WittVector.map (renameBothWittFactors K e) (wittVariables p
      (fun _ : σ => n) (Construction6.TruncWittPoly K n σ) s) =
      wittVariables p (fun _ : ι => n) (Construction6.TruncWittPoly K n ι) (e s) := by
    ext j
    simp only [WittVector.map_coeff, renameBothWittFactors, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [map_witt_variables_coeff, rename_witt_variables_coeff]
  have key : (wittAdditionPullback p (fun _ : ι => n) K).toRingHom.comp (rename (renameWittCoord n e)).toRingHom =
      (renameBothWittFactors K e).comp (wittAdditionPullback p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [renameBothWittFactors, wittAdditionPullback, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, wittAdditionPullback, ev,
        aeval_X]
      rw [← WittVector.map_coeff (renameBothWittFactors K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem witt_reindex_derivative {e : σ → ι} (he : Function.Injective e) (I : WittMultiIndex fun _ : σ => n)
    (A : Construction6.TruncWittPoly K n σ) :
    Construction6.renameWittVariables p K n e (D p K I A) = D p K (Finsupp.mapDomain (renameWittCoord n e) I)
        (Construction6.renameWittVariables p K n e A) := by
  rw [witt_reindex_eq_rename]
  change rename (renameWittCoord n e) ((wittAdditionPullback p _ K A).coeff I) = (wittAdditionPullback p _ K
      (rename (renameWittCoord n e) A)).coeff _
  rw [witt_addition_pullback_rename]
  simp only [renameBothWittFactors, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (rename_witt_coord_injective he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem witt_reindex_frobenius_lift (e : σ → ι) (h : MvPolynomial σ K) :
    Construction6.renameWittVariables p K n e (wittFrobeniusSubstitution p _ K h) = wittFrobeniusSubstitution p _ K (rename e h) := by
  rw [witt_reindex_eq_rename]
  have key : (rename (renameWittCoord n e)).comp (wittFrobeniusSubstitution p (fun _ : σ => n) K) =
      (wittFrobeniusSubstitution p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, rename_X, map_pow, rename_witt_variables_coeff]
  exact DFunLike.congr_fun key h

private theorem map_relation_space_le {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : CoordinateFamily p κ
    (Construction6.TruncWittPoly K n σ))
    (r' : CoordinateFamily p κ' (Construction6.TruncWittPoly K n ι)) (k : ℕ) (hOneLeE4 : Function.Injective e')
    (hr : ∀ i, Construction6.coeffsAgreeBelow n (WittVector.map (Construction6.renameWittVariables p K n e).toRingHom (r i)) (r'
        (e' i))) :
    (ArithmeticCore.relationSpace p K n k r).map (Construction6.renameWittVariables p K n e).toLinearMap ≤ ArithmeticCore.relationSpace p
        K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  obtain ⟨hF₁, hF₂⟩ := Submodule.mem_inf.1 hF
  refine ⟨rename (renameWittCoord n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact rename_mem_weight_at_least p K hOneLeE4 1 1 (by rwa [Pi.one_comp])
  · exact rename_mem_weightAtMost2 p K hOneLeE4 1 k (by rwa [Pi.one_comp])
  · simp only [AlgHom.toLinearMap_apply]
    rw [ev_rename_fst, rename_witt_variables_eval]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

theorem witt_reindex_properties (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    Construction6.renameCompatibility p K n := by
  intro σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (renameWittCoord n e) I, ?_, witt_reindex_derivative p K he I⟩,
    fun S _ _ x A => by rw [witt_reindex_eq_rename]; exact ev_rename_fst p K e x A, witt_reindex_frobenius_lift p K e,
    fun e' r r' k hOneLeE4 hr => map_relation_space_le p K e e' r r' k hOneLeE4 hr⟩
  · rw [witt_reindex_eq_rename]
    exact rename_mem_weightAtMost2 p K he τ γ hA
  · rw [index_weight_map_domain, Pi.one_comp]

end ArithBounds.WittRegularity
