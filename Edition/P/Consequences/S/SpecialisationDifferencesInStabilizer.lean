/- Reading edition
Uses linear independence, transcendence degree bounds via derivations, and span membership
of logarithmic derivatives to prove that differences of constant specialisations of a
point lie in the stabilizer of a generic point.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.S.SpecialisationAffineCombinations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace DifferencesInStabilizerOfSteps

theorem linearIndependent_of_delta {K : Type} [Field K] {m g : ℕ} {e : Fin m → Fin g → K}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem card_le_of_span {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {a b : ℕ} {v : Fin a → V} (hWitness : LinearIndependent K v) (w : Fin b → V)
    (h : ∀ i, v i ∈ Submodule.span K (Set.range w)) : a ≤ b := by
  classical
  have h1 := linearIndependent_le_span' v hWitness (Set.range w) (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [Cardinal.mk_fin] at h1
  have h2 := Fintype.card_range_le w
  rw [Fintype.card_fin] at h2
  exact (Nat.cast_le.mp h1).trans h2

theorem trdeg_le_of_derivation_embedding {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L] [Algebra E M]
    [Algebra L M] [IsScalarTower E L M] {n : Type} [Finite n] {ξ : n → L}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {g r : ℕ} (W : Derivation E L L →ₗ[L] (Fin g → L))
    (hW : Function.Injective W) (w : Fin r → Fin g → M)
    (hw : ∀ D, (fun a => algebraMap L M (W D a)) ∈ Submodule.span M (Set.range w)) :
    Algebra.trdeg E L ≤ r := by
  classical
  obtain ⟨t, y, hy⟩ := FieldDerivations.exists_finite_transcendence_basis (C := L) hξ
  obtain ⟨b, -⟩ := FieldDerivations.exists_dual_derivation_basis2 (K := L) hy
  obtain ⟨m, e, σ, he, hδ, homogeneous_eq_span_variable_pow⟩ := FieldDerivations.exists_coordinate_basis (LinearMap.range W)
  have htm : t ≤ m := by
    refine card_le_of_span (b.linearIndependent.map' W (LinearMap.ker_eq_bot.mpr hW)) e
      fun i => ?_
    show W (b i) ∈ _
    rw [homogeneous_eq_span_variable_pow _ (LinearMap.mem_range_self W (b i))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hOneLe3 : m ≤ r := by
    refine card_le_of_span (K := M) (v := fun s a => algebraMap L M (e s a))
      (linearIndependent_of_delta (σ := σ) fun s s' => ?_) w fun s => ?_
    · show algebraMap L M (e s (σ s')) = _
      rw [hδ]
      split_ifs <;> simp
    · obtain ⟨D, hD⟩ := he s
      show (fun a => algebraMap L M (e s a)) ∈ _
      rw [← hD]
      exact hw D
  rw [← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast htm.trans hOneLe3

theorem map_mem_span {E K M : Type} [CommRing E] [Field K] [Field M] [Algebra E K] [Algebra E M]
    (f : K →ₐ[E] M) {g n : ℕ} (u : Fin n → Fin g → K) {v : Fin g → K} (hWitness : v ∈ Submodule.span K (Set.range u)) :
    (fun a => f (v a)) ∈ Submodule.span M (Set.range fun t a => f (u t a)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hWitness
  refine (Submodule.mem_span_range_iff_exists_fun M).2 ⟨fun t => f (c t), ?_⟩
  funext a
  simp [Finset.sum_apply, map_sum, map_mul]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem logForm_mem_span_basis (ω : importedLogForms ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) {n : ℕ} {y : Fin n → K} (hy : IsTranscendenceBasis E y)
    (bas : Fin n → Derivation E K K) (transcendence_basis_scaled_coords : ∀ i j, bas i (y j) = if i = j then 1 else 0)
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.value2 a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun t a => j (ω.value2 a o ξ (bas t))) := by
  classical
  let _ : Algebra K M := j.toRingHom.toAlgebra
  have : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have hExp := SpecialisationsClosedUnderSubAdd.derivation_eq_sum_dual_basis (M := M) hy bas transcendence_basis_scaled_coords D
  have hsum : (fun a => ω.value2 a o (fun l => j (ξ l)) D) =
      ∑ t, D (j (y t)) • fun a => algebraMap K M (ω.value2 a o ξ (bas t)) := by
    funext a
    simp only [importedLogForms.value2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ t, D (j (y t)) * algebraMap K M (bas t (ξ l)) := fun l => hExp (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

theorem specialises_map_base_change {ω : importedLogForms ρ} {E K K' : Type} [Field E] [Field K] [Field K'] [Algebra k E] [Algebra k K]
    [Algebra k K'] [Algebra E K] [Algebra E K'] [IsScalarTower k E K'] (G : ω.importedGroupLaw) (hρ : Homogeneous2 ρ)
    {P : G.RationalPoint2 K} {p : G.RationalPoint2 E} (h : P.Specialises2 E p) :
    P.Specialises2 E (G.map hρ (IsScalarTower.toAlgHom k E K') p) := by
  intro q e hq h0
  have hm := G.map_has_coords hρ (IsScalarTower.toAlgHom k E K') (importedLogForms.RationalPoint2.has_rep p)
  obtain ⟨u, -, hrep⟩ := hm.exists_finite_approx_smul (importedLogForms.RationalPoint2.has_rep (G.map hρ
      (IsScalarTower.toAlgHom k E K') p))
  rw [hrep, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K') (p.1.rep l)) q = algebraMap E K' (aeval p.1.rep q) :=
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (Algebra.ofId E K') _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

variable (S : ProductCompatibility) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem logDeriv_mem_span {P : S.G.RationalPoint2 K} {δ : S.G.RationalPoint2 L} (haLe4 : S.UsesStepsOf P δ) {m p : ℕ}
    {e : Fin m → Fin S.ω.g → S.E} {lam : Fin p → Fin S.ω.g → S.E}
    (hN : ∀ v, (∃ D, S.logDerivative D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e))
    (hLamLowerBound : ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)))
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (j : L →ₐ[S.E] M)
    (D : Derivation S.E M M) :
    S.logDerivative D (S.G.map S.homogeneous (j.restrictScalars S.k) δ) ∈
      Submodule.span M (Set.range fun s a => algebraMap S.E M (e s a)) := by
  have hδ : ∀ (D' : Derivation S.E L L) i, ∑ a, lam i a • S.logDerivative D' δ a = 0 := by
    intro D' i
    refine haLe4 (lam i) (fun v hWitness => ?_) D'
    have h1 := (hLamLowerBound S.E v).2 (by simpa using (hN v).1 hWitness)
    simpa only [smul_eq_mul] using h1 i
  have hWitness := (S.derivation_values_span_iff j (fun _ : Unit => δ)
    (fun _ => S.logDerivative D (S.G.map S.homogeneous (j.restrictScalars S.k) δ))).1 ⟨D, fun _ => rfl⟩
  have hv' := Submodule.mem_map_of_mem (f := (LinearMap.proj () : (Unit → Fin S.ω.g → M) →ₗ[M] _)) hWitness
  rw [Submodule.map_span] at hv'
  refine Submodule.span_le.2 ?_ hv'
  rintro _ ⟨_, ⟨D', rfl⟩, rfl⟩
  refine (hLamLowerBound M _).1 fun i => ?_
  have := congrArg j (hδ D' i)
  simpa only [LinearMap.proj_apply, map_sum, map_smul, AlgHom.map_smul_of_tower, map_zero] using this

theorem specialises_sub_const {P : S.G.RationalPoint2 K} {δ : S.G.RationalPoint2 L} (hgen : S.Generates2 P) (haLe4 : S.UsesStepsOf P δ)
    {c c' : S.G.RationalPoint2 S.E} (hc : δ.Specialises2 S.E c) (hc' : δ.Specialises2 S.E c') :
    (P - S.const K c).Specialises2 S.E (P - S.const K c') := by
  classical
  obtain ⟨o, ξ, hξ, hP, hGenAux2⟩ := hgen
  obtain ⟨m, p, e, lam, -, hN, hLamLowerBound⟩ := S.exists_derivation_value_basis P
  obtain ⟨n, y, hy⟩ := FieldDerivations.exists_finite_transcendence_basis (C := K) hGenAux2
  obtain ⟨bas, transcendence_basis_scaled_coords⟩ := FieldDerivations.exists_dual_derivation_basis2 (C := K) (K := K) hy
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E K L
  have hci : S.ω.InChart2 o fun l => i (ξ l) :=
    ⟨hξ.1, by simp [hξ.2.1], fun i' =>
      (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (i.restrictScalars S.k) ξ (S.ρ i')).trans (by rw [hξ.2.2 i', map_zero])⟩
  have hwEq : ∀ s, (fun a => algebraMap S.E M (e s a)) ∈
      Submodule.span M (Set.range fun t a => i (S.ω.value2 a o ξ (bas t))) := by
    intro s
    obtain ⟨D, hD⟩ := (hN (e s)).2 (Submodule.subset_span ⟨s, rfl⟩)
    have hWitness : ∀ a, S.ω.value2 a o ξ D = algebraMap S.E K (e s a) := fun a =>
      (S.G.sum_term_eq_triple_form S.homogeneous a (D.restrictScalars S.k) hP hξ).symm.trans (congrFun hD a)
    have h3 : (fun a => algebraMap S.E M (e s a)) = fun a => i (S.ω.value2 a o ξ D) := by
      funext a
      rw [hWitness a, i.commutes]
    rw [h3]
    simpa only [AlgHom.id_apply] using
      map_mem_span i _ (logForm_mem_span_basis S.ω o ξ hy (fun t => bas t) transcendence_basis_scaled_coords (AlgHom.id S.E K) D)
  have hP4 : P.Specialises2 S.E P := fun _ _ _ h => h
  have S1 := S.G.specialises_sub_map S.homogeneous i j hi hP4 (specialises_map_base_change (K' := K) S.G S.homogeneous hc)
  have WeightedMaximum := S.G.specialises_sub_map S.homogeneous i j hi hP4 (specialises_map_base_change (K' := K) S.G S.homogeneous hc')
  obtain ⟨b, δ', x, hDeltaBound5, hx, hDeltaAux7, hxc, -⟩ := S1.local_model_log_estimate S.homogeneous
  have hAdjoinTop6 : IntermediateField.adjoin S.E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hGenAux2]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin S.E (Set.range x)
    let jInvariantFormula : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    let shearedFiltration : Fin (S.r + 1) → F := fun l => algebraMap S.E F ((-c).1.rep l)
    have hPx : (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) c).Has2
        fun l => (F.val.restrictScalars S.k) (jInvariantFormula l) := hx
    have hsy : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (-c)).Has2
        fun l => (F.val.restrictScalars S.k) (shearedFiltration l) :=
      S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (importedLogForms.RationalPoint2.has_rep (-c))
    obtain ⟨z, hz, -⟩ := S.G.exists_common_sub_coords (F.val.restrictScalars S.k) Subtype.val_injective
      (F.val.restrictScalars S.k) jInvariantFormula shearedFiltration hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨u, -, hSpecialization2⟩ := hz.exists_finite_approx_smul hP
    have ho : u * ((z o : F) : K) = 1 := by
      have := congrFun hSpecialization2 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have huF : u ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun hSpecialization2 l]
    exact mul_mem huF (z l).2
  have hRestriction6 : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤ n := by
    let F := IntermediateField.adjoin S.E (Set.range δ')
    let deltaBase : Fin (S.r + 1) → F := fun l => ⟨δ' l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    have hProductAux13 : IntermediateField.adjoin S.E (Set.range deltaBase) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have hcLarge : S.ω.InChart2 b deltaBase := ⟨hDeltaAux7.1, Subtype.ext hDeltaAux7.2.1, fun i' => Subtype.val_injective
      ((SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (F.val.restrictScalars S.k) deltaBase
          (S.ρ i')).symm.trans (hDeltaAux7.2.2 i'))⟩
    let W := SpecialisationsClosedUnderSubAdd.logFormValueMap (E := S.E) S.ω b deltaBase
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := S.spanning F b deltaBase hcLarge (D.restrictScalars S.k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := Set.range deltaBase)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, hProductAux13 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range deltaBase)))
    obtain ⟨o', ζ, hPowP, hζ⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous δ
    have hComposed : S.ω.InChart2 o' fun l => j (ζ l) :=
      ⟨hPowP.1, by simp [hPowP.2.1], fun i' =>
        (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (j.restrictScalars S.k) ζ (S.ρ i')).trans (by rw [hPowP.2.2 i', map_zero])⟩
    have hMembership6 : ∀ D, (fun a => algebraMap F M (W D a)) ∈
        Submodule.span M (Set.range fun t a => i (S.ω.value2 a o ξ (bas t))) := by
      intro D
      obtain ⟨D₂, hNondeg3⟩ := FieldDerivations.exists_derivation_extension (C := F) (K := M) D
      have hQLower := S.G.map_has_coords S.homogeneous (i.restrictScalars S.k) hP
      have hQBound := S.G.map_has_coords S.homogeneous (j.restrictScalars S.k) hζ
      have thetaLevel : (fun a => algebraMap F M (W D a)) =
          (fun a => S.ω.value2 a o (fun l => i (ξ l)) D₂) - fun a => S.ω.value2 a o' (fun l => j (ζ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (S.G.invariant M _ _ _ _ δ' o o' b hQLower hQBound hDeltaBound5 hci hComposed hDeltaAux7 a
            (D₂.restrictScalars S.k))
        simp only [W, SpecialisationsClosedUnderSubAdd.logFormValueMap, LinearMap.coe_mk, AddHom.coe_mk,
            importedLogForms.value2, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (F.val.restrictScalars S.k) deltaBase _).symm
        · exact (hNondeg3 (deltaBase l)).symm
      rw [thetaLevel]
      refine Submodule.sub_mem _ (logForm_mem_span_basis S.ω o ξ hy (fun t => bas t) transcendence_basis_scaled_coords i D₂) ?_
      have h1 := logDeriv_mem_span S haLe4 hN hLamLowerBound j D₂
      have h2 : S.logDerivative D₂ (S.G.map S.homogeneous (j.restrictScalars S.k) δ) =
          fun a => S.ω.value2 a o' (fun l => j (ζ l)) D₂ :=
        funext fun a => S.G.sum_term_eq_triple_form S.homogeneous a _ hQBound hComposed
      rw [h2] at h1
      exact Submodule.span_le.2 (Set.range_subset_iff.2 hwEq) h1
    exact trdeg_le_of_derivation_embedding hProductAux13 W hW _ hMembership6
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) := by
    rw [hAdjoinTop6, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact hRestriction6
  exact (S1.reverse_of_trdeg_le hDeltaBound5 hx hDeltaAux7.2.1 hxc.2.1 ht).trans WeightedMaximum

end DifferencesInStabilizerOfSteps

theorem specialisation_diff_stabilizer : DifferencesInStabilizerOfSteps := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen haLe4 c hc c' hc'
  rw [ProductCompatibility.mem_stabilizer_iff2]
  intro p hp
  have h2 := S.G.specialises_sub_constant S.homogeneous (DifferencesInStabilizerOfSteps.specialises_sub_const S hgen haLe4 hc hc') (-c)
  have h3 := S.G.specialises_sub_constant S.homogeneous (show P.Specialises2 S.E p from hp) (-(c - c'))
  simp only [ProductCompatibility.const, map_neg, sub_neg_eq_add, sub_add_cancel, S.G.map_toAlgHom_self S.homogeneous] at h2 h3
  show P.Specialises2 S.E (p + (c - c'))
  refine h2.trans ?_
  convert h3 using 2
  rw [map_sub]
  abel_nf

end ArithmeticResults.LogCotangent2
