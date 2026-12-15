/- Reading edition
Constructs joint uniform residues from distinct coordinates and coprime moduli, then
bounds congruence failures under conjugated coordinate stabilizers by the distribution
error.
-/

module

public import P.Auxiliary.B.BoxLawShiftsAndModularEquidistribution

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxDistributions
open PrimeCoordinates (digitIndex coord2)

theorem nondegenerate_coords_of_embedding {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)] (hq : ∀ p, 2 ≤ q p)
    (idx : π ↪ ℕ) : Uniform2 fun ω p => coord2 (q p) (idx p) ω := by
  have h₁ : ∀ p, Uniform2 (coord2 (q p) (idx p)) := fun p =>
    (PrimeCoordinates.nondegenerate_family_iff.1 (PrimeCoordinates.nondegenerate_coord_family (hq p) (σ :=
        Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine PrimeCoordinates.nondegenerate_family_iff.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj : Function.Injective fun p => digitIndex (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind : iIndepFun (fun (n : CoordSlot) (ω : SampleDomain) => ω n) pairConsistencyIndicator :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a : ℕ) : ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [prob, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg pairConsistencyIndicator ?_) h)
  ext ω
  simp [coord2]

theorem map_val_eq_uniform {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : SampleDomain → ∀ α, ZMod (q α)} (h : Uniform2 E) :
    pairConsistencyIndicator.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => uniformMod (q α) := by
  have := fun α => isProbabilityMeasure_uniformMod (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurable_of_local l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, uniformOn_real_singleton (Set.finite_Ico _ _), hc]
  by_cases hBounds2 : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hBounds2 α).1 (hBounds2 α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [hBounds2]
  · obtain ⟨α, hα⟩ := not_forall.1 hBounds2
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (matrixBlock : σ → ι) (c : κ → ι) {Q : κ → ℕ}

theorem exists_local_crt_lift (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : SampleDomain → σ → ℤ, Loc F ∧ (pairConsistencyIndicator.map F = Measure.pi fun α =>
        uniformMod (∏ b with c b = matrixBlock α, Q b : ℕ)) ∧
      ∀ b α, matrixBlock α = c b → ∀ ω ω' : SampleDomain, ω (digitIndex (Q b) (idx (b, α))) = ω' (digitIndex (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = matrixBlock α, Q b = ∏ b : {b // c b = matrixBlock α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = matrixBlock α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let crtEquiv := fun α => ZMod.prodEquivPi (fun b : {b // c b = matrixBlock α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let indexEmb : (Σ α, {b // c b = matrixBlock α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (nondegenerate_coords_of_embedding (fun p : Σ α, {b // c b = matrixBlock α} => Q p.2) (fun p =>
      hQ _) indexEmb).comp (PrimeCoordinates.uniform_fibers_equiv
    ((Equiv.piCurry fun α (b : {b // c b = matrixBlock α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (crtEquiv α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), map_val_eq_uniform hE, fun b α hb ω ω' h => ?_⟩
  have hValCast : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = crtEquiv α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = matrixBlock α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : SampleDomain, ((((crtEquiv α).symm fun b => coord2 (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      coord2 (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((crtEquiv α).apply_symm_apply fun b => coord2 (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (hValCast _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coord2, h]

theorem local_model_log_estimate {Z : σ → SampleDomain → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : finiteRenamingGroup, ∀ b α, matrixBlock α = c b → ∀ h : finiteRenamingGroup,
      (∀ ω, (g⁻¹ * h * g : finiteRenamingGroup).1 ω (digitIndex (Q b) (idx (b, α))) = ω (digitIndex (Q b) (idx (b, α)))) →
      pairConsistencyIndicator.real {ω | ¬ Z α ω ≡ rename2 h (Z α) ω [ZMOD Q b]} ≤
        2 * totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (∏ b with c b = matrixBlock α, Q b : ℕ))
          (Measure.pi fun α => uniformMod (∏ b with c b = matrixBlock α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := exists_local_crt_lift matrixBlock c hQ hc idx
  have hLocMod : Loc fun ω α => Z α ω % (∏ b with c b = matrixBlock α, Q b : ℕ) :=
    (PrimeCoordinates.Loc.stack l).comp fun x α => x α % (∏ b with c b = matrixBlock α, Q b : ℕ)
  obtain ⟨g, hg⟩ := exists_renaming_coupling lF hLocMod
  rw [hF, total_variation_symm] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set badLocus : SampleDomain → Prop := fun ω => rename2 g F ω ≠ fun α => Z α ω % (∏ b with c b = matrixBlock α, Q b : ℕ) with hProb3
  have hLocBad : Loc badLocus := ((lF.rename2 g).pair2 hLocMod).comp fun v => v.1 ≠ v.2
  have hModEq : ∀ ω, ¬ badLocus ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ rename2 h (Z α) ω [ZMOD Q b]} ⊆ {ω | badLocus ω} ∪ {ω | rename2 h badLocus ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hModEq ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (hModEq _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have hRenameMeasure : pairConsistencyIndicator.real {ω | rename2 h badLocus ω} =
      pairConsistencyIndicator.real {ω | badLocus ω} := PrimeCoordinates.prob_rename h hLocBad
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hRenameMeasure, two_mul]
  exact add_le_add hg hg

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxDistributions
