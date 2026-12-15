/- Reading edition
Realizes uniform residues for coprime moduli on separate coordinates and uses total
variation estimates to construct disjoint stabilizers preserving modular compatibility.
-/

module

public import P.Auxiliary.U.UniformResiduesAndCoordinateStabilizers

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.CoprimeBlockApproximation
open PrimeCoordinates (digitIndex coord2)
open BoxDistributions

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem exists_local_crt_lift (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : SampleDomain → σ → ℤ, Loc F ∧ (pairConsistencyIndicator.map F = Measure.pi fun α => uniformMod (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : SampleDomain, ω (digitIndex (Q b α) (idx (b, α))) = ω' (digitIndex (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let crtEquiv := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let embed5 : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (nondegenerate_coords_of_embedding (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p =>
      hQ _ _) embed5).comp (PrimeCoordinates.uniform_fibers_equiv
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (crtEquiv α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), map_val_eq_uniform hE, fun b α ω ω' h => ?_⟩
  have hValCast : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = crtEquiv α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : SampleDomain, ((((crtEquiv α).symm fun b => coord2 (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      coord2 (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((crtEquiv α).apply_symm_apply fun b => coord2 (Q b α) (idx (b, α)) ω) b
    exact (hValCast _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coord2, h]

theorem local_model_log_estimate {Z : σ → SampleDomain → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : finiteRenamingGroup, ∀ b α, ∀ h : finiteRenamingGroup,
      (∀ ω, (g⁻¹ * h * g : finiteRenamingGroup).1 ω (digitIndex (Q b α) (idx (b, α))) = ω (digitIndex (Q b α) (idx (b, α)))) →
      pairConsistencyIndicator.real {ω | ¬ Z α ω ≡ rename2 h (Z α) ω [ZMOD Q b α]} ≤
        2 * totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α =>
            uniformMod (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := exists_local_crt_lift hQ hc idx
  have hScaled2 : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (PrimeCoordinates.Loc.stack l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := exists_renaming_coupling lF hScaled2
  rw [hF, total_variation_symm] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set badLocus : SampleDomain → Prop := fun ω => rename2 g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with hProb3
  have hLocBad : Loc badLocus := ((lF.rename2 g).pair2 hScaled2).comp fun v => v.1 ≠ v.2
  have hGood : ∀ ω, ¬ badLocus ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ rename2 h (Z α) ω [ZMOD Q b α]} ⊆ {ω | badLocus ω} ∪ {ω | rename2 h badLocus ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hGood ω h₁).symm.trans ((hres b α _ _ ?_).trans (hGood _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have hRenameMeasure : pairConsistencyIndicator.real {ω | rename2 h badLocus ω} =
      pairConsistencyIndicator.real {ω | badLocus ω} := PrimeCoordinates.prob_rename h hLocBad
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hRenameMeasure, two_mul]
  exact add_le_add hg hg

theorem exists_stabilizers_of_uniform_residues {R : GrowthScale} {Z : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.UniformResidues Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjectiveVarieties2, GrowthScale.DisjointCoordinateStabilizers H ∧ ∀ b, ∀ g ∈ H b, ∀ α,
        R.CompatibleOrder (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset CoordSlot := fun b i => Finset.univ.image fun α => digitIndex (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    local_model_log_estimate (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (GrowthScale.IsInverseScaleError.const_mul2 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.CoprimeBlockApproximation
