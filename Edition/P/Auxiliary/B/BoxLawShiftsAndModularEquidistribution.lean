/- Reading edition
Proves stability of approximate box laws under small dependent shifts, reconstructs
variables from quotients and remainders, and relates modular equidistribution to residue
witnesses.
-/

module

public import P.Auxiliary.P.PrimeWindowFilterAndProductPacking
public import P.Auxiliary.M.ModularEquidistributionAndCouplings

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace GrowthScale
open ModularEquidistribution
variable {R : GrowthScale} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem box_indep_add_small_shift {Z : IntegerProcess} {z} {V : τ → IntegerProcess} (h : R.BoxLaw Z z) (l : ∀ β i,
    Loc (V β i)) (hi : R.ApproxIndependent Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.ImportedBelow (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.BoxLaw (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.ApproxIndependent (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨hScaled2, hz, -⟩ := level_iff.1 h
  have stackedLoc := fun i => PrimeCoordinates.Loc.stack fun β => l β i
  refine JointlyUniformIndependent.level_and_indep_of_nearUniform ?_ (fun i =>
      ((hScaled2 i).pair2 (stackedLoc i)).comp fun c => c.1 + f i c.2) l hz
  refine isBigO_of_le2 (IsBigO.add (nearUniformIndep_of_level h hi) (IsBigO.add (const_div_J_small (2 * |C|)) hb))
      (fun _ => total_variation_nonneg _ _) ?_
  filter_upwards [eventually_J_pos] with i hIndexJ
  refine (tv_add_shift_le (hScaled2 i) (stackedLoc i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos hIndexJ, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
theorem box_update_add_small_shift [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} (h : R.JointBoxLaw Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.ImportedBelow (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.JointBoxLaw (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.ApproxEqualJointLaws Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := box_indep_add_small_shift (h.coordinate2 α) (V := Z ∘ e) (fun β i =>
      h.1 _ i) (h.approx_indep_of_other_coords α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.JointBoxLaw (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.close_laws h₃⟩
theorem box_indep_of_quotient_remainder {Z₁ Z₀ : IntegerProcess} {z} {V : τ → IntegerProcess} (l₁ : ∀ i,
    Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.AdmissibleLogWidth z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω =>
        ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((box_estimate_of_components (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (pairConsistencyIndicator.map fun ω β => V β i ω))) :
    R.BoxLaw (constantLift u • Z₁ + Z₀) z ∧ R.ApproxIndependent (constantLift u • Z₁ + Z₀) V := by
  refine JointlyUniformIndependent.level_and_indep_of_nearUniform ?_ (fun i => ((l₁ i).pair2 (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine isBigO_of_le2 (IsBigO.add h (small_of_J_mul_le_exp (hu.mono fun _ h => h.2))) (fun _ => total_variation_nonneg _ _) ?_
  filter_upwards [hu] with i hu
  have := isProbabilityMeasure_quotRemModel (z i) hu.1
  exact (tv_map_fst_le ((l₁ i).pair2 (l₀ i)) (PrimeCoordinates.Loc.stack fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (tvDist_quotRemModel_reconstruct_le _ hu.1))
theorem JointBoxLaw.modular_uniform_below_budget {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) :
    R.UniformResiduesBelowDepth Z fun α => R.budget (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.IsInverseScaleError fun i => totalVariationDistance ((box_estimate_of_components (z α i)).map fun x =>
      x % (Q α i : ℤ)) (uniformMod (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, map_mod_one_eq_uniformMod_one, total_variation_self]
      exact isBigO_zero _ _
    · exact isBigO_of_le2 (small_of_J_mul_le_exp (eventually_J_mul_le_exp (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ =>
        total_variation_nonneg _ _)
        (Eventually.of_forall fun i => tvDist_box_mod_le _ (h1 α i))
  refine isBigO_of_le2 (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => total_variation_nonneg _ _)
    (Eventually.of_forall fun i => ?_)
  exact (tv_mod_le (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((tvDist_pi_box_mod_le_sum _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
theorem UniformResiduesBelowDepth.comp {Z : σ → IntegerProcess} {t} (h : R.UniformResiduesBelowDepth Z t) (l : ∀ α i,
    Loc (Z α i)) (e : τ ↪ σ) : R.UniformResiduesBelowDepth (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have hExtendApply : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have hRangeOrOne : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have hQExtOneLe : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases hRangeOrOne α with ⟨β, rfl⟩ | hα
    · rw [hExtendApply]
      exact h1 β i
    · simp [hα]
  have h' := h Q' hQExtOneLe (fun α => ?_) fun α => ?_
  · refine isBigO_of_le2 h' (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => isProbabilityMeasure_uniformMod (u := Q' α i) (by exact_mod_cast hQExtOneLe α i)
    have hle := tv_map_le ((PrimeCoordinates.Loc.stack fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => uniformMod (Q' α i))
    rw [map_pi_comp_embedding] at hle
    simpa only [Function.comp_def, hExtendApply] using hle
  · rcases hRangeOrOne α with ⟨β, rfl⟩ | hα
    · rw [hExtendApply]
      exact hE β
    · rw [hα]
      exact exponential_bound_const 1
  · rcases hRangeOrOne α with ⟨β, rfl⟩ | hα
    · rw [hExtendApply]
      exact hQ β
    · exact Or.inl hα
theorem exists_common_congruent_coordinate {X Y X₂ Y₂ : IntegerProcess} {x y} (h : R.JointBoxLaw ![X, Y] ![x,
    y]) (h₂ : R.JointBoxLaw ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.CompatibleOrder Q X X₂) :
    ∃ X₃, R.JointBoxLaw ![X₃, Y] ![x, y] ∧ R.JointBoxLaw ![X₃, Y₂] ![x, y] ∧ R.CompatibleOrder Q X X₃ ∧ R.CompatibleOrder Q X₃ X₂ := by
  have hLocX : ∀ i, Loc (X i) := h.1 0
  have hLocY : ∀ i, Loc (Y i) := h.1 1
  have hLocXTwo : ∀ i, Loc (X₂ i) := h₂.1 0
  have hLocFam : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.AdmissibleLogWidth x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := remove_basic_tensor l hx
  have hWLevel := (level_iff.1 hW).1
  have key : ∀ {A B : IntegerProcess}, R.JointBoxLaw ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) pairConsistencyIndicator) →
      R.JointBoxLaw ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : JointlyUniformIndependent R A x fun _ : Unit => B := nearUniformIndep_of_level (hAB.coordinate2 0)
        (hAB.approx_indep_of_other_coords 0 (fun _ => 1) (by simp))
    have hn := small_of_J_mul_le_exp (hQ.mono fun _ h => h.2)
    have h₃ := box_indep_of_quotient_remainder (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (hWLevel i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (isBigO_of_le2 (((level_iff.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => total_variation_nonneg _ _)
        (hQ.mono fun i hQ => tv_div_mod_le (hWLevel i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact pair_level_of_indep h₃.1 (hAB.coordinate2 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have hModEq : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, hLocFam]
  refine ⟨_, c₁, c₂.of_close_laws l₃ (close_laws_of_small_disagreement c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine isBigO_of_le2 hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact ApproxEqualProcesses.refl2 _
  · simp only [CompatibleOrder, hModEq, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact isBigO_of_le2 hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((hModEq i ω).symm.trans hc))

section DecidableSection
variable [DecidableEq σ] [DecidableEq τ]
theorem exists_residue_witness {Z : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i)) (h : R.UniformPrimePowerResidues Z) :
    ∃ E, R.PrimePowerApproximation Z E := by
  choose E hE hRenamed using fun p : ℕ × Nat.Primes =>
    exists_uniform_coupling (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    isBigO_of_le2 (equidist_iff.1 h) (fun _ => prob_nonneg _) (Eventually.of_forall hRenamed)⟩
theorem PrimePowerApproximation.modular_equidistribution {Z : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E)
    (l : ∀ α i, Loc (Z α i)) : R.UniformPrimePowerResidues Z :=
  equidist_iff.2 (isBigO_of_le2 h.2 (fun _ => total_variation_nonneg _ _) (h.1.mono fun p hp => tv_mod_le_prob_ne (fun α => l α p.1) hp))
theorem PrimePowerApproximation.comp {Z : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E) (e :
    τ ↪ σ) : R.PrimePowerApproximation (Z ∘ e) fun p => E p ∘ e :=
  tags_map_surjective h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem PrimePowerApproximation.smul {Z : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E) (l : ∀ α i,
    Loc (Z α i)) (g : ProjectiveVarieties2) :
    R.PrimePowerApproximation (fun α => g • Z α) fun p α => rename2 (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.rename2 (g p.1), isBigO_of_le2 h.2 (fun _ => prob_nonneg _) (h.1.mono fun p hp => ?_)⟩
  exact (PrimeCoordinates.prob_rename (g p.1) ((hp.1.pair2 (PrimeCoordinates.Loc.stack fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
theorem PrimePowerApproximation.of_small_disagreement {Z Z' : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E)
    (e : ∀ α, R.ApproxEqualProcesses (Z α) (Z' α)) : R.PrimePowerApproximation Z' E := by
  refine ⟨h.1, isBigO_of_le2 (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.tendsto_fst_primesFilter))
    (fun _ => prob_nonneg _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases hDataZ : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [hDataZ]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, hDataZ⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
theorem PrimePowerApproximation.shearMatrix {Z : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E)
    {α γ : σ} (hNonzero : α ≠ γ) {β χ : IntegerSequence} (hβ : R.ExpBounded β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.PrimePowerApproximation (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := tags_map_surjective h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => rowOp α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((eventually_isUnit_mod hβ h0).mono fun p hp => rowOp_surjective hNonzero hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [rowOp, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [rowOp]
  · simp [rowOp, hδ]
end DecidableSection

theorem JointBoxLaw.prime_power_equidistribution {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} (h : R.JointBoxLaw Z z) :
    R.UniformPrimePowerResidues Z := by
  have hn := (h.2.2.add (const_div_J_small (Fintype.card σ * 2))).comp_tendsto R.tendsto_fst_primesFilter
  refine equidist_iff.2 (isBigO_of_le2 hn (fun _ => total_variation_nonneg _ _) ?_)
  filter_upwards [eventually_J_mul_pow_le_exp, R.tendsto_fst_primesFilter.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.tendsto_fst_primesFilter.eventually eventually_J_pos] with p hp hz hIndexJ
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (tv_mod_le (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((tvDist_pi_box_mod_le_sum _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (tvDist_box_mod_le _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) hIndexJ]
  linarith [Real.exp_le_exp.2 (hz α)]
theorem UniformPrimePowerResidues.comp {Z : σ → IntegerProcess} (h : R.UniformPrimePowerResidues Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.UniformPrimePowerResidues (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := exists_residue_witness l h
  exact (hE.comp e).modular_equidistribution fun β => l (e β)
theorem UniformPrimePowerResidues.of_close_laws {Z Z' : σ → IntegerProcess} (h : R.UniformPrimePowerResidues Z)
    (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.ApproxEqualJointLaws Z Z') : R.UniformPrimePowerResidues Z' := by
  refine equidist_iff.2 (isBigO_of_le2 ((IsBigO.comp_tendsto hl.symm R.tendsto_fst_primesFilter).add (equidist_iff.1 h))
    (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := tv_mod_le (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (pairConsistencyIndicator.map fun ω α => Z α p.1 ω)
  rwa [map_map_loc (PrimeCoordinates.Loc.stack fun α => l α p.1)] at this
theorem UniformPrimePowerResidues.shearMatrix [DecidableEq σ] {Z : σ → IntegerProcess} (h :
    R.UniformPrimePowerResidues Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (hNonzero : α ≠ γ) {β χ : IntegerSequence} (hβ : R.ExpBounded β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.UniformPrimePowerResidues (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := exists_residue_witness l h
  refine (hE.shearMatrix hNonzero hβ h0).modular_equidistribution fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).pair2 (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end GrowthScale

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
