/- Reading edition
Constructs independent uniform box noise on fresh coordinates and shows adding it to
bounded perturbations preserves the box law up to an error 2N/exp(w) plus the tail
probability.
-/

import P.ExplicitBounds.I.IntegerRandomFamilyApproximations
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxes
import P.PrimeCoordinates.R.RenamingOrbitsAndStabilizerProjections
import P.PrimeCoordinates.U.UniformCoordinatesAndIndependentLaws

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

def ExistsFreshBoxNoise : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset CoordSlot) (w : τ → ℝ),
  ∃ (V : τ → IntRandomVariable) (I' : Finset CoordSlot), Disjoint I I' ∧ SupportedProductUniform V w I'

def BoxLawAddNoise : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → IntRandomVariable)
  (z : σ → ℝ) (π π' : ℝ) (V Y : τ → IntRandomVariable) (w N : τ → ℝ) (I I' : Finset CoordSlot),
  SupportedProductUniform V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set CoordSlot)) →
  (∀ α, DependsOn (Z α) (I : Set CoordSlot)) → ApproxProductUniform Z z π → (∀ β, 0 ≤ N β) →
  prob (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  ApproxProductUniform (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w)
    (π + π' + ∑ β, 2 * N β / Real.exp (w β))

open Classical in
private theorem nondegenerate_box_law {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : SampleDomain → ∀ β, PiMeasureBox.box (w β)} (hE : PrimeCoordinates.Uniform2 E) :
    pairConsistencyIndicator.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => box_estimate_of_components (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable_of_local (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [PiMeasureBox.box_measure_singleton]
  by_cases hx : ∀ β, x β ∈ PiMeasureBox.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : pairConsistencyIndicator.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem exists_fresh_box_noise : ExistsFreshBoxNoise := by
  intro τ _ I w
  have : Nonempty (∀ β, PiMeasureBox.box (w β)) := ⟨fun β => ⟨0, PiMeasureBox.zero_mem_box _⟩⟩
  obtain ⟨E, J, hd, hE, hBoxAux⟩ := PrimeCoordinates.EventMeasure.exists_nondegenerate_disjoint_support (∀ β, PiMeasureBox.box (w β)) I
  exact ⟨fun β ω => (E ω β : ℤ), J, hd,
    fun β _ _ h => congrArg (fun e => ((e β : PiMeasureBox.box (w β)) : ℤ)) (hBoxAux h),
    nondegenerate_box_law hE⟩

private theorem tv_shift_by_box_le {α τ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] [Fintype τ] (μ : Measure (α × (τ → ℤ))) [IsProbabilityMeasure μ] (w N : τ → ℝ)
    (hN : ∀ β, 0 ≤ N β) :
    totalVariationDistance (((Measure.pi fun β => box_estimate_of_components (w β)).prod μ).map fun c => (c.1 + c.2.2, c.2))
             ((Measure.pi fun β => box_estimate_of_components (w β)).prod μ) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} := by
  refine tvDist_skew_prod_le (Measure.pi fun β => box_estimate_of_components (w β)) (Measure.pi fun β =>
      box_estimate_of_components (w β)) μ
    (fun v x => x + v.2) _
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v hVMem => ?_
  have e : (Measure.pi fun β => box_estimate_of_components (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (box_estimate_of_components (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β)
      fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (total_variation_pi_le_sum _ _).trans
    (Finset.sum_le_sum fun β _ => (tvDist_box_translate_le (w β) (v.2 β)).trans ?_)
  gcongr
  exact not_lt.1 fun h => hVMem ⟨β, h⟩

theorem box_law_add_noise : BoxLawAddNoise := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY hZ hc hN hInputAux
  set zFamily : SampleDomain → σ → ℤ := fun ω α => Z α ω
  set coordY : SampleDomain → τ → ℤ := fun ω β => Y β ω
  set coordV : SampleDomain → τ → ℤ := fun ω β => V β ω
  set P := Measure.pi fun β => box_estimate_of_components (w β)
  set μ := pairConsistencyIndicator.map fun ω => (zFamily ω, coordY ω)
  have hZDependsOn : DependsOn zFamily (I : Set CoordSlot) := fun _ _ h => funext fun α => hZ α h
  have hYDependsOn : DependsOn coordY (I : Set CoordSlot) := fun _ _ h => funext fun β => hY β h
  have hVDependsOn : DependsOn coordV (I' : Set CoordSlot) := fun _ _ h => funext fun β => hV.1 β h
  have dA : DependsOn (fun ω => (zFamily ω, coordY ω)) (I : Set CoordSlot) := fun _ _ h =>
    Prod.ext (hZDependsOn h) (hYDependsOn h)
  have hPairLoc : Loc fun ω => (zFamily ω, coordY ω) := ⟨I, dA⟩
  have hind : pairConsistencyIndicator.map (fun ω => (coordV ω, (zFamily ω, coordY ω))) = P.prod μ := by
    rw [(indepFun_of_indep (PrimeCoordinates.indep_of_disjoint_supports hVDependsOn dA hd.symm)).map_prod_eq_prod_map_map
      (measurable_of_local ⟨I', hVDependsOn⟩).aemeasurable (measurable_of_local hPairLoc).aemeasurable]
    exact congrArg (·.prod μ) hV.2
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (PrimeCoordinates.Loc.pair2 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2
  have hMeasTriple : Measurable fun ω => (coordV ω, (zFamily ω, coordY ω)) :=
    measurable_of_local (PrimeCoordinates.Loc.pair2 ⟨I', hVDependsOn⟩ hPairLoc)
  have e1 : jointLaw (Sum.elim Z fun β ω => V β ω + Y β ω) =
      ((P.prod μ).map fun c => (c.1 + c.2.2, c.2)).map g := by
    rw [← hind, Measure.map_map Measurable.of_discrete hMeasTriple,
      Measure.map_map Measurable.of_discrete (Measurable.of_discrete.comp hMeasTriple)]
    unfold jointLaw
    congr 1
    funext ω i
    cases i <;> rfl
  have e2 : (P.prod μ).map g = ((pairConsistencyIndicator.map zFamily).prod P).map h := by
    have hMapZEqFst : pairConsistencyIndicator.map zFamily = μ.map Prod.fst := by
      rw [Measure.map_map measurable_fst (measurable_of_local hPairLoc)]
      rfl
    have hfst := Measure.map_prod_map μ P measurable_fst measurable_id
    rw [Measure.map_id] at hfst
    rw [hMapZEqFst, hfst, ← Measure.prod_swap, Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have hPiSumEq : Measure.pi (fun i => box_estimate_of_components (Sum.elim z w i)) =
      ((Measure.pi fun α => box_estimate_of_components (z α)).prod P).map h := by
    rw [PiMeasureBox.map_sum_elim_pi]
    congr 1
    funext i
    cases i <;> rfl
  have h4 := total_variation_prod_le (pairConsistencyIndicator.map zFamily) (Measure.pi fun α => box_estimate_of_components (z α)) P P
  rw [total_variation_self, add_zero] at h4
  have hTailMeasureLe : μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} ≤ π' := by
    rw [map_measureReal_apply (measurable_of_local hPairLoc) MeasurableSet.of_discrete]
    exact hInputAux
  rw [e1, hPiSumEq]
  calc _ ≤ _ := total_variation_triangle _ ((P.prod μ).map g) _
    _ ≤ (∑ β, 2 * N β / Real.exp (w β) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|}) + π := by
      refine add_le_add ((total_variation_map_le _ _ g).trans (tv_shift_by_box_le μ w N hN)) ?_
      rw [e2]
      exact (total_variation_map_le _ _ h).trans (h4.trans hc.2)
    _ ≤ _ := by linarith

end ArithBounds
