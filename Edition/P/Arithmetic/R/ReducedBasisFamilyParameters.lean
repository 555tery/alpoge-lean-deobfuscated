/- Reading edition
Constructs common chart and branch parameters over the family coefficient ring that
specialize to the prescribed equations, branch polynomials and weighted coordinate
identities.
-/

module
public import P.Arithmetic.U.UniformLiftsForBoundedDatumFamilies
public import P.Arithmetic.H.HeightControlledEvaluationDescent
public import P.Arithmetic.B.BranchLabelAndParameterRealization

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace BoundedDatumFamily

variable {s : WeightedBasisSetup} {d : ℕ} {Ω : Type} (V : BoundedDatumFamily s d Ω)

abbrev valueInClosure (o : Ω) : V.coefficientRing →+* (V.X o).closure2 :=
  (algebraMap (V.X o).F (V.X o).closure2).comp (V.value2 o)

theorem map_value_in_closure (o : Ω) (p : V.coefficientRing[X][Y]) :
    p.map (mapRingHom (V.valueInClosure o)) =
      (p.map (mapRingHom (V.value2 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).closure2)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

end BoundedDatumFamily

namespace ReducedBasisFamily

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω : Type}

theorem exists_common_chart_branch_parameters (hs : s.Admissible5) (V : ReducedBasisFamily hT s d Ω) :
    ∃ (x : s.σ.ChartParameterIndex → V.coefficientRing) (y : s.β.BranchParameterIndex → V.coefficientRing)
      (HasCompatibleGaloisLift : ∀ k : PluricanonicalIndex s.σ.g, Fin (weightSpaceDimension s.σ.g k.1) → BivariateCoeffIndex (k.1 * s.σ.chartDegree2 ^ 2) → V.coefficientRing)
      (t : ∀ o, (V.X o).F) (W : s.σ.coefficientSpace → ∀ o, (V.X o).K),
      RectangleRepresentation.Core x ∧ BranchSetup.BranchParameterConditions y x ∧ (∀ k, RectangleRepresentation.IsNumeratorRemainderDual x (fun a => s.basis ⟨k, a⟩) (HasCompatibleGaloisLift k)) ∧
      (∀ c o, (RectangleRepresentation.equation2 x c).map (mapRingHom (V.value2 o)) = (V.C o).G c) ∧
      (∀ o, (BranchSetup.branchPolynomial y).map (V.value2 o) = (V.C o).π) ∧
      (∀ o i, V.value2 o (BranchSetup.branchValue y i) = (V.C o).a i) ∧ (∀ o, t o ≠ 0) ∧
      (∀ o i, W (s.basis i) o = V.f o i) ∧ (∀ o c j, W (s.σ.s c j) o = t o • evalLinearTriple (V.e o) (V.exists_bounded_coeffs_det_ne_zero c) j) ∧
      ∀ o c u, u ∉ Set.range s.β.branchLabel →
        aevalAeval ((V.C o).chartX3 c) ((V.C o).chartY3 c) ((RectangleRepresentation.chartNumerator x c u).map (mapRingHom (V.value2 o))) *
          derivativeWrt (V.X o).F (V.X o).x ((V.C o).chartX3 c) ^ s.σ.wt u =
        W u o * (V.C o).chartDerivative2 c ^ (s.σ.wt u * s.σ.chartDegree2) := by
  classical
  obtain ⟨G, -, hOrder7⟩ := V.exists_uniform_monic_lift
  obtain ⟨t, hPos12, htBound5⟩ := V.exists_edge_slope_lower_bound
  choose SourceSlot hContN using fun powAct : s.σ.Γ × Fin 3 => V.exists_uniform_pluricanonical_numerator hOrder7 (by norm_num : 0 < 4) (htBound5 powAct.1 powAct.2)
  choose levelPowerOperator hNAux using fun i : WeightedBasisIndex s.σ.g =>
    V.exists_uniform_pluricanonical_numerator hOrder7 (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1) (V.bounded i)
  have hinj : Function.Injective (Sum.elim (fun powAct : s.σ.Γ × Fin 3 => s.σ.s powAct.1 powAct.2) s.basis) := hs.injective
  obtain ⟨W, hW⟩ : ∃ W : s.σ.coefficientSpace → ∀ o, (V.X o).K, W = Function.extend
      (Sum.elim (fun powAct : s.σ.Γ × Fin 3 => s.σ.s powAct.1 powAct.2) s.basis)
      (Sum.elim (fun powAct o => t o • evalLinearTriple (V.e o) (V.exists_bounded_coeffs_det_ne_zero powAct.1) powAct.2) fun i o => V.f o i) 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : s.σ.coefficientSpace → V.coefficientRing[X][Y], N = Function.extend
      (Sum.elim (fun powAct : s.σ.Γ × Fin 3 => s.σ.s powAct.1 powAct.2) s.basis) (Sum.elim SourceSlot levelPowerOperator) 0 := ⟨_, rfl⟩
  have hFrame : ∀ o i, W (s.basis i) o = V.f o i := fun o i => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inr i)) o
  have hValid3 : ∀ o c j, W (s.σ.s c j) o = t o • evalLinearTriple (V.e o) (V.exists_bounded_coeffs_det_ne_zero c) j := fun o c j => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inl (c, j))) o
  have hWBound2 : ∀ u, TotalDegreeLE (s.σ.wt u * s.σ.chartDegree2 ^ 2) (N u) ∧ ∀ o, W u o ∈ (V.X o).indexedComponent (s.σ.wt u) ∧
      (V.X o).PluricanonicalNumerator ((V.C o).chartX3 s.σ.baseChart) ((V.C o).chartY3 s.σ.baseChart)
        ((V.C o).G s.σ.baseChart) (s.σ.wt u) (W u o) ((N u).map (mapRingHom (V.value2 o))) := by
    intro u
    by_cases hu : ∃ z, Sum.elim (fun powAct : s.σ.Γ × Fin 3 => s.σ.s powAct.1 powAct.2) s.basis z = u
    · obtain ⟨z, rfl⟩ := hu
      rw [hW, hN, hinj.extend_apply, hinj.extend_apply]
      rcases z with ⟨c, j⟩ | i
      · simp only [Sum.elim_inl, s.σ.sectionWeight]
        exact ⟨(hContN (c, j)).1, fun o => ⟨(htBound5 c j).mem o, (hContN (c, j)).2 o⟩⟩
      · simp only [Sum.elim_inr, s.basisWeight]
        exact ⟨(hNAux i).1, fun o => ⟨(V.bounded i).mem o, (hNAux i).2 o⟩⟩
    · rw [hW, hN, Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
      refine ⟨fun i j h => absurd (by simp) h, fun o => ⟨zero_mem _, ⟨by simp, fun i j h => absurd (by simp) h,
        by simp⟩⟩⟩
  have hat := fun o => (V.C o).chart_coordinates_eq_algebra_map (hPos12 o) (fun u => ((hWBound2 u).2 o).1) (fun u => ((hWBound2 u).2 o).2)
    (fun c j => hValid3 o c j)
  have hNormLe7 : s.σ.FibrewiseAtlas V.valueInClosure (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).chartX3 s.σ.baseChart))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).chartY3 s.σ.baseChart)) G N := by
    intro o
    simp only [V.map_value_in_closure, hOrder7]
    exact (hat o).1
  have hB : LinearDescent V.valueInClosure := linear_descent_height_controlled_eval (fun o => (V.X o).F) V.J (fun o => (V.X o).closure2)
  obtain ⟨π, -, hπ⟩ := heightControlledRing.exists_poly_of_bounded_degree_coeff_mem (fun o => (V.C o).π) s.β.d (fun o => (V.C o).monic.2)
    V.coeffInt
  have hPiSpec8 : MonicOfDegree s.β.d π := heightControlledRing.values_jointly_detect_zero.monicOfDegree_map fun o => by
    rw [hπ o]; exact (V.C o).monic
  have hPartitionAux := V.branchSetup_of_uniform_lifts hπ (a := fun i => ⟨fun o => (V.C o).a i, V.value_mem_filtration i⟩) fun o i => rfl
  obtain ⟨x, y, hKey5, hSecondAux8, hVPrimeSq, hnum, hPolyBound4, hVal2, hNormSqLe2⟩ :=
    BranchSetup.exists_atlas_with_branch_data s.β hs.injective10 hs.remove_basic_tensor hNormLe7 hB (fun u => (hWBound2 u).1) hPiSpec8.1 hPiSpec8.2 hPartitionAux
  have hbasis : ∀ i, s.basis i ∉ Set.range s.β.branchLabel := fun i ⟨l, hl⟩ => hs.ne l i hl
  have hSection : ∀ c j, s.σ.s c j ∉ Set.range s.β.branchLabel := fun c j ⟨l, hl⟩ => hs.remove_basic_tensor.ne c j l hl
  have hind : ∀ k : PluricanonicalIndex s.σ.g, ∃ L : Fin (weightSpaceDimension s.σ.g k.1) → BivariateCoeffIndex (k.1 * s.σ.chartDegree2 ^ 2) → V.coefficientRing,
      RectangleRepresentation.IsNumeratorRemainderDual x (fun a => s.basis ⟨k, a⟩) L := by
    intro k
    refine hNormSqLe2.exists_coefficient_dual_of_fibrewise_li hB (fun a => s.basisWeight ⟨k, a⟩) le_rfl fun o => ?_
    have hδ := left_ne_zero_of_mul_eq_one ((V.C o).differential_change_mul_eq_one s.σ.baseChart)
    have hli := linear_independent_base_change (V.X o).closure2 (V.X o).L
      (V.reduced o k).linearIndependent
    have e : ∀ a, s.σ.fibreSection V.valueInClosure
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).chartX3 s.σ.baseChart))
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).chartY3 s.σ.baseChart)) (RectangleRepresentation.equation2 x) o k.1
        (RectangleRepresentation.baseNumerator x (s.basis ⟨k, a⟩)) = algebraMap (V.X o).K (V.X o).L (V.f o ⟨k, a⟩) *
          derivativeWrt (V.X o).closure2 (algebraMap (V.X o).K (V.X o).L ((V.C o).chartX3 s.σ.baseChart))
            (algebraMap (V.X o).K (V.X o).L (V.X o).x) ^ k.1 := by
      intro a
      have hN' := ((hWBound2 (s.basis ⟨k, a⟩)).2 o).2
      rw [s.basisWeight, hFrame] at hN'
      simp only [RectangleRepresentation.fibreSection, RectangleRepresentation.baseSectionEval]
      rw [hnum _ (hbasis _), hVPrimeSq, V.map_value_in_closure, V.map_value_in_closure, hOrder7]
      exact (V.C o).section_eval_map_of_numerator _ hN'
    simp only [e]
    exact hli.map' (LinearMap.mulRight (V.X o).closure2 _)
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (pow_ne_zero _ hδ)))
  choose HasCompatibleGaloisLift hLAux4 using hind
  have hOutsideRange2 : ∀ o c u, u ∉ Set.range s.β.branchLabel →
      aevalAeval ((V.C o).chartX3 c) ((V.C o).chartY3 c) ((RectangleRepresentation.chartNumerator x c u).map (mapRingHom (V.value2 o))) *
        derivativeWrt (V.X o).F (V.X o).x ((V.C o).chartX3 c) ^ s.σ.wt u =
      W u o * (V.C o).chartDerivative2 c ^ (s.σ.wt u * s.σ.chartDegree2) := by
    intro o c u hu
    have e1 : ∀ c, RectangleRepresentation.equation2 (fun l => V.valueInClosure o (x l)) c =
        ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).closure2)) := fun c => by
      rw [RectangleRepresentation.equation_map2, hVPrimeSq, V.map_value_in_closure, hOrder7]
    have e2 : ∀ u, u ∉ Set.range s.β.branchLabel → RectangleRepresentation.baseNumerator (fun l => V.valueInClosure o (x l)) u =
        ((N u).map (mapRingHom (V.value2 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).closure2)) :=
      fun u hu => by rw [RectangleRepresentation.baseNumerator, RectangleRepresentation.coordinateNumerator_map, ← RectangleRepresentation.baseNumerator, hnum u hu, V.map_value_in_closure]
    have e1_2 : RectangleRepresentation.equation2 (fun l => V.valueInClosure o (x l)) =
        fun c => (RectangleRepresentation.equation2 x c).map (mapRingHom (V.valueInClosure o)) :=
      funext fun c => RectangleRepresentation.equation_map2 _ _ _
    have hGramEq2 : RectangleRepresentation.baseNumerator (fun l => V.valueInClosure o (x l)) =
        fun u => (RectangleRepresentation.baseNumerator x u).map (mapRingHom (V.valueInClosure o)) :=
      funext fun u => RectangleRepresentation.coordinateNumerator_map _ _ _ _
    have hA := hNormSqLe2 o
    rw [← e1_2, ← hGramEq2] at hA
    have hMappedKey := (hKey5.map (V.valueInClosure o)).atlas_core_realization hA
    have hcs : ∀ c, s.σ.chartTriple (algebraMap (V.X o).K (V.X o).L ((V.C o).chartX3 s.σ.baseChart))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).chartY3 s.σ.baseChart))
        (RectangleRepresentation.equation2 (fun l => V.valueInClosure o (x l))) (RectangleRepresentation.baseNumerator (fun l => V.valueInClosure o (x l))) c =
        s.σ.chartTriple (algebraMap (V.X o).K (V.X o).L ((V.C o).chartX3 s.σ.baseChart))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).chartY3 s.σ.baseChart))
        (fun c => ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).closure2)))
        (fun u => ((N u).map (mapRingHom (V.value2 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).closure2))) c :=
      fun c => funext fun j => by
        simp only [RectangleRepresentation.chartTriple, RectangleRepresentation.baseSectionEval]
        rw [e1, e2 _ (hSection c j)]
    refine (V.C o).coordinate_numerator_eval_identity hMappedKey e1 (fun c => ?_) (fun c => ?_) (e2 u hu) ((hWBound2 u).2 o).2 c
      (by rw [RectangleRepresentation.coordinateNumerator_map, V.map_value_in_closure])
    · simp only [RectangleRepresentation.chartX3]
      rw [hcs]
      exact (hat o).2.1 c
    · simp only [RectangleRepresentation.chartY3]
      rw [hcs]
      exact (hat o).2.2 c
  exact ⟨x, y, HasCompatibleGaloisLift, t, W, hKey5, hSecondAux8, hLAux4, fun c o => by rw [hVPrimeSq, hOrder7], fun o => by rw [hPolyBound4, hπ],
    fun o i => by rw [hVal2]; rfl, hPos12, hFrame, hValid3, hOutsideRange2⟩

end ReducedBasisFamily

end ArithmeticCore.FrobeniusProjectiveFiltration
