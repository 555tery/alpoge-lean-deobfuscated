/- Reading edition
Tracks boundary supports and indices through marked blowups, verifies admissibility of the
underlying sequence and proves that separation from the order locus persists under
descent.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem comap_support_subset_preimage {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) :
    ((D.comap π).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  simp

theorem strict_transform_support_subset {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    ((strictTransformIdeal π Z D).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  refine subset_trans ?_ (comap_support_subset_preimage π D)
  intro x hx
  have h1 : stalkIdeal (strictTransformIdeal π Z D) x ≠ ⊤ :=
    (mem_support_iff_stalk_ne_top (strictTransformIdeal π Z D) x).mp hx
  have h2 : stalkIdeal (D.comap π) x ≤ stalkIdeal (strictTransformIdeal π Z D) x :=
    stalk_ideal_mono (comap_le_strict_transform_ideal π Z D) x
  have h3 : stalkIdeal (D.comap π) x ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff] at h2
    exact h1 h2
  exact (mem_support_iff_stalk_ne_top (D.comap π) x).mpr h3

section Base

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

@[simp]
theorem JacobianChart.restrict_map3 {U : X.Opens} {n : ℕ} (c : JacobianChart p U n)
    {V : X.Opens} (hVU : V ≤ U) :
    (c.restrict2 hVU).map = X.homOfLE hVU ≫ c.map :=
  c.restrictScalars_map hVU

theorem JacobianChart.restrict_coordinate_ideal {U : X.Opens} {n : ℕ} (c : JacobianChart p U n)
    {V : X.Opens} (hVU : V ≤ U) (S : Finset (Fin n)) :
    (c.restrict2 hVU).coordinateIdeal S = (c.coordinateIdeal S).comap (X.homOfLE hVU) := by
  rw [JacobianChart.coordinate_ideal_eq_comap, JacobianChart.coordinate_ideal_eq_comap, c.restrictScalars_map hVU]
  simp only [Scheme.IdealSheafData.comap_comp]

private theorem list_nil_append.{v} {α : Type v} (L₂ : List α) :
    ∀ (L₁ : List α) (i : ℕ), (L₁ ++ L₂)[L₁.length + i]? = L₂[i]? := by
  intro L₁
  induction L₁ with
  | nil => intro i; simp
  | cons b L ih =>
      intro i
      have hlen : (b :: L).length + i = (L.length + i) + 1 := by
        simp only [List.length_cons]; omega
      rw [List.cons_append, hlen, List.getElem?_cons_succ]
      exact ih i

private theorem list_append_index.{v} {α : Type v} (L₁ L₂ : List α) (i : ℕ)
    (hi : i < L₂.length) (hi' : L₁.length + i < (L₁ ++ L₂).length) :
    (L₁ ++ L₂)[L₁.length + i]'hi' = L₂[i]'hi := by
  have h1 := list_nil_append L₂ L₁ i
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h1
  exact Option.some.inj h1

theorem CenterHasNormalCrossings.of_append_right {Z : X.IdealSheafData} {L₁ L₂ : List X.IdealSheafData}
    (h : CenterHasNormalCrossings p Z (L₁ ++ L₂)) : CenterHasNormalCrossings p Z L₂ := by
  refine center_normal_crossings_of_charts ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hDataZ⟩ := h.local_model_log_estimate hx
  refine ⟨U, hxU, m, c, fun i => a (L₁.length + i), S, ?_, ?_, ?_, hDataZ⟩
  · intro i hi j hj t hti htNe6
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have hj' : L₁.length + j < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have heq := hinj _ hi' _ hj' t hti htNe6
    omega
  · intro i hi hni
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hnone _ hi' hni
    rwa [list_append_index L₁ L₂ i hi hi'] at h2
  · intro i hi t hti
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hsome _ hi' t hti
    rwa [list_append_index L₁ L₂ i hi hi'] at h2

private theorem normal_crossings_cons_of_disjoint {Z : X.IdealSheafData}
    {M : List X.IdealSheafData} (h : CenterHasNormalCrossings p Z M) {D : X.IdealSheafData}
    (hD : (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    CenterHasNormalCrossings p Z (D :: M) := by
  refine center_normal_crossings_of_charts ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := h.local_model_log_estimate hx
  have hxD : x ∉ (D.support : Set ↥X) := by
    intro hxD
    have hmem : x ∈ (D.support : Set ↥X) ∩ (Z.support : Set ↥X) := ⟨hxD, hx⟩
    rw [hD] at hmem
    exact hmem
  obtain ⟨V, hVU, hxV, hVBound⟩ :
      ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ ∀ y : ↥X, y ∈ V → y ∉ D.support := by
    refine ⟨⟨(U : Set ↥X) ∩ ((D.support : Set ↥X))ᶜ,
        U.2.inter D.support.2.isOpen_compl⟩, ?_, ⟨hxU, hxD⟩, ?_⟩
    · intro y hy
      exact hy.1
    · intro y hy
      exact hy.2
  refine ⟨V, hxV, m, c.restrict2 hVU, fun i => if i = 0 then none else a (i - 1), S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti htNe6
    cases i with
    | zero => simp at hti
    | succ i' =>
      cases j with
      | zero => simp at htNe6
      | succ j' =>
        have hi' : i' < M.length := by
          simp only [List.length_cons] at hi
          omega
        have hj' : j' < M.length := by
          simp only [List.length_cons] at hj
          omega
        have haSome : a i' = some t := by simpa using hti
        have haEqSome : a j' = some t := by simpa using htNe6
        have heq := hinj i' hi' j' hj' t haSome haEqSome
        omega
  · intro i hi hni
    cases i with
    | zero =>
      refine (restrict_ideal_eq_top_iff _ V).mpr ?_
      intro y hy
      exact hVBound y hy
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = none := by simpa using hni
      have key : restrictIdeal2 (M[i']'hi') U = ⊤ := hnone i' hi' ha
      show restrictIdeal2 (M[i']'hi') V = ⊤
      rw [restrict_ideal_of_le _ hVU, key]
      simp
  · intro i hi t hti
    cases i with
    | zero => simp at hti
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = some t := by simpa using hti
      have key : restrictIdeal2 (M[i']'hi') U = c.coordinateIdeal {t} := hsome i' hi' t ha
      show restrictIdeal2 (M[i']'hi') V = (c.restrict2 hVU).coordinateIdeal {t}
      rw [restrict_ideal_of_le _ hVU, key, JacobianChart.restrict_coordinate_ideal]
  · rw [restrict_ideal_of_le _ hVU, hZU, JacobianChart.restrict_coordinate_ideal]

theorem CenterHasNormalCrossings.prepend_disjoint_boundary {Z : X.IdealSheafData} {N : List X.IdealSheafData}
    (h : CenterHasNormalCrossings p Z N) {L : List X.IdealSheafData}
    (hL : ∀ D ∈ L, (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    CenterHasNormalCrossings p Z (L ++ N) := by
  revert hL
  induction L with
  | nil =>
      intro _
      exact h
  | cons D L ih =>
      intro hL
      exact normal_crossings_cons_of_disjoint
        (ih fun E hE => hL E (List.mem_cons.mpr (Or.inr hE)))
        (hL D (List.mem_cons.mpr (Or.inl rfl)))

end Base

namespace MarkedBlowupSequenceData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem transformed_boundary_length (u : MarkedBlowupSequenceData p I m E) (t : ℕ) (ht : t ≤ u.length) :
    (u.boundary t).length = E.length + t := by
  revert ht
  induction t with
  | zero =>
      intro _
      simp [u.boundary_zero]
  | succ j ih =>
      intro ht
      have hj : j < u.length := ht
      rw [u.boundaryStep j hj, List.length_append, List.length_map, ih (le_of_lt hj)]
      simp only [List.length_cons, List.length_nil]
      omega

theorem initial_index_lt_boundary_length (u : MarkedBlowupSequenceData p I m E) {t : ℕ} (ht : t ≤ u.length)
    {i : ℕ} (hi : i < E.length) : i < (u.boundary t).length := by
  rw [u.transformed_boundary_length t ht]
  omega

theorem boundary_succ_drop (u : MarkedBlowupSequenceData p I m E) {t : ℕ} (ht : t < u.length)
    (n : ℕ) (hn : n ≤ (u.boundary t).length) :
    (u.boundary (t + 1)).drop n =
      ((u.boundary t).drop n).map (strictTransformIdeal (u.map t) (u.center t)) ++
        [exceptionalIdeal (u.map t) (u.center t)] := by
  have hlen : n ≤ ((u.boundary t).map (strictTransformIdeal (u.map t) (u.center t))).length := by
    rw [List.length_map]
    exact hn
  rw [u.boundaryStep t ht, List.drop_append_of_le_length hlen, ← List.map_drop]

theorem preimage_boundary_support_subset (u : MarkedBlowupSequenceData p I m E)
    (hN : ∀ i ≤ u.length, IsLocallyNoetherian (u.obj i)) {t : ℕ} (ht : t < u.length) :
    ⇑(u.map t) ⁻¹' (⋃ D ∈ u.boundary t, (D.support : Set ↥(u.obj t))) ⊆
      ⋃ D ∈ u.boundary (t + 1), (D.support : Set ↥(u.obj (t + 1))) := by
  have hLocalData8 : IsLocallyNoetherian (u.obj (t + 1)) := hN (t + 1) ht
  intro x hx
  obtain ⟨D, hD, hMemD2⟩ := Set.mem_iUnion₂.mp (Set.mem_preimage.mp hx)
  have hxD : ⇑(u.map t) x ∈ ((D.support : Set ↥(u.obj t))) := hMemD2
  by_cases hc : ⇑(u.map t) x ∈ ((u.center t).support : Set ↥(u.obj t))
  · have hmem : exceptionalIdeal (u.map t) (u.center t) ∈ u.boundary (t + 1) := by
      rw [u.boundaryStep t ht, List.mem_append]
      exact Or.inr (List.mem_singleton_self _)
    have h2 : x ∈ ((exceptionalIdeal (u.map t) (u.center t)).support : Set ↥(u.obj (t + 1))) := by
      rw [exceptional_ideal_eq_comap]
      have hExpandEq : ((((u.center t).comap (u.map t)).support) : Set ↥(u.obj (t + 1)))
          = ⇑(u.map t) ⁻¹' ((u.center t).support : Set ↥(u.obj t)) := by
        simp
      rw [hExpandEq]
      exact hc
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩
  · have hmem : strictTransformIdeal (u.map t) (u.center t) D ∈ u.boundary (t + 1) := by
      rw [u.boundaryStep t ht, List.mem_append]
      refine Or.inl ?_
      rw [List.mem_map]
      exact ⟨D, hD, rfl⟩
    have h2 : x ∈ ((strictTransformIdeal (u.map t) (u.center t) D).support : Set ↥(u.obj (t + 1))) := by
      rw [strict_support_eq_closure_preimage (u.map t) (u.center t) D]
      exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hxD hc))
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩

private theorem cancel_exceptional_pow_mul {Y Y' : Scheme.{u}} {π : Y' ⟶ Y}
    {Z : Y.IdealSheafData} (h : isBlowup π Z) (n : ℕ) {A B : Y'.IdealSheafData}
    (e : exceptionalIdeal π Z ^ n * A = exceptionalIdeal π Z ^ n * B) : A = B := by
  rw [exceptional_ideal_eq_comap] at e
  exact pow_mul_left_cancel_of_principal h.1 n e

private theorem proj_eq_underlying_proj (u : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    u.proj i = u.toBlowupSequenceData.proj i := by
  induction i with
  | zero => rw [u.proj_zero, BlowupSequenceData.proj_zero3]
  | succ j ih => rw [u.proj_succ j, BlowupSequenceData.proj_succ, ih]

private theorem boundary_list_eq_boundary (u : MarkedBlowupSequenceData p I m E) :
    ∀ i, i ≤ u.length → u.toBlowupSequenceData.boundaryList2 E i = u.boundary i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [BlowupSequenceData.boundaryList_zero, u.boundary_zero]
  | succ j ih =>
      intro hj
      have hjLt : j < u.length := hj
      rw [BlowupSequenceData.boundaryList_succ, ih (le_of_lt hjLt), u.boundaryStep j hjLt]

private theorem controlled_ideal_eq_ideal (u : MarkedBlowupSequenceData p I m E) :
    ∀ i, i ≤ u.length → u.toBlowupSequenceData.controlledIdeal I m i = u.ideal i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [BlowupSequenceData.controlledIdeal_zero, u.boundary5]
  | succ j ih =>
      intro hj
      have hjLt : j < u.length := hj
      have hIAux3 : u.toBlowupSequenceData.controlledIdeal I m j = u.ideal j := ih (le_of_lt hjLt)
      have hex : ∃ B : (u.obj (j + 1)).IdealSheafData,
          exceptionalIdeal (u.map j) (u.center j) ^ m * B =
            (u.toBlowupSequenceData.controlledIdeal I m j).comap (u.map j) := by
        refine ⟨u.ideal (j + 1), ?_⟩
        rw [hIAux3]
        exact u.idealStep j hjLt
      have key := u.toBlowupSequenceData.exceptional_pow_mul_controlledIdeal_succ I m j hex
      refine cancel_exceptional_pow_mul (u.stepSpec j hjLt) m ?_
      rw [key, hIAux3]
      exact (u.idealStep j hjLt).symm

theorem underlying_marked_admissible (u : MarkedBlowupSequenceData p I m E) : u.toBlowupSequenceData.MarkedAdmissible p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨u.ideal (i + 1), ?_⟩
    rw [controlled_ideal_eq_ideal u i (le_of_lt hi)]
    exact u.idealStep i hi
  · intro i hi
    rw [controlled_ideal_eq_ideal u i (le_of_lt hi)]
    exact u.stepValid i hi
  · intro i hi
    have h := u.smooth_component_union_center i hi
    rwa [proj_eq_underlying_proj u i] at h
  · intro i hi
    have h := u.component_union_has_normal_crossings i hi
    rwa [proj_eq_underlying_proj u i, ← boundary_list_eq_boundary u i (le_of_lt hi)] at h

private theorem list_map_nil_aux.{v, w} {α : Type v} {β : Type w} (f : α → β) (T : List β) :
    ∀ (L : List α) (i : ℕ), i < L.length → (List.map f L ++ T)[i]? = Option.map f (L[i]?) := by
  intro L
  induction L with
  | nil =>
      intro i hi
      simp at hi
  | cons a L ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < L.length := by
            simp only [List.length_cons] at hi
            omega
          simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ]
          exact ih j hj

private theorem list_map_aux.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (L : List α) (T : List β) (i : ℕ) (hi : i < L.length)
    (hi' : i < (List.map f L ++ T).length) :
    (List.map f L ++ T)[i]'hi' = f (L[i]'hi) := by
  have h := list_map_nil_aux f T L i hi
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h
  simpa using h

theorem order_locus_separation_persists (u : MarkedBlowupSequenceData p I m E)
    (hdesc : ∀ t < u.length,
      orderLocus (u.ideal (t + 1)) m ⊆ ⇑(u.map t) ⁻¹' orderLocus (u.ideal t) m)
    {i : ℕ} (hi : i < E.length) {r : ℕ} (hr : r ≤ u.length)
    (hsep : orderLocus (u.ideal r) m ∩
        ((((u.boundary r)[i]'(u.initial_index_lt_boundary_length hr hi)).support :
          Set ↥(u.obj r))) = ∅) :
    ∀ t, r ≤ t → ∀ ht : t ≤ u.length,
      orderLocus (u.ideal t) m ∩
        ((((u.boundary t)[i]'(u.initial_index_lt_boundary_length ht hi)).support :
          Set ↥(u.obj t))) = ∅ := by
  intro t hrNeTop
  induction t, hrNeTop using Nat.le_induction with
  | base =>
      intro ht
      exact hsep
  | succ t hrNeTop ih =>
      intro ht
      have hTLt : t < u.length := ht
      have ihy := ih (le_of_lt hTLt)
      have hxl : i < (u.boundary t).length :=
        u.initial_index_lt_boundary_length (le_of_lt hTLt) hi
      have hLenEq : i < (List.map (strictTransformIdeal (u.map t) (u.center t)) (u.boundary t)
          ++ [exceptionalIdeal (u.map t) (u.center t)]).length := by
        rw [List.length_append, List.length_map]
        omega
      have hFormula5 : (u.boundary (t + 1))[i]'(u.initial_index_lt_boundary_length ht hi)
          = strictTransformIdeal (u.map t) (u.center t) ((u.boundary t)[i]'hxl) := by
        refine Eq.trans (List.getElem_of_eq (u.boundaryStep t hTLt)
          (u.initial_index_lt_boundary_length ht hi)) ?_
        exact list_map_aux (strictTransformIdeal (u.map t) (u.center t))
          (u.boundary t) [exceptionalIdeal (u.map t) (u.center t)] i hxl hLenEq
      refine Set.eq_empty_of_subset_empty ?_
      rintro x ⟨hx1, hx2⟩
      rw [hFormula5] at hx2
      have hxLower : ⇑(u.map t) x ∈ orderLocus (u.ideal t) m :=
        Set.mem_preimage.mp (hdesc t hTLt hx1)
      have hiAux4 : ⇑(u.map t) x ∈ ((((u.boundary t)[i]'hxl).support : Set ↥(u.obj t))) :=
        Set.mem_preimage.mp
          (strict_transform_support_subset (u.map t) (u.center t)
            ((u.boundary t)[i]'hxl) hx2)
      have hfalse : (⇑(u.map t) x) ∈ (∅ : Set ↥(u.obj t)) := by
        rw [← ihy]
        exact Set.mem_inter hxLower hiAux4
      simp at hfalse

end MarkedBlowupSequenceData

end SchemeGeometry

end
