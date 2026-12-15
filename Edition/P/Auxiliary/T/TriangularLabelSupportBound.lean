/- Reading edition
Combines the semiperimeter formula for right triangles with successive coordinate
insertions to bound flat value by logarithmic support sizes and an integrated upper
envelope.
-/

module

public import P.Auxiliary.T.TensorSupportCoordinateQuotients

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
open Flat (halfSupportIntegral)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def supportEnvelope (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ := ⨆ e, if s ≤ ξ e then logFiberCard T (.inr e) else 0

theorem log_support_card_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logFiberCard T v := Real.log_natCast_nonneg _

private theorem support_envelope_nonneg (s : ℝ) : 0 ≤ supportEnvelope T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [log_support_card_nonneg T _, le_rfl]

private theorem support_envelope_antitone : Antitone (supportEnvelope T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, log_support_card_nonneg T _, le_rfl]

private theorem log_support_card_le_envelope {s : ℝ} {e : E} (h : s ≤ ξ e) : logFiberCard T (.inr e) ≤ supportEnvelope T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then logFiberCard T (.inr e) else 0)
    (Finite.bddAbove_range _) e)

private theorem integral_envelope_increment_le {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, supportEnvelope T ξ s) + (ξ e - m) * logFiberCard T (.inr e) ≤ ∫ s in (0 : ℝ)..ξ e, supportEnvelope T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (support_envelope_antitone (T := T) (ξ := ξ)).intervalIntegrable fun s hs => log_support_card_le_envelope hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) support_envelope_antitone.intervalIntegrable
    support_envelope_antitone.intervalIntegrable]
  linarith

private theorem half_integral_le_envelope_cost (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, supportEnvelope T ξ s) / 2 ≤ layerIntegral T ξ := by
  have h1 : ∫ s in Set.Ioi (0 : ℝ), supportEnvelope T ξ s = ∫ s in (0 : ℝ)..Y, supportEnvelope T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [supportEnvelope, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2 : 0 ≤ ∫ s in m..Y, supportEnvelope T ξ s := intervalIntegral.integral_nonneg hm fun s _ => support_envelope_nonneg s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) support_envelope_antitone.intervalIntegrable
    support_envelope_antitone.intervalIntegrable] at h1
  have h3 : layerIntegral T ξ = (∫ s in Set.Ioi (0 : ℝ), supportEnvelope T ξ s) / 2 := rfl
  linarith

theorem half_support_integral_right_triangle {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    halfSupportIntegral ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [halfSupport_triple]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    add_assoc]

private theorem horizontal_point_mem_triangle {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : EuclideanPlane) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlane)]) := by
  have e : (!₂[m, 0] : EuclideanPlane) = (m / m') • !₂[m', 0] := by
    have : m / m' * m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

private def partialCoordinateSetoids (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (PartitionPathRenaming T)
  | .inl false => coordinateSetoid T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then coordinateSetoid T (.inr e) else ⊤

private theorem empty_coordinate_value_le (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    quotientValue G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L) (partialCoordinateSetoids T ∅) ≤
        logFiberCard T (.inl false) * L := by
  let κ : Bool ⊕ E → Setoid (PartitionPathRenaming T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := quotient_value_nonpos_of_single G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L) (κ :=
      κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := refine_value_le G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L) (κ := κ) (σ :=
      coordinateSetoid T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have readCoordinate := quotient_value_antitone G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L) (κ :=
      refineOn κ {.inl false} (coordinateSetoid T (.inl false)))
    (κ' := partialCoordinateSetoids T ∅) (by rintro ((_ | _) | e) <;> simp [refineOn, κ, partialCoordinateSetoids])
  have h1 : imageHalfSupportIntegral (trapezoidPositions ξ L) ({.inl false} ∪ {.inl true}) ≤ halfSupportIntegral ![0,
      !₂[0, L], !₂[0, 0]] :=
    volume_le_half_support_of_mem_hull fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2 : 0 ≤ imageHalfSupportIntegral (trapezoidPositions ξ L) {.inl true} :=
      half_support_restrict_eq_volume _ _ ▸ halfSupport_nonneg _
  rw [half_support_integral_right_triangle hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← log_support_size_eq_log_quotient] at tell
  nlinarith [log_support_card_nonneg T (.inl false)]

private theorem insert_coordinate_value_le (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : trapezoidPositions ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (hSetoidLe : partialCoordinateSetoids T D u ≤ coordinateSetoid T (.inr e)) :
    quotientValue G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L) (partialCoordinateSetoids T
        (insert e D)) ≤ quotientValue G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L)
        (partialCoordinateSetoids T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * logFiberCard T (.inr e) := by
  have tell := refine_value_le G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L) (κ :=
      partialCoordinateSetoids T D) (σ := coordinateSetoid T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [left_setoid_le_edge_setoid h e, bot_le, hSetoidLe]) {.inr e}
  have readCoordinate := quotient_value_antitone G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L) (κ :=
      refineOn (partialCoordinateSetoids T D) {.inr e} (coordinateSetoid T (.inr e)))
    (κ' := partialCoordinateSetoids T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [refineOn, partialCoordinateSetoids]
      · simp [refineOn, partialCoordinateSetoids]
      · by_cases he : e' = e <;> simp [refineOn, partialCoordinateSetoids, he]
  have h1 : imageHalfSupportIntegral (trapezoidPositions ξ L) ({.inr e} ∪ {.inl false, .inl true,
      u}) ≤ halfSupportIntegral ![0, !₂[0, L], !₂[ξ e, 0]] :=
    volume_le_half_support_of_mem_hull fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ horizontal_point_mem_triangle h0 hm]
  have h2 : halfSupportIntegral ![0, !₂[0, L], !₂[m, 0]] ≤ imageHalfSupportIntegral (trapezoidPositions ξ L) {.inl false, .inl true, u} :=
    half_support_le_volume_of_covered fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [half_support_integral_right_triangle hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [half_support_integral_right_triangle hL, abs_of_nonneg h0] at h2
  rw [← log_support_size_eq_log_quotient] at tell
  nlinarith [log_support_card_nonneg T (.inr e)]

theorem log_support_card_le_origin (h : ChainedSymmetricConfig T ξ Y Γ ρ) (e : E) : logFiberCard T (.inr e) ≤
    logFiberCard T (.inl false) := by
  rw [log_support_size_eq_log_quotient, log_support_size_eq_log_quotient]
  exact log_quotient_card_antitone (left_setoid_le_edge_setoid h e)

private theorem exists_partial_value_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), trapezoidPositions ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ partialCoordinateSetoids T D u ≤ coordinateSetoid T (.inr e)) ∧
      quotientValue G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L) (partialCoordinateSetoids T D) ≤
        logFiberCard T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 + (∫ s in (0 : ℝ)..m, supportEnvelope T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.hYNonneg3,
      fun e _ => ⟨(h.range e).1, left_setoid_le_edge_setoid h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [empty_coordinate_value_le (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, hSetoidLe⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' hEdgeSpec => ?_, ?_⟩
    · have hee' := hEdgeSpec e (mem_insert_self ..)
      exact ⟨hee', by simpa [partialCoordinateSetoids] using edge_setoid_mono h hee'⟩
    · have hs : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ e ^ 2) := by gcongr
      nlinarith [insert_coordinate_value_le h G hL D e hu h0 hm hSetoidLe, integral_envelope_increment_le (T := T) hm,
        mul_le_mul_of_nonneg_left (log_support_card_le_origin h e) (sub_nonneg.2 hs)]

theorem triangle_value_le_envelope_cost (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (mkLabeled T (trapezoidPositions ξ L)) ≤
      L * logFiberCard T (.inl false) + layerIntegral T ξ + logFiberCard T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := exists_partial_value_bound h G hL.le univ
  have readCoordinate := quotient_value_antitone G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L) (κ :=
      partialCoordinateSetoids T univ) (κ' := coordinateSetoid T)
    (by rintro ((_ | _) | e) <;> simp [partialCoordinateSetoids])
  have hs : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) := (sqrt_sq_add_bounds hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (log_support_card_nonneg T (.inl false))
  have e : logFiberCard T (.inl false) * Y ^ 2 / (4 * L) = logFiberCard T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by ring
  rw [val_eq_support_quotient_value, e]
  linarith [half_integral_le_envelope_cost (T := T) (fun e => (h.range e).2) h0 hY]

end AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
