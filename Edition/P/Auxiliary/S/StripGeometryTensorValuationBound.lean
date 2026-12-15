/- Reading edition
Combines two geometric volume increments with a quotient valuation comparison to bound the
valuation of a tensor with translated labels in a vertical strip.
-/

module

public import P.Auxiliary.T.TriangularLabelSupportBound
public import P.Auxiliary.I.InvariantSetoidChainExtensionBound

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
open Flat (halfSupportIntegral)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlane} {q : A} {ϖ L : ℝ}

structure StripConfiguration (k : A → EuclideanPlane) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem StripConfiguration.nonneg2 (h : StripConfiguration k q ϖ) : 0 ≤ ϖ := by linarith [(h.box q).1, h.right]

private def hat (k : A → EuclideanPlane) (ϖ : ℝ) : A ⊕ Fin 2 → EuclideanPlane := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem hat_half_support_difference (h : StripConfiguration k q ϖ) : halfSupportIntegral (hat k ϖ) -
    halfSupportIntegral k = ϖ / 2 - lowerHalfSupportIntegral k := by
  have h1 := halfSupport_add_base k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0 : (!₂[0, 0] : EuclideanPlane) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← upper_add_lower_eq]
  ring

private def sumPosition (ξ : E → ℝ) (L : ℝ) (k : A → EuclideanPlane) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : EuclideanPlane :=
  trapezoidPositions ξ L p.1 + hat k ϖ p.2

private def distinguishedSection (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem selected_point_fst (v : Bool ⊕ E) : (distinguishedSection q v).1 = v := by rcases v with (_ | _) | e <;> rfl

private theorem stage_factor_selected_point (h : StripConfiguration k q ϖ) (v : Bool ⊕ E) :
    sumPosition ξ L k ϖ (distinguishedSection q v) = trapezoidPositions ξ (L + k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [sumPosition, distinguishedSection, hat, trapezoidPositions, h.right]
  · exact add_zero _

private theorem stage_factor_left_endpoint : sumPosition ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _

private theorem stage_quotient_value_upper_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) (hk : StripConfiguration k q ϖ) :
    quotientValue G (int_matrix_ext_of_mod_mul_vec T) (sumPosition ξ L k ϖ) (scaledGermValuation (coordinateSetoid T)
        {.inl true}ᶜ (coordinateSetoid T (.inl false))) ≤
      G.val (mkLabeled (replicate3 T A) fun p => trapezoidPositions ξ L p.1 + k p.2) + (ϖ / 2 -
          lowerHalfSupportIntegral k) * logFiberCard T (.inl false) := by
  let := supportMulAction h
  have := support_nonempty2 h.ne
  have : Nonempty A := ⟨q⟩
  have chain := extension_value_le (Γ := Γ) G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ L) (hat k ϖ) (B :=
      {.inl true}ᶜ) (coordinate_setoid_invariant h)
    (fun v _ => coordinate_quotient_transitive h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start : quotientValue G (int_matrix_ext_of_mod_mul_vec T) (sumPosition ξ L k ϖ) (scaledGermValuation
      (coordinateSetoid T) {.inl true}ᶜ ⊤) ≤
        quotientValue G (int_matrix_ext_of_mod_mul_vec T) (fun p : (Bool ⊕ E) × A =>
            trapezoidPositions ξ L p.1 + k p.2) fun p => coordinateSetoid T p.1 := by
      refine quotient_value_le_of_factorization G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [scaledGermValuation])]
    rw [replicated_val_eq_quotient_value, ← hat_half_support_difference hk, log_support_size_eq_log_quotient]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) hWitness ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hWitness)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, left_setoid_le_edge_setoid h e', absurd ((h.range e).1.trans hle) (by norm_num), edge_setoid_mono h hle]

private theorem left_endpoint_volume_gain (hξ : ∀ e, 0 ≤ ξ e) (hk : StripConfiguration k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ imageHalfSupportIntegral (sumPosition ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (distinguishedSection q)) -
      imageHalfSupportIntegral (sumPosition ξ L k ϖ) (univ.image (distinguishedSection q)) := by
  have hH : 0 ≤ L + k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := halfSupport_option_sub (trapezoidPositions ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [trapezoidPositions, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.nonneg2])
  have h1 : imageHalfSupportIntegral (sumPosition ξ L k ϖ) (univ.image (distinguishedSection q)) ≤
      halfSupportIntegral (trapezoidPositions ξ (L + k q 1)) := volume_le_half_support_of_mem_hull fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (stage_factor_selected_point hk v).symm⟩
  have h2 : halfSupportIntegral (fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (trapezoidPositions ξ (L + k q 1))) ≤
      imageHalfSupportIntegral (sumPosition ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (distinguishedSection q)) :=
          half_support_le_volume_of_covered fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, stage_factor_left_endpoint⟩, ⟨distinguishedSection q v, by simp, stage_factor_selected_point hk v⟩]
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + (-ϖ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [half_support_integral_right_triangle hH, abs_neg, abs_of_nonneg hk.nonneg2] at edge
  linarith

private theorem translated_points_volume_gain (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : StripConfiguration k q ϖ) (hL : 0 < L) :
    upperHalfSupportIntegral k - k q 1 - halfSupportIntegral k * (Y / L) ^ 2 - halfSupportIntegral k * (ϖ / L) ≤
      imageHalfSupportIntegral (sumPosition ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (distinguishedSection q))) -
        imageHalfSupportIntegral (sumPosition ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (distinguishedSection q)) := by
  have : Nonempty A := ⟨q⟩
  have hLLeAdd : L ≤ L + k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base : Bool ⊕ E → EuclideanPlane := Function.update (trapezoidPositions ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.nonneg2
  have hNegVarpiLeXi : ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := halfSupport_lift_lower_bound base (fun a => k a + -k q) (δ := halfSupportIntegral k) (hL.trans_le hLLeAdd) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, trapezoidPositions, hϖ, hY, hξ, hNegVarpiLeXi, (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, halfSupport_eq_halfPerimeter]
      exact dist_le_halfPerimeter (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1 : imageHalfSupportIntegral (sumPosition ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (distinguishedSection q)) ≤
      halfSupportIntegral fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base := volume_le_half_support_of_mem_hull fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, stage_factor_left_endpoint]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [stage_factor_selected_point hk]
      by_cases hWitness : v = .inl true
      exacts [⟨none, by rw [hWitness]; rfl⟩, ⟨some v, Function.update_of_ne hWitness ..⟩]
  have h2 : halfSupportIntegral (Sum.elim base fun a => !₂[0, L + k q 1] + (k a + -k q)) ≤
      imageHalfSupportIntegral (sumPosition ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (distinguishedSection q))) := half_support_le_volume_of_covered fun i => by
    rcases i with v | a
    · by_cases hWitness : v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [stage_factor_left_endpoint, hWitness]; simp [base]⟩
      · exact ⟨distinguishedSection q v, by simp, (stage_factor_selected_point hk v).trans (Function.update_of_ne hWitness ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [sumPosition, hat, trapezoidPositions, hk.right]
      ring
  have hV := halfSupport_nonneg k
  have hH := hL.trans_le hLLeAdd
  have e1 : halfSupportIntegral k * (Y / (L + k q 1)) ^ 2 ≤ halfSupportIntegral k * (Y / L) ^ 2 := by gcongr
  have e2 : halfSupportIntegral k * (ϖ / (L + k q 1)) ≤ halfSupportIntegral k * (ϖ / L) := by gcongr
  rw [upper_translate, PiLp.neg_apply] at top
  linarith

private theorem stage_quotient_value_lower_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) (hk :
    StripConfiguration k q ϖ) (hL : 0 < L) :
    G.val (mkLabeled T (trapezoidPositions ξ (L + k q 1))) + ϖ / 2 * logFiberCard T (.inl false) +
        (upperHalfSupportIntegral k - k q 1 - halfSupportIntegral k * (Y / L) ^ 2 - halfSupportIntegral k *
            (ϖ / L)) * logFiberCard T (.inl true) ≤
      quotientValue G (int_matrix_ext_of_mod_mul_vec T) (sumPosition ξ L k ϖ) (scaledGermValuation (coordinateSetoid T)
          {.inl true}ᶜ (coordinateSetoid T (.inl false))) := by
  let := supportMulAction h
  let S : Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (distinguishedSection q)
  have hS : ∀ v, distinguishedSection q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (PartitionPathRenaming T) := fun p => if p ∈ S then coordinateSetoid T p.1 else ⊤
  have hκ : ∀ v, κ (distinguishedSection q v) = coordinateSetoid T v := fun v => (ite_eq_left (hS v)).trans (by rw [selected_point_fst])
  have hinv : ∀ p, IsInvariant2 Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [coordinate_setoid_invariant h _, invariant_top]
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => eq_of_all_coordinate_relations fun v =>
      hκ v ▸ hx (distinguishedSection q v)
  have start : quotientValue G (int_matrix_ext_of_mod_mul_vec T) (trapezoidPositions ξ (L + k q 1))
      (coordinateSetoid T) ≤ quotientValue G (int_matrix_ext_of_mod_mul_vec T) (sumPosition ξ L k ϖ) κ :=
    quotient_value_le_of_factorization G _ fun v => .inr ⟨distinguishedSection q v, stage_factor_selected_point hk v, (hκ v).le⟩
  have corner := le_refine_value G (sumPosition ξ L k ϖ) (support_weight_smul h) (support_weight_ne_zero h.ne) hinv hsep
    (coordinate_setoid_invariant h (.inl false)) (coordinate_quotient_transitive h _) (S := S) (fun p hp =>
        ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := refineOn κ {(.inl false, .inr 0)} (coordinateSetoid T (.inl false))
  have top := le_refine_value G (sumPosition ξ L k ϖ) (κ := κ') (support_weight_smul h) (support_weight_ne_zero h.ne)
    (IsInvariant2.refineOn hinv (coordinate_setoid_invariant h _) _) (fun x x' hx => hsep x x' fun p => refine_on_le κ _ _ p (hx p))
    (coordinate_setoid_invariant h (.inl true)) (coordinate_quotient_transitive h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (refine_on_of_not_mem κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((refine_on_le ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := quotient_value_antitone G (int_matrix_ext_of_mod_mul_vec T) (sumPosition ξ L k ϖ) (κ :=
      scaledGermValuation (coordinateSetoid T) {.inl true}ᶜ (coordinateSetoid T (.inl false)))
    (κ' := refineOn κ' (univ.image fun a => (.inl true, .inl a)) (coordinateSetoid T (.inl true))) fun p => by
      refine le_refine_on (le_refine_on ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp : p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [scaledGermValuation, distinguishedSection, left_setoid_le_edge_setoid h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, scaledGermValuation]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← log_support_size_eq_log_quotient] at corner top
  rw [val_eq_support_quotient_value]
  linarith [mul_le_mul_of_nonneg_right (left_endpoint_volume_gain (fun e => (h.range e).1) hk hL.le)
      (log_support_card_nonneg T (.inl false)),
    mul_le_mul_of_nonneg_right (translated_points_volume_gain h.range h.hYNonneg3 hk hL) (log_support_card_nonneg T (.inl true))]

theorem translated_tensor_value_lower_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) (hk :
    StripConfiguration k q ϖ) (hL : 0 < L) :
    G.val (mkLabeled T (trapezoidPositions ξ (L + k q 1))) + lowerHalfSupportIntegral k * logFiberCard T (.inl false) +
        (upperHalfSupportIntegral k - k q 1 - halfSupportIntegral k * (Y / L) ^ 2 - halfSupportIntegral k *
            (ϖ / L)) * logFiberCard T (.inl true) ≤
      G.val (mkLabeled (replicate3 T A) fun p => trapezoidPositions ξ L p.1 + k p.2) := by
  linarith [stage_quotient_value_upper_bound (L := L) h G hk, stage_quotient_value_lower_bound h G hk hL]

end AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
