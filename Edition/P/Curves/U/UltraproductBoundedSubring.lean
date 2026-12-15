/- Reading edition
Shows ultraproduct maps commute with inverses and detect eventual equality, notes zero and
±1 lie in the first filtration level, and builds the bounded ultraproduct subring.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



theorem ultraproduct_map_inv2 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type}
    [Field Ω] {ℓ : (∀ k, L k) →+* Ω} (h : IsUltraproductMap 𝒰 ℓ) (w : ∀ k, L k) :
    ℓ (fun k => (w k)⁻¹) = (ℓ w)⁻¹ := by
  by_cases h0 : ℓ w = 0
  · rw [h0, inv_zero, h.2]
    filter_upwards [(h.2 w).1 h0] with k hk
    simp [hk]
  · have hNonzero : ∀ᶠ k in (𝒰 : Filter ℕ), w k ≠ 0 :=
      Ultrafilter.eventually_not.mpr fun h' => h0 ((h.2 w).2 h')
    have h1 : ℓ (w * fun k => (w k)⁻¹) = 1 := by
      have h2 : ℓ ((w * fun k => (w k)⁻¹) - 1) = 0 := by
        rw [h.2]
        filter_upwards [hNonzero] with k hk
        simp [hk]
      rwa [map_sub, map_one, sub_eq_zero] at h2
    rw [map_mul] at h1
    exact eq_inv_of_mul_eq_one_right h1

theorem eventually_eq_of_ultraproduct_map_eq {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type}
    [Field Ω] {ℓ : (∀ k, L k) →+* Ω} (h : IsUltraproductMap 𝒰 ℓ) {w w' : ∀ k, L k} (e : ℓ w = ℓ w') :
    ∀ᶠ k in (𝒰 : Filter ℕ), w k = w' k := by
  have h2 : ℓ (w - w') = 0 := by rw [map_sub, e, sub_self]
  filter_upwards [(h.2 _).1 h2] with k hk
  exact sub_eq_zero.mp hk

theorem zero_mem_filtration_one {L : Type} [Field L] {β : ℕ+ → Set L} (g : IsHomogeneousGauge β) :
    (0 : L) ∈ β 1 := by
  rcases g.total 0 with h | h <;> simpa using h

theorem one_mem_filtration_one {L : Type} [Field L] {β : ℕ+ → Set L} (g : IsHomogeneousGauge β) :
    (1 : L) ∈ β 1 := by
  rcases g.total 1 with h | h <;> simpa using h

theorem neg_one_mem_filtration_one {L : Type} [Field L] {β : ℕ+ → Set L} (g : IsHomogeneousGauge β) :
    (-1 : L) ∈ β 1 := by
  rcases g.total (-1) with h | h <;> simpa using h

theorem ultraproduct_bound_step : UltraproductBoundStep := by
  intro _ 𝒰 L _ Ω _ ℓ β h g
  let B : Set Ω := {x | ∃ w, ℓ w = x ∧ ∃ N, ∀ᶠ k in (𝒰 : Filter ℕ), w k ∈ β k N}
  have key : ∀ w, ℓ w ∈ B ↔ ∃ N, ∀ᶠ k in (𝒰 : Filter ℕ), w k ∈ β k N := by
    intro w
    constructor
    · rintro ⟨w', e, N, hN⟩
      refine ⟨N, ?_⟩
      filter_upwards [hN, eventually_eq_of_ultraproduct_map_eq h e] with k hk hk'
      rwa [← hk']
    · rintro ⟨N, hN⟩
      exact ⟨w, rfl, N, hN⟩
  let O : ValuationSubring Ω :=
    { carrier := B
      zero_mem' := ⟨0, map_zero ℓ, 1, .of_forall fun k => zero_mem_filtration_one (g k)⟩
      one_mem' := ⟨1, map_one ℓ, 1, .of_forall fun k => one_mem_filtration_one (g k)⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, M, hM⟩ ⟨b, rfl, N, hN⟩
        refine ⟨a + b, map_add ℓ a b, 2 * M * N, ?_⟩
        filter_upwards [hM, hN] with k h1 h2
        exact (g k).add M N _ h1 _ h2
      mul_mem' := by
        rintro _ _ ⟨a, rfl, M, hM⟩ ⟨b, rfl, N, hN⟩
        refine ⟨a * b, map_mul ℓ a b, M * N, ?_⟩
        filter_upwards [hM, hN] with k h1 h2
        exact (g k).mul M N _ h1 _ h2
      neg_mem' := by
        rintro _ ⟨a, rfl, N, hN⟩
        refine ⟨-a, map_neg ℓ a, N, ?_⟩
        filter_upwards [hN] with k h1
        simpa using (g k).mul 1 N _ (neg_one_mem_filtration_one (g k)) _ h1
      mem_or_inv_mem' := by
        intro x
        obtain ⟨w, rfl⟩ := h.1 x
        have ht : ∀ᶠ k in (𝒰 : Filter ℕ), w k ∈ β k 1 ∨ (w k)⁻¹ ∈ β k 1 :=
          .of_forall fun k => (g k).total _
        rcases Ultrafilter.eventually_or.mp ht with h1 | h1
        · exact Or.inl ⟨w, rfl, 1, h1⟩
        · right
          show (ℓ w)⁻¹ ∈ B
          rw [← ultraproduct_map_inv2 h]
          exact (key _).2 ⟨1, h1⟩ }
  refine ⟨O, fun w => key w, ?_⟩
  intro n
  cases n with
  | zero => exact ⟨0, by simp, 1, .of_forall fun k => zero_mem_filtration_one (g k)⟩
  | succ n =>
    refine ⟨fun k => (((n + 1 : ℕ) : L k))⁻¹, ?_, ⟨n + 1, n.succ_pos⟩,
      .of_forall fun k => (g k).inv ⟨n + 1, n.succ_pos⟩⟩
    rw [ultraproduct_map_inv2 h]
    congr 1
    exact map_natCast ℓ (n + 1)

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
