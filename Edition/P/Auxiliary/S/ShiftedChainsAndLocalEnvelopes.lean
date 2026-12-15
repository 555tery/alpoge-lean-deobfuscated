/- Reading edition
Bounds sums of relative measures along increasing chains by a shifted join and constructs
an envelope realizing the difference of two scheme functionals.
-/

module

public import P.Auxiliary.C.ColumnChainSubgradientBounds
public import P.Auxiliary.L.LocalModelsAtPrimes

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalEnvelopeEstimates
open SubmoduleModel SubmoduleModel.Sub

section Closed
variable {T : Closed2} {ρ : Type} [Fintype ρ]

theorem mapVector_mem (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.mapVector v ∈ T.C ρ := T.mapMem _ U h

theorem base_pow_mem_closed : T.o ∈ T.C Unit := by
  have h : T.o.pow Unit ∈ T.C Unit := Closed2.base_pow_mem_closed
  rwa [pow_unit] at h

theorem tensorPow_mapVector (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.scale2 t (U.mapVector v) = (T.scale2 t U).mapVector v := Closed2.shift_map t _ h

theorem rel_joinShiftedUnit_eq_shifted_rel {P P' V : T.Sub ρ} (hP : T.isIntegralSaturated P) (hP' :
    T.isIntegralSaturated P') (hV : V ∈ T.C ρ) (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hTheta13 : 0 ≤ ϑ) : T.rel P' (T.joinShiftedUnit ϑ (P ⊔ V)) =
      T.rel (T.scale2 φ P') (P ⊔ (T.scale2 φ V ⊔ T.scale2 (φ + ϑ) (T.o.pow ρ))) := by
  have ho : T.o.pow ρ ∈ T.C ρ := Closed2.base_pow_mem_closed
  have hCellMem := T.tensorPow_mem ϑ _ ho
  have hSupMem : P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX : T.scale2 φ V ⊔ T.scale2 (φ + ϑ) (T.o.pow ρ) ≤ T.scale2 φ (T.o.pow ρ) :=
    sup_le ((Closed2.shift_le_shift_iff φ hV ho).2 hVo) (Closed2.shift_antitone (by linarith) ho)
  have e : (P ⊔ (T.scale2 φ V ⊔ T.scale2 (φ + ϑ) (T.o.pow ρ))) ⊓ T.scale2 φ (T.o.pow ρ) = T.scale2 φ (T.joinShiftedUnit ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, Closed2.joinShiftedUnit, Closed2.shift_sup φ hSupMem hCellMem,
      Closed2.shift_sup φ hP.1 hV, Closed2.shift_add5 φ ϑ ho]
    ac_rfl
  have hle : T.scale2 φ P' ≤ T.scale2 φ (T.o.pow ρ) := (Closed2.shift_le_shift_iff φ hP'.1 ho).2 hP'.2.1
  have hShiftSupMem : T.joinShiftedUnit ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem hSupMem hCellMem
  rw [← Closed2.rel_tensor_self φ hP'.1 hShiftSupMem, ← e]
  refine T.toMeasuredSystem.rel_eq_of_inf_eq ?_
  rw [inf_comm _ (T.scale2 φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]

def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.scale2 (ϑ * ((i : ℕ) + 1)) (V i)) ⊔ T.scale2 (ϑ * (n + 1)) (T.o.pow ρ)

theorem sum_rel_le_rel_low {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.isIntegralSaturated (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ) (hVLeNext : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (hTheta13 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.scale2 (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.joinShiftedUnit ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ T.C ρ := Closed2.base_pow_mem_closed
  have hVo : ∀ i, V i ≤ T.o.pow ρ := fun i => (hVLeNext i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A : ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k + 1)).sup fun i => T.scale2 (ϑ * i) (P i)
  have hA : Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up : ∀ i : Fin n, A i ≤ P i ⊔ (T.scale2 (ϑ * ((i : ℕ) + 1)) (V i) ⊔
      T.scale2 (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ)) := fun i => by
    have hTensorPowLe : ∀ m : ℕ, (i : ℕ) < m → T.scale2 (ϑ * (m + 1)) (T.o.pow ρ) ≤ T.scale2 (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ) :=
      fun m hm => Closed2.shift_antitone (by
        have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (hTensorPowLe n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.pow_le_pow_of_le _ (by positivity) _ (hV k)).trans ((hVLeNext k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((Closed2.shift_le_shift_iff _ (hV k) ho).2 (hVo k)).trans (hTensorPowLe k h)))
    · exact (T.pow_le_pow_of_le _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term : ∀ i : Fin n, T.rel (P (i + 1)) (T.joinShiftedUnit ϑ (P i ⊔ V i)) ≤ T.rel (A (i + 1)) (A i) := fun i => by
    rw [rel_joinShiftedUnit_eq_shifted_rel (hP i) (hP (i + 1)) (hV i) (hVo i) (φ := ϑ * ((i : ℕ) + 1)) (by positivity) hTheta13]
    refine (T.toMeasuredSystem.rel_anti_right _ (up i)).trans (T.toMeasuredSystem.rel_mono_left (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k : ℕ => T.scale2 (ϑ * k) (P k)) (Finset.self_mem_range_succ (i + 1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i : Fin n, T.rel (A (i + 1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i + 1)) (A i)), sum_rel_succ_eq_rel T.toMeasuredSystem hA]
    _ ≤ T.rel (N ⊔ B) N := (T.toMeasuredSystem.rel_anti_right _ le_sup_left).trans <| T.toMeasuredSystem.rel_mono_left
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.toMeasuredSystem.rel_sup_left_comm B N

theorem mapVector_frobeniusLift_le {M : FiniteRankModel.{0} ℚ} (b : PlaceEmbedding M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.placeImage U).mapVector v ≤ b.placeImage (U.mapVector fun j => (v j : ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : Full2} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem J_eq_integratedStepDimension {s : Scheme2 CoordSlot ρ κ} (hs : s.IsStandard PartitionPath.IsAdapted2) : Z.J s =
    integratedStepDimension s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (integrated_column_dimension_eq_integral Z.F s)

include hℓ in
theorem exists_tower_bound_with_rel_eq {s : Scheme2 CoordSlot ρ κ} (hs : s.IsStandard PartitionPath.IsAdapted2) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.scale2 (-a) (D.placeEmbedding.placeImage (towerSpan s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (span_bounded_elements_eq_top s.v fun i => D.R.T.scale2 (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have hVSpec : HasStandardBasisColumns s.v := hs.2
  have hrk : (fun a => D.R.T.growthRate (D.placeEmbedding.placeImage (towerSpan s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ : ℝ) else 0) = normalizedStepDimension s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [integrand_eq_dim_sub_rank, (D.placeEmbedding.pure _).2]
  obtain ⟨B, hBSpec, hB, hvol⟩ := Closed2.exists_lub_volume_eq_integral
    (A := fun a => D.placeEmbedding.placeImage (towerSpan s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.placeEmbedding.pure _).1)
    (fun _ _ h => D.placeEmbedding.placeImage.monotone (antitone_shifted_span s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact integrable_centered_column_dim Z.rep.mass hVSpec _ _)
  have hImageMemB := fun a => hB.2.1 _ ⟨a, rfl⟩
  have hUMemLattice : ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.U_mem_lattice (hs.1 i)
  have hn := D.R.T.toMeasuredLattice.combine_mem (rightInvertible_of_basis_columns hVSpec) fun i =>
      Closed2.shift_mem_lattice (-s.β i) (hUMemLattice i)
  have hle : (span_bounded_elements_eq_top s.v fun i => D.R.T.scale2 (-s.β i) (D.R.U (s.x i))) ≤ B := shift_span_le fun i => by
    have hU := D.R.T.closure3 _ (hUMemLattice i)
    have hsup := D.R.isClosedLUB_shifted_upper_rays finite_support_chain_closure (Z.model.nestedBound_at_prime
        hℓ).additionLawsExistIff (Z.adapted_delta_condition_of_realization hℓ D.R) (hs.1 i)
    have hB' := D.R.T.tensorPow_mem (s.β i) _ hB.1
    have h₁ : D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.scale2 (s.β i) B).comap2 (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.inf_comap _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (map_le_iff_le_comap2.1 ?_)
      have hb := (D.placeEmbedding.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.placeEmbedding.pure (towerSpan s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))).1.1
      have h₂ : (D.placeEmbedding.placeImage ((Z.F (s.x i)).step a)).mapVector (fun j => s.v j i) ≤
          D.placeEmbedding.placeImage (towerSpan s.v (fun i => Z.F (s.x i)) s.β (a + s.β i)) := by
        refine (mapVector_frobeniusLift_le D.placeEmbedding _ _).trans (D.placeEmbedding.placeImage.monotone ?_)
        simpa only [add_sub_cancel_right] using column_step_le_shifted_span s.v (fun i => Z.F (s.x i)) s.β (a + s.β i) i
      calc mapVector (fun j => s.v j i) (D.R.T.scale2 (-a) (D.R.upperRay (s.x i) a))
          = D.R.T.scale2 (-a) ((D.placeEmbedding.placeImage ((Z.F (s.x i)).step a)).mapVector fun j => s.v j i) := by
            rw [tensorPow_mapVector _ _ hb, D.step_eq_of_adapted _ _ (hs.1 i)]
        _ ≤ D.R.T.scale2 (-a) (D.placeEmbedding.placeImage (towerSpan s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))) :=
            (Closed2.shift_le_shift_iff _ (mapVector_mem _ hb) hS).2 h₂
        _ = D.R.T.scale2 (s.β i) (D.R.T.scale2 (-(a + s.β i)) _) := by
            rw [← Closed2.shift_add5 _ _ hS]
            congr 1
            ring
        _ ≤ _ := (Closed2.shift_le_shift_iff _ (D.R.T.tensorPow_mem _ _ hS) hB.1).2 (hImageMemB _)
    have h₃ : (D.R.U (s.x i)).mapVector (fun j => s.v j i) ≤ D.R.T.scale2 (s.β i) B := map_le_iff_le_comap2.2 (h₁.trans inf_le_right)
    rw [← tensorPow_mapVector _ _ hU]
    refine ((Closed2.shift_le_shift_iff _ (mapVector_mem _ hU) hB').2 h₃).trans_eq ?_
    rw [← Closed2.shift_add5 _ _ hB.1, neg_add_cancel, Closed2.shift_zero hB.1]
  refine ⟨B, hImageMemB, ?_⟩
  have hidx := Closed2.stepIndex_eq_volume_sub hBSpec hn
  rw [Closed2.stepIndex, D.R.T.rel_eq_zero_of_le hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← integratedStepDimension,
    ← J_eq_integratedStepDimension hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B hBSpec).1, (D.R.T.fin _ hn).2⟩) (D.R.T.toMeasuredSystem.rel_triangle _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]

end LocalEnvelopeEstimates
end AuxiliaryTheory
