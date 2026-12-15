/- Reading edition
Combines exact weight, sector substitutions and derivative divisibility to obtain an
auxiliary polynomial satisfying both slot degree bounds and vanishing conditions at three
places.
-/

import P.AuxiliaryPolynomials.W.WittEvaluationWeightFiltration
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

open MvPolynomial
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.SectorVanishing

namespace ArithmeticCore.AuxiliaryPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem exact_weight_eq_sum_slot_weights {P : CoordPolynomial K (constantDepth 2 (m + 1))} {N : ℕ}
    (hPN : P ∈ exactWeight p _ K 1 N) {a : WittMultiIndex (constantDepth 2 (m + 1))} (ha : a ∈ P.support) :
    (N : ℝ) = indexWeight p (indicatorWeight2 {0}) a + indexWeight p (indicatorWeight2 {1}) a := by
  rw [← mem_exactWeight_iff.1 hPN a ha]
  simp [indexWeight_eq_sum, indicatorWeight2, Fin.sum_univ_two]

private theorem frame_subst_sector_zero (P : CoordPolynomial K (constantDepth 2 (m + 1))) :
    wittMatrixSubstitution p K m (sectorMatrix (WittVector p K) 0) P = P := by
  rw [wittMatrixSubstitution, show sectorMatrix (WittVector p K) 0 = 1 from rfl, WittAuxiliary.arithmeticAction_one_apply,
      ev_witt_variables]

private theorem frame_subst_sector_one_eq_rename (P : CoordPolynomial K (constantDepth 2 (m + 1))) :
    wittMatrixSubstitution p K m (sectorMatrix (WittVector p K) 1) P =
      rename (SevenSlotEmbedding.mapCoordIndex (dep := constantDepth 2 (m + 1)) Fin.rev fun _ => rfl) P := by
  have huni : wittVariables p (constantDepth 2 (m + 1)) K =
      ![wittVariables p (constantDepth 2 (m + 1)) K 0, wittVariables p (constantDepth 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : WittAuxiliary.act2 (sectorMatrix (WittVector p K) 1) (wittVariables p (constantDepth 2 (m + 1)) K) =
      fun k => wittVariables p (constantDepth 2 (m + 1)) K (Fin.rev k) := by
    rw [huni, action_sectorMatrix]
    funext k; fin_cases k <;> rfl
  rw [wittMatrixSubstitution, hact, SevenSlotEmbedding.ev_genericWitt_eq_rename]

private theorem second_weight_ge_of_swap {P : CoordPolynomial K (constantDepth 2 (m + 1))} {γ : ℝ}
    (hP : wittMatrixSubstitution p K m (sectorMatrix (WittVector p K) 1) P ∈ weightAtLeast p _ K (indicatorWeight2 {0}) γ)
    {a : WittMultiIndex (constantDepth 2 (m + 1))} (ha : a ∈ P.support) : γ ≤ indexWeight p (indicatorWeight2 {1}) a := by
  have hinj :
      Function.Injective (SevenSlotEmbedding.mapCoordIndex (dep := constantDepth 2 (m + 1)) Fin.rev fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : CoordIndex (constantDepth 2 (m + 1)) => x.1) hvw
    simp only [SevenSlotEmbedding.mapCoordIndex, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (Fin.rev_injective h1.1) h1.2)
  rw [frame_subst_sector_one_eq_rename] at hP
  have hmem := mem_weightedDegGeOne.1 hP _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [SevenSlotEmbedding.indexWeight_mapDomain_reindex] at hmem
  have hω : (fun k => indicatorWeight2 {(0 : Fin 2)} (Fin.rev k)) = indicatorWeight2 {1} := by
    funext k; fin_cases k <;> simp [indicatorWeight2]
  rwa [hω] at hmem

private theorem eval_power_product_frame_subst (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ)
    (Q : CoordPolynomial K (constantDepth 2 (m + 1))) :
    ev K _ (wittSubstFamily p K m e) (wittMatrixSubstitution p K m B' Q) = ev K _ (WittAuxiliary.act2 B'
        (wittSubstFamily p K m e)) Q := by
  rw [wittMatrixSubstitution, ev_map_eq (ev K _ (wittSubstFamily p K m e))]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  rw [CoordinateFamily.map, WittAuxiliary.map_arithmeticAction]
  exact WittAuxiliary.truncate_arithmeticAction_congr B' (fun i => truncate_map_ev_genericWitt (wittSubstFamily p K m e) i) l

private theorem local_jet_eq_sector_action (v : Fin 3) (e : ℕ) :
    localJetTuple p K m v e = WittAuxiliary.act2 (sectorMatrix (WittVector p K) v) (wittSubstFamily p K m e) := by
  have hWittMapId : ∀ {ι : Type} (z : CoordinateFamily p ι (CoordPolynomial K (constantDepth 3 (m + 1)))),
      CoordinateFamily.map (RingHom.id _) z = z :=
    fun z => by funext l; simp [CoordinateFamily.map, WittVector.map_id]
  have h := map_localJet_eq_action (p := p) (K := K) (m := m) (RingHom.id _) v e
  rwa [hWittMapId, hWittMapId] at h

private theorem le_add_exponent_of_pow_dvd_mul {σ : Type} {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (hdvd : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := hdvd
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left,
      one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

theorem supportToVanishing : auxiliaryPolynomialReduction := by
  intro hex hloc hWittAux p _ K _ _ m D i N T hT hm hi hApply
  obtain ⟨P, hP0, hPN, hPApply⟩ :=
    hex p K m 3 D i N T (sectorMatrix (WittVector p K)) (by norm_num) hT hm hi hApply
  refine ⟨P, hP0, hPN, Fin.forall_fin_two.2 ⟨mem_weightAtMost_iff.2 fun a ha => ?_, mem_weightAtMost_iff.2 fun a ha => ?_⟩,
    fun v e hpe => ?_⟩
  · linarith [exact_weight_eq_sum_slot_weights hPN ha, second_weight_ge_of_swap (hPApply 1).1 ha]
  · linarith [exact_weight_eq_sum_slot_weights hPN ha,
      mem_weightedDegGeOne.1 (hPApply 0).1 a (by rwa [frame_subst_sector_zero])]
  ·
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have hLocal := hloc p K m e _ _ hpe ((hPApply v).2 e he)
    rw [eval_power_product_frame_subst] at hLocal
    refine mem_vanishingConditions_iff.2 fun I b hb => ?_
    have hd := hWittAux p K m (eventual_base_mem (WittVector p K) v) (sectorMatrix (WittVector p K) v) e _ P I
      (sectorMatrix_mul_inverse _ v) hLocal
    rw [local_jet_eq_sector_action] at hb
    have hle := (Nat.cast_le (α := ℝ)).2 (le_add_exponent_of_pow_dvd_mul hd hb)
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    have hSlotDegreeSum : indexWeight p 1 I = ((slotDegree p I 0 : ℝ) + slotDegree p I 1) / (p : ℝ) ^ m := by
      rw [indexWeight_constantDepth, ← slot_degree_add_eq_weight, Nat.cast_add]
    rw [Set.mem_ofPred_eq]
    show ((e : ℝ) - 1) * D - (e + m + 1) * indexWeight p 1 I ≤ (b (parameterCoord m) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq, sub_mul, hSlotDegreeSum, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle
    nlinarith

end ArithmeticCore.AuxiliaryPolynomials
