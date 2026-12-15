/- Reading edition
Combines vanishing polynomial existence with chart and derivative divisibility, using the
identity and coordinate swap sectors to recover bounds on both individual slot weights.
-/

import P.AuxiliaryPolynomials.W.WittPolynomialCertificateChainPart2
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

open MvPolynomial
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.SectorVanishing

namespace ArithmeticCore.AuxiliaryPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem indexWeight_one_eq_add_singletons (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    indexWeight p 1 a = indexWeight p (indicatorWeight2 {0}) a + indexWeight p (indicatorWeight2 {1}) a := by
  simp [indexWeight_eq_sum, indicatorWeight2, Fin.sum_univ_two]

private theorem sector_zero_action_eq_self (P : CoordPolynomial K (constantDepth 2 (m + 1))) :
    wittMatrixSubstitution p K m (sectorMatrix (WittVector p K) 0) P = P := by
  rw [wittMatrixSubstitution, show sectorMatrix (WittVector p K) 0 = 1 from rfl, WittAuxiliary.arithmeticAction_one_apply,
      ev_witt_variables]

private def swapSlots : Fin 2 → Fin 2 := ![1, 0]

private theorem swapSlots_injective : Function.Injective swapSlots := by decide

private theorem sector_one_action_eq_rename (P : CoordPolynomial K (constantDepth 2 (m + 1))) :
    wittMatrixSubstitution p K m (sectorMatrix (WittVector p K) 1) P =
      rename (SevenSlotEmbedding.mapCoordIndex (dep := constantDepth 2 (m + 1)) swapSlots fun _ => rfl) P := by
  have huni : wittVariables p (constantDepth 2 (m + 1)) K = ![wittVariables p (constantDepth 2 (m + 1)) K 0,
      wittVariables p (constantDepth 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : WittAuxiliary.act2 (sectorMatrix (WittVector p K) 1) (wittVariables p (constantDepth 2 (m + 1)) K) =
      fun k => wittVariables p (constantDepth 2 (m + 1)) K (swapSlots k) := by
    rw [huni, action_sectorMatrix]
    funext k; fin_cases k <;> rfl
  rw [wittMatrixSubstitution, hact, SevenSlotEmbedding.ev_genericWitt_eq_rename]

private theorem second_weight_ge_of_swap_vanishing {P : CoordPolynomial K (constantDepth 2 (m + 1))} {γ : ℝ}
    (h : wittMatrixSubstitution p K m (sectorMatrix (WittVector p K) 1) P ∈ weightAtLeast p _ K (indicatorWeight2 {0}) γ)
        {a : WittMultiIndex (constantDepth 2 (m + 1))}
    (ha : a ∈ P.support) : γ ≤ indexWeight p (indicatorWeight2 {1}) a := by
  classical
  have hinj : Function.Injective (SevenSlotEmbedding.mapCoordIndex (dep := constantDepth 2 (m + 1)) swapSlots fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : CoordIndex (constantDepth 2 (m + 1)) => x.1) hvw
    simp only [SevenSlotEmbedding.mapCoordIndex, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (swapSlots_injective h1.1) h1.2)
  rw [sector_one_action_eq_rename] at h
  have hmem := mem_weightedDegGeOne.1 h _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [SevenSlotEmbedding.indexWeight_mapDomain_reindex] at hmem
  have hω : (fun k => indicatorWeight2 {(0 : Fin 2)} (swapSlots k)) = indicatorWeight2 {1} := by
    funext k; fin_cases k <;> simp [indicatorWeight2, swapSlots]
  rwa [hω] at hmem

private theorem eval_power_product_frame_subst (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ) (Q :
    CoordPolynomial K (constantDepth 2 (m + 1))) :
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
    fun z => funext fun l => WittVector.ext fun j => by simp [CoordinateFamily.map]
  have h := map_localJet_eq_action (p := p) (K := K) (m := m) (RingHom.id _) v e
  rw [hWittMapId, hWittMapId] at h
  exact h

private theorem le_add_of_pow_dvd {σ : Type} [DecidableEq σ] {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (h : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := h
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left, one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

theorem supportToVanishing : auxiliaryPolynomialReduction := by
  intro hex hloc hDerivative p _ K _ _ m D i N T hT hm hi hApply
  obtain ⟨P, hP0, hPN, hPApply⟩ := hex p K m 3 D i N T (sectorMatrix (WittVector p K)) (by norm_num) hT hm hi hApply
  refine ⟨P, hP0, hPN, fun j => mem_weightAtMost_iff.2 fun a ha => ?_, fun v e hpe => ?_⟩
  ·
    have hsum := indexWeight_one_eq_add_singletons (p := p) a
    rw [mem_exactWeight_iff.1 hPN a ha] at hsum
    fin_cases j
    · have h1 := second_weight_ge_of_swap_vanishing (hPApply 1).1 ha
      show indexWeight p (indicatorWeight2 {0}) a ≤ _
      linarith
    · have h0 := mem_weightedDegGeOne.1 (hPApply 0).1 a (by rwa [sector_zero_action_eq_self])
      show indexWeight p (indicatorWeight2 {1}) a ≤ _
      linarith
  ·
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have hRecover := (hPApply v).2 e he
    have hPointMem := hloc p K m e _ _ hpe hRecover
    rw [eval_power_product_frame_subst] at hPointMem
    refine mem_vanishingConditions_iff.2 fun I b hb => ?_
    have hd := hDerivative p K m (eventual_base_mem (WittVector p K) v) (sectorMatrix (WittVector p K) v) e _ P I
      (sectorMatrix_mul_inverse _ v) hPointMem
    rw [local_jet_eq_sector_action] at hb
    have hle := le_add_of_pow_dvd hd hb
    have hle' := (Nat.cast_le (α := ℝ)).2 hle
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hSlotDegreeSum : indexWeight p 1 I = ((slotDegree p I 0 : ℝ) + slotDegree p I 1) / (p : ℝ) ^ m := by
      rw [indexWeight_eq_sum, Fin.sum_univ_two]
      field_simp
      simp only [constantDepth, Pi.one_apply, pow_succ]
      ring
    have hSlotAdd : (0 : ℝ) ≤ (slotDegree p I 0 : ℝ) + slotDegree p I 1 := by positivity
    show (_ : ℝ) ≤ _
    rw [le_div_iff₀ hq, sub_mul, hSlotDegreeSum, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle'
    nlinarith

end ArithmeticCore.AuxiliaryPolynomials
