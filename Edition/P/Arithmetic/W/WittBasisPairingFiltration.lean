/- Reading edition
Places scaled Witt basis pairings in an evaluated filtration of degree linear in p and
factors pivot pairings through a pth power for sufficiently large primes.
-/

module
public import P.Arithmetic.S.ScaledTablesTracePolynomials
public import P.Arithmetic.F.FrobeniusEntriesInEvaluatedFiltration
import all P.Arithmetic.F.FrobeniusEntriesInEvaluatedFiltration

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo ArithmeticCore.V.Vojta
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {ψ φ A : Type} [CommRing A] {t : ChartPairTables s ψ φ A} {c : ChartPairSelection s ψ φ}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
include hG

theorem ChartPairTables.Valid2.scaled_basis_pairing_mem_filtration (h : t.Valid2 c) (hT : ChartTreeHypotheses) (hs : s.PolynomialSizeBound (G^[i] b))
    (hIndexWeightEq : t.PolynomialSizeBound (trivialSize A) (G^[i] b)) :
    ∃ k ≤ G^[i + 15] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j j' : WeightedBasisIndex s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∀ C : ∀ x : WittPoint p A, WittChartRealization t.base x,
        residueEvaluation p (t.small c f) ^ p *
          residueEvaluation p (t.classes.scale f (.inl j) ^ m * t.classes.scale f (.inl j')) *
          (fun x => (C x).basisPairing j j' m) ∈ weightedLevel p (t.selectiveStack c (.inr f)) (k * p) := by
  classical
  obtain ⟨D, hDBound2, hD⟩ := ScaledChartTables.Valid2.exists_trace_polynomials hG h.base h.classes hIndexWeightEq.classes
  have hr : Fintype.card (Fin s.β.r) ≤ G^[i] b := by rw [Fintype.card_fin]; exact hs.branch.values
  have hpd : s.σ.chartDegree2 * s.β.d ≤ G^[i + 4] b :=
    hG.val_prod_le_add (hs.model.plane_degree_le_iterate hG) (hG.up hs.branch.degree (by omega))
  have hsq : 20 * Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 4] b := by
    have h2 : Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 3] b := by rw [sq]; exact hG.up (hG.val_prod_le_add hr hr) (by omega)
    exact hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) h2
  have hFourDLe : 4 * D ≤ G^[i + 6] b := hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 3) (by norm_num)) hDBound2
  have hk : s.σ.chartDegree2 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1 ≤ G^[i + 15] b := by
    have e1 := hG.val_add_le hpd hsq
    have e2 := hG.val_add_le e1 (hG.le_iterate_add_two_of_le_thousand2 (i := i + 3) (by norm_num : 3 ≤ 1000))
    have e3 := hG.val_add_le e2 (hG.up hFourDLe (by omega))
    exact hG.up (hG.add_one_le_iterate_succ e3) (by omega)
  refine ⟨s.σ.chartDegree2 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1, hk,
    fun p _ hkp f j₁ j₂ m hm C => ?_⟩
  have hp : s.σ.chartDegree2 * s.β.d < p := by omega
  have hDegAux3 : 4 ≤ j₁.1.1 := (Finset.mem_Icc.1 j₁.1.2).1
  have hmp : m ≤ p + 1 := by nlinarith
  have hOff2 : t.small c f ∈ t.selectiveStack c (.inr f) := Set.mem_insert _ _
  have hClosed4 : t.classes.selectiveStack c.toLineSelection t.base f ⊆ t.selectiveStack c (.inr f) := fun z hz =>
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl hz)))
  choose res hres hFiberSum using fun x => exists_residue_trace_formula (k := PrimeCoordinates.PrimeFieldClosure p)
    (WittChartRealization.reducedLineCoord_separating (C x) h.base)
  set sc : WittPoint p A → ExtendedBasisIndex s.σ.g → PrimeCoordinates.PrimeFieldClosure p := fun x => (t.classes.filtrationRingMap x.residueMap8).scale f
  have hinj : ∀ x : WittPoint p A, Function.Injective fun l => (x (t.base.value2 l)).coeff 0 := fun x =>
    ((h.base.map x.residueMap8).branch_conditions (C x).saturated_of_lift_base).injective
  have hDivBound : ∀ q ∈ c.vertices f,
      (fun x : WittPoint p A => Difference.differenceRatio (fun l => (x (t.base.value2 l)).coeff 0) q) ∈
        (wittWeightedFiltration p (t.selectiveStack c (.inr f))).level 1 := by
    intro q hq
    have he : (fun x : WittPoint p A => Difference.differenceRatio (fun l => (x (t.base.value2 l)).coeff 0) q) =
        residueEvaluation p (t.base.ratio_const_of_sq_eq q) := by
      funext x
      have e := ChartBranchData.branch_ratio_eq_of_ne (h.base.map x.residueMap8).branch (c.ne_of_mem f q hq)
      rw [ChartBranchData.quadruple_expression_map] at e
      exact e.symm
    rw [he]
    exact liftToZero_mem_evaluatedFiltration (Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))))
  have hUpperBound7 : residueEvaluation p (t.small c f) ^ p ∈ (wittWeightedFiltration p (t.selectiveStack c (.inr f))).level p := by
    have hPowBound8 := pow_mem_weighted_level (liftToZero_mem_evaluatedFiltration (p := p) hOff2) p
    rw [mul_one] at hPowBound8
    exact hPowBound8
  have hRecover : ∀ (T : Finset (Fin s.β.r)) (i' j' : Fin s.β.r), Difference.GaussianRayAgreement (c.vertices f) T i' j' →
      ∃ G ∈ Difference.polynomialLevel (wittWeightedFiltration p (t.selectiveStack c (.inr f))) (D * (m + 2)), ∀ x : WittPoint p A,
        (C x).weightedTraceEntry (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
            algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)⟮(C x).reducedLineCoord⟯
              ((x (t.base.value2 j')).coeff 0 - (x (t.base.value2 i')).coeff 0) ^ (p + 1) *
            aeval ((AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) (C x).reducedLineCoord -
                algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)⟮(C x).reducedLineCoord⟯ ((x (t.base.value2 i')).coeff 0)) /
                algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)⟮(C x).reducedLineCoord⟯
                  ((x (t.base.value2 j')).coeff 0 - (x (t.base.value2 i')).coeff 0))
              (Difference.factorProduct2 (Difference.differenceRatio fun l => (x (t.base.value2 l)).coeff 0) T i' j') ^ (p + 1) =
          aeval ((AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) (C x).reducedLineCoord -
                algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)⟮(C x).reducedLineCoord⟯ ((x (t.base.value2 i')).coeff 0)) /
                algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)⟮(C x).reducedLineCoord⟯
                  ((x (t.base.value2 j')).coeff 0 - (x (t.base.value2 i')).coeff 0))
            (G.map (Pi.evalRingHom (fun _ => PrimeCoordinates.PrimeFieldClosure p) x)) := by
    intro T i' j' hc
    let v : MarkedBranchSet (Fin s.β.r) := ⟨(T, i', j'), hc.1, hc.2.1, hc.2.2.1⟩
    obtain ⟨Q, hQ, hIdealEq2⟩ := hD p f (.inr v) (c.vertexMemLines f v hc) (Pi.single (.inl j₁) m + Pi.single (.inl j₂) 1)
    rw [sum_single_add_single_one] at hQ
    refine ⟨Q, weightFiltration_mono2 hClosed4 hQ, fun x => ?_⟩
    have hQx := hIdealEq2 x (C x).saturated_of_lift_base
    rw [prod_pow_single_add_single_one] at hQx
    exact (C x).weightedTraceEntry_mul_eq_aeval h.base (sc x) hm v hQx rfl rfl
  have key := hT.fieldCase p (PrimeCoordinates.PrimeFieldClosure p) (Fin s.β.r) (WittPoint p A) (wittWeightedFiltration p (t.selectiveStack c (.inr f)))
    (fun l x => x (t.base.value2 l)) (fun x => (PrimeCoordinates.PrimeFieldClosure p)⟮(C x).reducedLineCoord⟯)
    (fun x => AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) (C x).reducedLineCoord)
    (fun x => (C x).weightedTraceEntry (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m) res
    (residueEvaluation p (t.small c f) ^ p) (c.vertices f) (D * (m + 2)) hinj hres hDivBound hUpperBound7
    (fun i' j' hij => h.small_pow_mul_logDeriv_mem hT p f hij) hRecover Finset.univ c.root (c.pairModel_property f)
  have heq : residueEvaluation p (t.small c f) ^ p *
      residueEvaluation p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) *
        (fun x => (C x).basisPairing j₁ j₂ m) = fun x => (residueEvaluation p (t.small c f) ^ p) x *
          ∑ l ∈ Finset.univ, res x ((x (t.base.value2 l)).coeff 0)
            ((C x).weightedTraceEntry (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
              aeval (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) (C x).reducedLineCoord)
                (Difference.wittChartPolynomial p (x (t.base.value2 l)) - Difference.wittChartPolynomial p (x (t.base.value2 c.root)))) := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc]
    congr 1
    have hu : residueEvaluation p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) x =
        sc x (.inl j₁) ^ m * sc x (.inl j₂) := by
      change x.residueMap8 _ = _
      rw [map_mul, map_pow]
      rfl
    rw [hu]
    exact (C x).frobeniusEntry_eq_residue_sum h.base hp (hFiberSum x) _ hm c.root
  rw [heq]
  refine weighted_level_mono subset_rfl ?_ key
  have h1 : D * (m + 2) ≤ 4 * D * p := by
    have hHalfBound : m + 2 ≤ 4 * p := by omega
    calc D * (m + 2) ≤ D * (4 * p) := Nat.mul_le_mul_left D hHalfBound
      _ = 4 * D * p := by ring
  have h2 : (20 * Fintype.card (Fin s.β.r) ^ 2 + 3) * p + 4 * D * p ≤
      (s.σ.chartDegree2 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1) * p := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right p (by omega)
  omega

theorem ChartPairTables.Valid2.pivot_pairing_eq_pow_mul_filtered (h : t.Valid2 c) (hT : ChartTreeHypotheses) (hs : s.PolynomialSizeBound (G^[i] b))
    (hc : c.PolynomialSizeBound (G^[i] b)) (hIndexWeightEq : t.PolynomialSizeBound (trivialSize A) (G^[i] b)) :
    ∃ k ≤ G^[i + 20] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j : WeightedBasisIndex s.σ.g) (m : ℕ),
      4 * (8 * s.σ.g - 8) < j.1.1 → 4 * (8 * s.σ.g - 8) * m + j.1.1 = p + 1 →
      ∀ C : ∀ x : WittPoint p A, WittChartRealization t.base x, ∃ r ∈ weightedLevel p (t.selectiveStack c (.inr f)) (k * p),
        (fun x => (C x).basisPairing c.pivotIndex2 j m) = residueEvaluation p (t.convolveMatrix c (.inr f)) ^ p * r := by
  classical
  obtain ⟨k₀, hUpperBound18, hk₀⟩ := h.scaled_basis_pairing_mem_filtration hG hT hs hIndexWeightEq
  have hgBound6 : 16 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
    hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) (eight_genus_sub_eight_le_iterate hG hs.model.genus2)
  have hk : k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3 ≤ G^[i + 20] b := by
    have e1 := hG.val_add_le hUpperBound18 (hG.up hgBound6 (by omega))
    have e2 := hG.val_add_le e1 (hG.up hc.gradingScaleHom (by omega))
    exact hG.up (hG.val_add_le e2 (hG.le_iterate_add_two_of_le_thousand2 (i := i + 15) (by norm_num : 3 ≤ 1000))) (by omega)
  refine ⟨k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3, hk, fun p _ hkp f j m hj hm C => ?_⟩
  have hJLe4 : j.1.1 ≤ 8 * (8 * s.σ.g - 8) + 2 := (Finset.mem_Icc.1 j.1.2).2
  have hS := hk₀ p (by omega) f c.pivotIndex2 j m hm C
  rw [h.reduce_unit_pivot_row f, h.weightRange f j hj] at hS
  set N := (8 * s.σ.g - 8) * m with hN
  have hm' : 4 * N + j.1.1 = p + 1 := by rw [hN, ← mul_assoc]; exact hm
  set e := c.ε f
  set r' := 8 * N - c.A - p
  have hsum : 8 * N = p + r' + c.A := by omega
  have hq5 : t.base.scale33 ^ e ∈ t.selectiveStack c (.inr f) :=
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _))))
  refine ⟨residueEvaluation p (t.base.scale33 ^ e) ^ r' * (residueEvaluation p (t.small c f) ^ p *
    residueEvaluation p ((t.base.q ^ (8 * (8 * s.σ.g - 8) * e)) ^ m * t.base.scale33 ^ (c.A * e)) *
      fun x => (C x).basisPairing c.pivotIndex2 j m), ?_, ?_⟩
  · have h1 := mul_mem_weighted_level (pow_mem_weighted_level (liftToZero_mem_evaluatedFiltration (p := p) hq5) r') hS
    refine weighted_level_mono subset_rfl ?_ h1
    have hCube : r' ≤ 3 * p := by omega
    nlinarith
  · have hu : residueEvaluation p (t.small c f) * residueEvaluation p (t.large c f) = 1 := by
      rw [← map_mul, h.small_mul_large_eq_one, map_one]
    have hq : residueEvaluation p t.base.q * residueEvaluation p t.base.scale33 = 1 := by
      rw [← map_mul, h.base.mulInvQ, map_one]
    have hExp : 8 * (8 * s.σ.g - 8) * e * m = e * (p + r' + c.A) := by rw [← hsum, hN]; ring
    simp only [ChartPairTables.convolveMatrix, map_mul, map_pow, ← pow_mul, hExp]
    calc (fun x => (C x).basisPairing c.pivotIndex2 j m) =
        (residueEvaluation p (t.small c f) * residueEvaluation p (t.large c f)) ^ p *
          (residueEvaluation p t.base.q * residueEvaluation p t.base.scale33) ^ (e * (p + r' + c.A)) *
            fun x => (C x).basisPairing c.pivotIndex2 j m := by rw [hu, hq, one_pow, one_pow, one_mul, one_mul]
      _ = _ := by ring

end ArithmeticCore.FrobeniusProjectiveFiltration
