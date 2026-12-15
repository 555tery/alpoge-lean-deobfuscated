/- Reading edition
Transfers validity of line class charts and chart pair tables between ring maps satisfying
a stage condition under polynomial size bounds.
-/

module
public import P.Arithmetic.S.StageIndexChartValidity
public import P.Arithmetic.T.TableCompatibilityUnderRingMaps
public import P.Arithmetic.A.ArithmeticValidityStageTransfer
public import P.Arithmetic.S.SizeBoundsForSelectiveStacks
public import P.Arithmetic.C.ChartPairTableDescentAndUnits

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : RingSize2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {s : WeightedBasisSetup} {ψ φ : Type}
include hG

theorem BoundedKernelInclusion.line_class_chart_valid_of_stage (h : BoundedKernelInclusion ν (G^[i + 80] b) π ρ) (hs : s.PolynomialSizeBound (G^[i] b)) {c : LineClassSelection s φ}
    (hc : c.PolynomialSizeBound (G^[i] b)) {t : LineClassChart s φ R} (ht : t.PolynomialSizeBound ν (G^[i] b))
    (H : (t.filtrationRingMap ρ).Valid2 c) : (t.filtrationRingMap π).Valid2 c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have hε : ∀ f, 8 * c.ε f ≤ G^[i + 2] b := fun f => hG.le_iterate_add_two_of_le_thousand2 (by have := c.epsilon_le_one_hundredth f; omega)
  have hq : ∀ f, ν.size (t.base.scale33 ^ (8 * c.ε f)) ≤ G^[i + 3] b := fun f =>
    ν.twice_pow_le hG (hG.up ht.base.scale33 (by omega)) (hε f)
  refine ⟨(h.dropUnit hG (i := i + 60) (by omega)).valid_map_of_stageIndex hG hs ht.base H.base,
    h.valid_tables_transfer hG hs ht.base ht.classes H.classes, fun f => ?_, fun f a => ?_, fun f k hk hk' => ?_,
    fun f a => ?_⟩
  · show π _ = 1
    rw [← map_one π]
    exact key _ _ (hG.up (ht.classes.scale f _) (by omega)) (ν.one_le_bound3 hG) (by rw [map_one]; exact H.scaleInrTrue f)
  · show π _ * π _ = π _ ^ _
    rw [← map_mul, ← map_pow]
    refine key _ _ (hG.up (ν.val_prod_le_add hG (ht.quotient f a) (ht.classes.scale f _)) (by omega))
      (hG.up (hq f) (by omega)) ?_
    rw [map_mul, map_pow]
    exact H.thetaMulScale f a
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.epsilon_le_one_hundredth f)).trans (by rw [mul_one]; exact hc.gradingScaleHom)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.twice_pow_le hG ht.base.scale33 hA) (by omega)) ?_
    rw [map_pow]
    exact H.weightRange f k hk hk'
  · have hcard : (Finset.univ : Finset (Fin (weightSpaceDimension s.σ.g 4))).card ≤ G^[i + 6] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact weightSpaceDimension_le_iterate hG (i := i + 2) (hG.up hs.model.genus2 (by omega)) (hG.le_iterate_add_two_of_le_thousand2 (by norm_num))
    have hx : ν.size (∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.hIntIndicator f l a)).coeff (c.index f l)) ≤
        G^[i + 7] b :=
      ν.val_sum_le_log_card hG hcard fun l _ => hG.up (ν.val_prod_le_add hG (hG.up (ht.matrix f l) (by omega))
        (ν.size_coeff_le_iterate hG ((ht.classes.table f _).trace _) _)) (by omega)
    have hy : ν.size (if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.pivotBasisIndex a)
        else 0) ≤ G^[i + 5] b :=
      ν.size_ite_le hG (ν.val_prod_le_add hG (ν.val_prod_le_add hG (hG.up ht.base.U (by omega))
        (ν.twice_pow_le hG (hG.up ht.base.q (by omega)) (hε f))) (hG.up (ht.classes.scale f _) (by omega)))
        (ν.size_zero_le_iterate hG)
    have hxy := key _ _ (hG.up hx (by omega)) (hG.up hy (by omega)) (by
      have := H.dual f a
      simp only [LineClassChart.filtrationRingMap, ScaledChartTables.filtrationRingMap, ChartBranchData.filtrationRingMap, EquationTraceTable.filtrationRingMap, coeff_map] at this
      simp only [map_sum, map_mul, map_pow, apply_ite ρ, map_zero]
      exact this)
    simp only [map_sum, map_mul, map_pow, apply_ite π, map_zero] at hxy
    simp only [LineClassChart.filtrationRingMap, ScaledChartTables.filtrationRingMap, ChartBranchData.filtrationRingMap, EquationTraceTable.filtrationRingMap, coeff_map]
    exact hxy

theorem BoundedKernelInclusion.chart_pair_tables_valid_of_stage (h : BoundedKernelInclusion ν (G^[i + 80] b) π ρ) (hs : s.PolynomialSizeBound (G^[i] b)) {c : ChartPairSelection s ψ φ}
    (hc : c.PolynomialSizeBound (G^[i] b)) {t : ChartPairTables s ψ φ R} (ht : t.PolynomialSizeBound ν (G^[i] b))
    (H : (t.filtrationRingMap ρ).Valid2 c) : (t.filtrationRingMap π).Valid2 c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have hOff2 : ∀ f, ν.size (t.small c f) ≤ G^[i] b := fun f => ht.size_small_le hG c f
  have hVal2 : ∀ k, ν.size (t.base.value2 k) ≤ G^[i] b := fun k => ht.base.branch _
  refine ⟨(h.dropUnit hG (i := i + 60) (by omega)).valid_map_of_stageIndex hG hs ht.base H.base,
    h.valid_tables_transfer hG hs ht.base ht.classes H.classes,
    fun f => (h.dropUnit hG (i := i + 60) (by omega)).arithmetic_data_valid_of_stage hG hs ht.base (ht.pair f) hc.power (H.pair f),
    fun f => ?_, fun f k hk => ?_, fun f j k hjk => ?_, fun f j k hjk => ?_⟩
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hE : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[i + 4] b :=
      (Nat.mul_le_mul_left _ (c.epsilon_le_one_hundredth f)).trans (by
        rw [mul_one]
        exact hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) (eight_genus_sub_eight_le_iterate hG hs.model.genus2))
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.twice_pow_le hG (hG.up ht.base.q (by omega)) hE) (by omega)) ?_
    rw [map_pow]
    exact H.reduce_unit_pivot_row f
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.epsilon_le_one_hundredth f)).trans (by rw [mul_one]; exact hc.gradingScaleHom)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.twice_pow_le hG ht.base.scale33 hA) (by omega)) ?_
    rw [map_pow]
    exact H.weightRange f k hk
  · have := H.part f j k hjk
    rw [ChartPairTables.small_map, show (t.filtrationRingMap ρ).base = t.base.filtrationRingMap ρ from rfl, ChartBranchData.value_map,
      ChartBranchData.value_map] at this
    rw [ChartPairTables.small_map, show (t.filtrationRingMap π).base = t.base.filtrationRingMap π from rfl, ChartBranchData.value_map,
      ChartBranchData.value_map]
    change (π _ - π _) * π _ ^ _ = π _ ^ _ * π _
    change (ρ _ - ρ _) * ρ _ ^ _ = ρ _ ^ _ * ρ _ at this
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at this
    exact key _ _ (hG.up (ν.val_prod_le_add hG (ν.scheme_sub_le_sum_pair hG (hVal2 k) (hVal2 j)) (ν.twice_pow_le hG (hG.up (hOff2 f) (by omega))
        (hG.up (hc.raise f j k) (by omega)))) (by omega))
      (hG.up (ν.val_prod_le_add hG (ν.twice_pow_le hG (hOff2 f) (hc.lower f j k)) (hG.up (ht.part f j k) (by omega))) (by omega)) this
  · have := H.complement2 f j k hjk
    rw [ChartPairTables.small_map] at this
    rw [ChartPairTables.small_map]
    change π _ * π _ = _
    change ρ _ * ρ _ = _ at this
    rw [← map_mul]
    rw [← map_mul] at this
    exact key _ _ (hG.up (ν.val_prod_le_add hG (ht.part f j k) (ht.complement2 f j k)) (by omega)) (hG.up (hOff2 f) (by omega)) this

end ArithmeticCore.FrobeniusProjectiveFiltration
