/- Reading edition
Proves that the order of a difference of distinct nonzero elements is at least the minimum
of their orders, with equality for unequal orders.
-/

module
public import P.Arithmetic.E.EllipticReductionHeightStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain

private theorem min_order_le_of_valuation_le {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y z : F} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : v.valuation F z ≤ v.valuation F y) : min (projectiveVanishingOrder v x) (projectiveVanishingOrder v y) ≤
        projectiveVanishingOrder v z := by
  have hlog : (v.valuation F z).log ≤ (v.valuation F y).log :=
    (WithZero.log_le_log ((map_ne_zero _).mpr hz) ((map_ne_zero _).mpr hy)).2 h
  exact (min_le_right _ _).trans (by unfold projectiveVanishingOrder; exact neg_le_neg hlog)

theorem vanishing_order_sub2 : orderSubUltrametric := by
  intro F _ _ v x y hx hy hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hvx : v.valuation F x ≠ 0 := (map_ne_zero _).mpr hx
  have hvy : v.valuation F y ≠ 0 := (map_ne_zero _).mpr hy
  constructor
  · rcases le_total (v.valuation F x) (v.valuation F y) with h | h
    · exact min_order_le_of_valuation_le v hy hd
        ((Valuation.map_sub _ x y).trans (max_eq_right h).le)
    · rw [min_comm]
      exact min_order_le_of_valuation_le v hx hd
        ((Valuation.map_sub _ x y).trans (max_eq_left h).le)
  · intro hNonzero
    have hne' : v.valuation F x ≠ v.valuation F y := fun h => hNonzero (by unfold projectiveVanishingOrder; rw [h])
    rcases lt_or_gt_of_ne hne' with h | h
    · have hlog := (WithZero.log_lt_log hvx hvy).2 h
      rw [min_eq_right (by unfold projectiveVanishingOrder; exact (neg_lt_neg hlog).le)]
      unfold projectiveVanishingOrder
      rw [Valuation.map_sub_eq_of_lt_right _ h]
    · have hlog := (WithZero.log_lt_log hvy hvx).2 h
      rw [min_eq_left (by unfold projectiveVanishingOrder; exact (neg_lt_neg hlog).le)]
      unfold projectiveVanishingOrder
      rw [Valuation.map_sub_eq_of_lt_left _ h]

end ArithmeticCore.ProjectiveVanishingOrders
