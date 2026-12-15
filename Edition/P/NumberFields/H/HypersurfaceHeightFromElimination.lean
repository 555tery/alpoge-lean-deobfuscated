/- Reading edition
Combines elimination and weighted tangent height estimates to obtain a homogeneous
exceptional relation or a height bound for hypersurface points.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements
import P.Vojta.H.HomogeneousBoundsFromElimination

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V
open ArithmeticCore.V.Vojta (Good Lift Bounded2 IsTangentData)

namespace HomogeneousBoundOfElimination
open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.HomogeneousHypersurfaceHeightBound

theorem two_mul_height_recursion_add_le_lift {G G' : ℕ → ℕ} (hT : heightRecursionProperties) (hL : Lift G G') (g : ℕ) (F : Type) [Field F]
    [NumberField F] : 2 * parameterBound4 (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ) ≤ parameterBound4 (G' g) F := by
  obtain ⟨-, hmono, hGrowthLe3, -, hmul⟩ := hT F
  have hG := hL.1
  set y := G (G g) with hy
  have h1 : G (2 ^ g) ≤ y := hG.1 (two_pow_le_growth2 hG g)
  have h3 : 3 * g ≤ G g := le_trans (by nlinarith) (add_two_sq_le_growth3 hG g)
  have h2 : G (3 * g) ≤ y := hG.1 h3
  have hFourth : 4 ≤ y := le_trans (by nlinarith) (add_two_sq_le_growth3 hG (G g))
  have h4 : 4 * y ≤ G' g :=
    calc 4 * y ≤ y * y := Nat.mul_le_mul_right _ hFourth
      _ ≤ G y := le_trans (by nlinarith) (add_two_sq_le_growth3 hG y)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := growth_iterate_mono_index6 hG (by norm_num) g
      _ ≤ G' g := hL.2 g
  have hA : parameterBound4 (G (2 ^ g)) F ≤ parameterBound4 y F := hmono _ _ h1
  have hB : (G (3 * g) : ℝ) ≤ parameterBound4 y F := (Nat.cast_le.2 h2).trans (hGrowthLe3 y)
  have hC : ((4 : ℕ) : ℝ) * parameterBound4 y F ≤ parameterBound4 (4 * y) F := hmul y 4
  have hD : parameterBound4 (4 * y) F ≤ parameterBound4 (G' g) F := hmono _ _ h4
  push_cast at hC
  linarith

end HomogeneousBoundOfElimination

open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.HomogeneousHypersurfaceHeightBound HomogeneousBoundOfElimination in
theorem homogeneous_bound_of_elimination : HomogeneousBoundOfElimination := by
  intro hT G G' hL hRatCase hValuationLe g n N Φ hN hhom hBounded3 hSingle4 F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (hSingle4 (fun _ => 1) (by simp)) none)
  have hNLeG : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans hBounded3.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have hPderivEval : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have hWeighted : HeightFunctions.Small2 β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (weighted_homogeneous_unit_iff_homogeneous β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (hBounded3.1.trans hg2.le),
      fun α => (nat_abs_coeff_le_coeff_l1_norm4 _ α).trans ((coeff_l1_norm_rename_le5 e Φ).trans hBounded3.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have hEvalZero : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have hJacobian : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (hPderivEval none).trans_ne hx0
  have hv1 : ∀ s t, eventual_base_mem w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have hRowSum : ∀ s (i : Unit), ∑ l, eventual_base_mem w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [eventual_base_mem, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [hPderivEval, hPderivEval, ← hc]
    simp only [w]
    field_simp
    ring
  rcases hValuationLe (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => hWeighted) F x' (eventual_base_mem w)
    ⟨hEvalZero, hJacobian, hv1, hRowSum⟩ with ⟨H, hHMem6, ⟨⟨k, hk⟩, hIndexWeightEq, hcoeff⟩, hHProp2⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := growth_two_pow_and_pow_le_iterate_bounds hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), hHMem6, (weighted_homogeneous_unit_iff_homogeneous _ H k).1 hk,
      ⟨hIndexWeightEq.trans (h1.trans (hL.2 g)), ?_⟩, hHProp2⟩
    calc coeffL1Norm11 H ≤ (G (2 ^ g) + 1) ^ (n + 1) := coeff_l1_norm_le_of_degree_coeff_le H hIndexWeightEq hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨auxiliary j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => eventual_base_mem w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => eventual_base_mem w s (auxiliary j t)).det
        rw [hPderivEval, det_replace_column_eq_coord]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => eventual_base_mem w s (.inl t)).det
        rw [map_neg, hPderivEval, det_identity_columns_eq_one, ← hc, mul_one]
    have hCardLe : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ Bounded2 (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, bounded_pderiv_three_mul _ (bounded_rename22 e hBounded3)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, bounded_neg2 (bounded_pderiv_three_mul _ (bounded_rename22 e hBounded3))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := hSingle4 _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have hRat := hRatCase (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f hCardLe hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at hRat
    have hComp := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => eventual_base_mem w s (I.1 t)).det
    have hBlockLe : ∀ b, HeightFunctions.blockLogHeight β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have hSumInl : ∑ s : Fin n, HeightFunctions.blockLogHeight β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => hBlockLe _
        _ = n * logHeight x' := by simp
    have hSumUnit : ∑ b : Unit, HeightFunctions.blockLogHeight β x' b ≤ logHeight x' := by simpa using hBlockLe ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hScaledSum : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, HeightFunctions.blockLogHeight β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left hSumUnit hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have hLogCombine : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    have hMainBound : logHeight x' ≤ (finrank ℚ F : ℝ) * (2 * parameterBound4 (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ)) := by
      linarith
    have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc logHeight x ≤ logHeight x' := hx'
      _ ≤ _ := hMainBound
      _ ≤ finrank ℚ F * parameterBound4 (G' g) F := mul_le_mul_of_nonneg_left (two_mul_height_recursion_add_le_lift hT hL g F) hd

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
