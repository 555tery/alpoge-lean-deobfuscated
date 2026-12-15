/- Reading edition
Combines an elementary arithmetic inequality, lift domination estimates, and a log height
bound for polynomial values to prove the dual period height bound from chart bounds.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements
import P.Vojta.S.SpecialisedPolynomialHeightBounds

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.importedCharts
open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedPolynomialHeightBound
open Fintype (card)

namespace DualPeriodHeightOfChartBounds

theorem height_ratio_combination_bound {m k g g₁ R : ℕ} {hp hf H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R)
    (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (hFSBound : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + d * E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have hdPos : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have hLogLeR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left hLogLeR (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT hdPos.le
  rw [div_le_iff₀ hdPos]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem mul_height_recursion_add_le (hT : heightRecursionProperties) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) :
    (m : ℝ) * parameterBound4 a F + (m + 2) * R ≤ parameterBound4 b F := by
  obtain ⟨-, hmono, hControl4, -, hmul⟩ := hT F
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * parameterBound4 a F ≤ parameterBound4 s F :=
    (hmul a m).trans (hmono _ _ (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ parameterBound4 s F := by
    have := hControl4 ((m + 2) * R)
    push_cast at this
    exact this.trans (hmono _ s (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * parameterBound4 s F ≤ parameterBound4 b F := (hmul s 2).trans (hmono _ _ h)
  push_cast at h3
  linarith

theorem lift_dominates_double_iterate {G G' : ℕ → ℕ} (hL : Lift G G') {g m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    2 * (m * G (G g) + (m + 2) * R) ≤ G' g := by
  have hG := hL.1
  have hg : g ≤ G^[0] g := le_rfl
  have hgGrowth : G g ≤ G^[1] g := growth_le_step hG hg
  have hGGLe : G (G g) ≤ G^[2] g := growth_le_step hG hgGrowth
  have hHalfBound : m ≤ G^[2] g := hm.trans (growth_iterate_mono_index7 hG (Nat.zero_le 2) g)
  have h3 : m * G (G g) ≤ G^[3] g := (add_mul_le_growth_iterate_succ2 hG hHalfBound hGGLe).2
  have hm1 : m + 2 ≤ G^[1] g := (Nat.add_le_add_right hm 2).trans (add_two_le_growth hG g)
  have h2 : (m + 2) * R ≤ G^[3] g :=
    (add_mul_le_growth_iterate_succ2 hG hm1 (hR.trans hgGrowth)).2.trans (growth_iterate_mono_index7 hG (by norm_num) g)
  have h4 := (add_mul_le_growth_iterate_succ2 hG h3 h2).1
  have h5 := (add_mul_le_growth_iterate_succ2 hG h4 h4).1
  rw [Nat.two_mul]
  exact h5.trans ((growth_iterate_mono_index7 hG (by norm_num : 5 ≤ 99) g).trans (hL.2 g))

theorem log_height_aeval_le2 (hT : heightRecursionProperties) (hLifting : TruncatedCountProperties) {B g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : Specialises2 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + parameterBound4 B F := by
  have hEvalZero : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [hEvalZero, logHeight_zero, zero_div]
  have := (hLifting P F y).2.1
  have := logHeight_nonneg y
  have : (0 : ℝ) ≤ parameterBound4 B F := (Nat.cast_nonneg B).trans ((hT F).2.2.1 B)
  positivity

end DualPeriodHeightOfChartBounds

open DualPeriodHeightOfChartBounds in
theorem specialised_height_of_frame_bounds : DualPeriodHeightOfChartBounds := by
  classical
  intro hT hSumAux hLifting G G' hL hEstimates hAssume hPeriod4 hFrames g P T m k N f 𝒞 p q hDual3 hBControl hCB _ hpq F _ _ y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, -, hProductEstimate⟩ := lift_growth_and_weighted_sum_bounds hL g
  by_cases hf : f = 0
  · exact Or.inr (log_height_aeval_le2 hT hLifting hf hpq F y hy)
  obtain ⟨n, R, u, mappedFamily, hnR, hMappedProp, hMappedBound, hR, hu, hBound, hSpec⟩ := hPeriod4 g P T m k N f 𝒞 hf hBControl hDual3 hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (add_two_le_growth hG g)
  obtain ⟨secondFamily, hSecondProp, hSecondSpec⟩ := hFrames (G g) P T (Fin n) u (pair_bounded_mono hg₁ hBControl) hDual3
    (by rw [Fintype.card_fin]; omega) (fun β i => quot_of_size_mono hg₁ (hu β i)) hBound
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hBControl.2.1 }
  have hGLeGG : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (add_two_le_growth hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (hBControl.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := hBControl.1; have := add_two_le_growth hG g; omega
  have hEmbed : E.StructuralData (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => alg_of_size_mono2 (by omega) (hBControl.2.2.1 l)⟩
  have hUnionCtrl : IsAdmissible8 (G g + G (G g)) E.y (mappedFamily ∪ secondFamily) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hMappedProp.1 hSecondProp.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact alg_of_size_mono2 (by omega) (hMappedProp.2 a ha)
    · exact alg_of_size_mono2 (by omega) (hSecondProp.2 a ha)
  obtain ⟨h, hSizeBound, formHeight, hHSpec⟩ := hAssume E _ (Fin (P.M + 1)) P.x (mappedFamily ∪ secondFamily) hEmbed P.auxProof hUnionCtrl
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, hHNonneg, hEntropyB, hEstimate⟩ := hEstimates.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => alg_of_size_mono2 ((hg₁.trans hGLeGG).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (add_two_le_growth hG _)))) (hBControl.2.2.1 l)) hSizeBound formHeight
    exact Or.inl ⟨H, hHNonneg, bounded_mono117 hb2 hEntropyB, hEstimate F y hy hyh⟩
  obtain ⟨z, hzMem, hzx⟩ := hHSpec F y hy hyh
  have hzEval : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases hSecondSpec F z (fun a ha => hzMem a (Finset.mem_union_right _ ha)) with hE | hFSBound
  · refine Or.inl (exceptional_mono hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, hJ, hzProp, hzSpec, archChart, hLoc, hBAux⟩ := hSpec F z (fun a ha => hzMem a (Finset.mem_union_left _ ha))
  rw [hzEval] at hBAux hzSpec
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := hSumAux F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ archChart hLoc hR hfz hy0 hJ hzProp
    ((hLifting P F y).2.2 hzSpec) hBAux
  have hmem : ∀ i, f i ∈ z.A := fun i => hzMem _ (Finset.mem_union_left _ (hMappedBound i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine log_height_le_of_cross_mul_eq hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := aeval_mem_and_val_aeval25 z P.x hxA (p i)
    have hj := aeval_mem_and_val_aeval25 z P.x hxA (p j)
    rw [hzEval] at hi hj
    rw [← hi.2, ← hj.2, ← mem_and_val_mul z hi.1 (hmem j), ← mem_and_val_mul z hj.1 (hmem i), hK]
  have hSumChart : ∑ l : Fin m, placeLogSum (fun a => z.val (P.logJacobian2 (u a))) (fun a i => z.val (u a i)) (archChart l)
      (hLoc l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y + finrank ℚ F * parameterBound4 (G (G g)) F) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => hFSBound (archChart l) (hLoc l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hzEval] at this
    exact_mod_cast this
  have hProductBound3 : m ≤ g := by have := hCB.1; omega
  rw [(hLifting P F y).1]
  exact height_ratio_combination_bound (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR hpf hS hSumChart
    (by exact_mod_cast hProductEstimate m hProductBound3) (mul_height_recursion_add_le hT F (lift_dominates_double_iterate hL hProductBound3 (by omega)))

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
