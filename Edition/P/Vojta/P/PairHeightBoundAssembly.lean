/- Reading edition
Combines a height summation inequality, growth lift estimates and the trivial
zero-function case to prove the pair height bound statement for specialized pairs.
-/

module
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Vojta.S.SpecializationAndProjectiveHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.V.importedCharts
open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedPolynomialHeightBound
open Fintype (card)

namespace AdmissiblePeriodHeightBound

theorem normalized_height_le_of_sum_bound {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (hSumBound40 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + L + E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d + L / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C := by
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
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hRBound : (0 : ℝ) ≤ R := by positivity
  have h2 : (m : ℝ) * E + (m + 2) * d * Real.log R ≤ C * d := by
    have hA : (m : ℝ) * E ≤ m * E * d := by
      have : 0 ≤ (m : ℝ) * E := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * d := by
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left hLogLeR (by positivity)
      linarith
    have hC' : ((m : ℝ) * E + (m + 2) * R) * d ≤ C * d := mul_le_mul_of_nonneg_right hC hdPos.le
    nlinarith
  rw [div_le_iff₀ hdPos]
  have e1 : (m * (S / d + L / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C) * d =
      m * S + m * L + k * H + (1 / (g + 1) : ℝ) * H + C * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem lift_growth_and_weighted_sum_bounds {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R, m ≤ g → R ≤ G g → m * G (G g) + (m + 2) * R ≤ G' g) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  obtain ⟨hb1, hb2, -, hProductEstimate⟩ := SpecialisedPolynomialHeightBound.lift_growth_and_weighted_sum_bounds hL g
  have hG := hL.1
  refine ⟨hb1, hb2, fun m R hm hR => ?_, hProductEstimate⟩
  have hg : g ≤ G^[0] g := le_rfl
  have hgGrowth : G g ≤ G^[1] g := growth_le_step hG hg
  have h2 : G (G g) ≤ G^[2] g := growth_le_step hG hgGrowth
  have hHalfBound : m ≤ G^[2] g := hm.trans (growth_iterate_mono_index7 hG (Nat.zero_le 2) g)
  have h3 : m * G (G g) ≤ G^[3] g := (add_mul_le_growth_iterate_succ2 hG hHalfBound h2).2
  have hm1 : m + 2 ≤ G^[1] g := (Nat.add_le_add_right hm 2).trans (add_two_le_growth hG g)
  have h4 : (m + 2) * R ≤ G^[3] g :=
    (add_mul_le_growth_iterate_succ2 hG hm1 (hR.trans hgGrowth)).2.trans (growth_iterate_mono_index7 hG (by norm_num) g)
  exact (add_mul_le_growth_iterate_succ2 hG h3 h4).1.trans ((growth_iterate_mono_index7 hG (by norm_num : 4 ≤ 99) g).trans (hL.2 g))

theorem specialised_height_bound_of_eq_zero {G' : ℕ → ℕ} (heightFacts2 : TruncatedCountProperties) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : Specialises2 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * (P.truncCount2 y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G' g := by
  have hEvalZero : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [hEvalZero, logHeight_zero, zero_div]
  have := (heightFacts2 P F y).2.1
  have := logHeight_nonneg y
  have := log_abs_discr_nonneg36 F
  positivity

end AdmissiblePeriodHeightBound

open AdmissiblePeriodHeightBound in
theorem pair_height_bound_holds : PeriodHeightOfPairPlaceSum := by
  classical
  intro hSumAux heightFacts2 G G' hL hEstimates hAssume hPeriod4 hFrames g P T m k N f 𝒞 p q hDual3 hBControl hCB _ hpq F _ _ hdeg y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, hBBound, hProductEstimate⟩ := AdmissiblePeriodHeightBound.lift_growth_and_weighted_sum_bounds hL g
  by_cases hf : f = 0
  · exact Or.inr (AdmissiblePeriodHeightBound.specialised_height_bound_of_eq_zero heightFacts2 hf hpq F y hy)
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
  rcases hSecondSpec F z (hdeg.trans hg₁) (fun a ha => hzMem a (Finset.mem_union_right _ ha)) with hE | hSumBound40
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
    ((heightFacts2 P F y).2.2 hzSpec) hBAux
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
      (hLoc l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| + (G (G g) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => hSumBound40 (archChart l) (hLoc l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hzEval] at this
    exact_mod_cast this
  rw [(heightFacts2 P F y).1]
  exact AdmissiblePeriodHeightBound.normalized_height_le_of_sum_bound (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR (by positivity)
        hpf hS hSumChart
    (by exact_mod_cast hProductEstimate m (by have := hCB.1; omega))
    (by exact_mod_cast hBBound m R (by have := hCB.1; omega) (by omega))

end ArithmeticCore.V.Main7.Compatibility
