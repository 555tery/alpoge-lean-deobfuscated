/- Reading edition
Combines growth bounds and estimates for coordinate derivatives and inverses to select
chart frames with prescribed local absolute value conditions at nonarchimedean places.
-/

module
public import P.Consequences.C.CotangentMinorNormsAndFrameBounds
public import P.Consequences.C.CotangentFormsInAffineCoordinates
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.A.ArithmeticAndEvaluationBoundProjections
public import P.Consequences.B.BoundedCotangentDataProperties
public import P.Vojta.S.SpecializationAndDeterminantBounds
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta EvaluationTupleBounds

private theorem minor_size_le_growth_twice {G : ℕ → ℕ} (hG : Good G) {g r n m : ℕ} (hr : r + 1 ≤ m)
    (hg : g ≤ m) (hn : n ≤ r) : ((r + 2) * 2 ^ (g + 1)) ^ n ≤ G^[2] m ∧ g * n ≤ G^[2] m := by
  have h1 : (r + 2) * 2 ^ (g + 1) ≤ G^[1] m := by
    calc (r + 2) * 2 ^ (g + 1) ≤ (m + 2) * (m + 2) ^ (m + 1) :=
          Nat.mul_le_mul (by omega)
            ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (m + 2) ^ (m + 2) := by ring
      _ ≤ G^[1] m := hG.2 m
  have h2 : n ≤ G^[1] m := (by omega : n ≤ m).trans (hG.le_growth_iterate 1 m)
  exact ⟨hG.twice_pow_le h1 h2, hG.val_prod_le_add (hg.trans (hG.le_growth_iterate 1 m)) h2⟩

section ChartLift
variable {r : ℕ} {B : Finset (Fin (r + 1))} {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k]
  {θ : k} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

open Classical in
private theorem ChartLift.few_optimal_derivs_and_inverses (hG : Good G) (hGrowthAux3 : Size2.BoxEstimates G)
    (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀) (hrm : r + 1 ≤ uniformThetaSelfBound.m) :
    Field.IsAdmissible8 (G^[11] uniformThetaSelfBound.m) (fun t : uniformThetaSelfBound.T => uniformThetaSelfBound.w t)
      ((Finset.univ.image fun p : Fin uniformThetaSelfBound.Z.n × ChartVariable r B => uniformThetaSelfBound.Z.D p.1 (uniformThetaSelfBound.w p.2)) ∪
        Finset.univ.image fun b' : B => (uniformThetaSelfBound.w (ChartVariable.sectionRatio b'))⁻¹) := by
  classical
  let E : IndependentParameterField := { K := uniformThetaSelfBound.Z.K, τ := uniformThetaSelfBound.T, y := fun t => uniformThetaSelfBound.w t, indep := uniformThetaSelfBound.indep }
  have hEvalNe50 : ∀ i, AlgOfSize2 (G uniformThetaSelfBound.m) E.y (uniformThetaSelfBound.w i) := uniformThetaSelfBound.size
  have hn := uniformThetaSelfBound.derivation_rank_le
  have hUpper : ∀ c : ℤ, c.natAbs ≤ 1 → AlgOfSize2 (G^[2] uniformThetaSelfBound.m) E.y (c : uniformThetaSelfBound.Z.K) :=
    fun c hc => hGrowthAux3.arithmetic.intCast2 (hEvalNe50 ChartVariable.doubleLowerThreshold) c (hc.trans Nat.one_le_two_pow)
  have hcard : Fintype.card E.τ ≤ G^[2] uniformThetaSelfBound.m :=
    (uniformThetaSelfBound.card_free_le_r.trans (by omega)).trans (hG.le_growth_iterate 2 uniformThetaSelfBound.m)
  have hD : ∀ j i, AlgOfSize2 (G^[3] uniformThetaSelfBound.m) E.y (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w i)) := by
    intro j i
    refine hGrowthAux3.derivation_size_bound E (G^[2] uniformThetaSelfBound.m) (uniformThetaSelfBound.Z.D j) (uniformThetaSelfBound.w i) ⟨hcard, hcard, fun t => ?_⟩
      ((hEvalNe50 i).mono
        (show G^[1] uniformThetaSelfBound.m ≤ G^[2] uniformThetaSelfBound.m from hG.iterate_growth_le_tower (by norm_num) le_rfl))
    have h := uniformThetaSelfBound.dual j (uniformThetaSelfBound.free.symm t)
    rw [Equiv.apply_symm_apply] at h
    change AlgOfSize2 _ _ (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w t.1))
    rw [h]
    split_ifs
    · exact_mod_cast hUpper 1 (by simp)
    · exact_mod_cast hUpper 0 (by simp)
  have hinv : ∀ b' : B, AlgOfSize2 (G^[2] uniformThetaSelfBound.m) E.y (uniformThetaSelfBound.w (ChartVariable.sectionRatio b'))⁻¹ := fun b' =>
    hGrowthAux3.arithmetic.inv2 (hEvalNe50 (ChartVariable.sectionRatio b'))
  refine ⟨?_, fun x hx => ?_⟩
  · have hB : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
    calc _ ≤ _ := Finset.card_union_le _ _
      _ ≤ uniformThetaSelfBound.Z.n * Fintype.card (ChartVariable r B) + B.card := by
          gcongr
          · exact Finset.card_image_le.trans (by simp)
          · exact Finset.card_image_le.trans (by simp)
      _ ≤ uniformThetaSelfBound.m * (1 + (uniformThetaSelfBound.m + (uniformThetaSelfBound.m * uniformThetaSelfBound.m + (uniformThetaSelfBound.m * uniformThetaSelfBound.m + uniformThetaSelfBound.m)))) + uniformThetaSelfBound.m := by
          rw [card_chart_variable]
          gcongr <;> omega
      _ ≤ (uniformThetaSelfBound.m + 1) ^ 4 := by nlinarith [Nat.zero_le uniformThetaSelfBound.m]
      _ ≤ G^[3] uniformThetaSelfBound.m := hG.twice_pow_le (by have := hG.add_le_iterate 2 uniformThetaSelfBound.m; omega)
          ((by norm_num : 4 ≤ 1000).trans (hG.thousand_le_iterate uniformThetaSelfBound.m))
      _ ≤ G^[11] uniformThetaSelfBound.m := hG.iterate_growth_le_tower (by norm_num) le_rfl
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨⟨j, i⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hD j i).mono (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  · obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hx
    exact (hinv b').mono (hG.iterate_growth_le_tower (by norm_num) le_rfl)

open Classical in
private theorem ChartLift.exists_local_frame_of_deriv_bounds (hG : Good G) {g : ℕ} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : CotangentGenerators ρ)
    (hLe : ∀ a b l, ∃ Q, Bounded2 g Q ∧ specialise2 θ Q = ω.c a b l) (hq : Bounded2 g qs)
    (hs : (specialise2 θ qs).IsHomogeneous e) (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀) (hgm : g ≤ uniformThetaSelfBound.m)
    (hrm : r + 1 ≤ uniformThetaSelfBound.m) (hn : uniformThetaSelfBound.Z.n ≤ r) (φ : ArithmeticCore.V.RationalPoint2 uniformThetaSelfBound.Z.K F) (hzEq : z o ≠ 0)
    (hD : ∀ j i, uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w i) ∈ φ.A) (hinv : ∀ b' : B, (uniformThetaSelfBound.w (ChartVariable.sectionRatio b'))⁻¹ ∈ φ.A)
    (hw : ∀ i, uniformThetaSelfBound.w i ∈ φ.A ∧ φ.val (uniformThetaSelfBound.w i) = chartPoint θ qs e z o i)
    (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) (hvb : ∀ b', v (z b') ≤ v (z b)) :
    ∃ I : Fin uniformThetaSelfBound.Z.n → ChartVariable r B, specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ I ≠ 0 ∧
      chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ v b ≤
        (if IsNonarchimedean v then 1 else (G^[2] uniformThetaSelfBound.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] uniformThetaSelfBound.m) * v (specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ I) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
          (I t = ChartVariable.differenceQuotient l b' ∨ I t = ChartVariable.shift l b')) ∨
        ∃ b' : B, b'.1 = b ∧ I t = ChartVariable.sectionRatio b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (uniformThetaSelfBound.w (I t))) = 1 ∨
        ∃ b' : B, I t = ChartVariable.sectionRatio b' ∧ v (φ.val (uniformThetaSelfBound.w (I t))) ≤ 1) := by
  have hzb : z b ≠ 0 := fun h =>
    hzEq (v.eq_zero.mp (le_antisymm (by simpa [h] using hvb o) (v.nonneg _)))
  set b' : B := ⟨b, (hB b).2 hzb⟩ with hb'
  have hXiAux2 : uniformThetaSelfBound.Z.ξ b ≠ 0 := uniformThetaSelfBound.xi_ne_zero b'
  have hValEval3 : ∀ l, φ.val (uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b')) = z l / z b := fun l => by
    rw [(hw _).2]
    change (z l / z o) / (z b / z o) = z l / z b
    field_simp
  have hvAux : ∀ l, v (z l / z b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hvb l) (v.nonneg _)
  have hValDenNe : φ.val (uniformThetaSelfBound.w (ChartVariable.sectionRatio b')) ≠ 0 := by
    have hσ := hs.aeval_const_mul (z o)⁻¹ z
    rw [show (fun i => (z o)⁻¹ * z i) = fun l => z l / z o from funext fun i => by ring] at hσ
    rw [(hw _).2]
    change aeval (fun l => z l / z o) (specialise2 θ qs) / (z b / z o) ^ e ≠ 0
    rw [hσ]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hzEq)) hEvalNe50)
      (pow_ne_zero _ (div_ne_zero hzb hzEq))
  let U : Option (Fin (r + 1)) → ChartVariable r B := fun κ => κ.elim (ChartVariable.sectionRatio b') fun l =>
    if v (z l / z b) = 1 then ChartVariable.differenceQuotient l b' else ChartVariable.shift l b'
  have hU : ∀ l, (φ.val (uniformThetaSelfBound.w (U (some l))) ≠ 0 ∧ v (φ.val (uniformThetaSelfBound.w (U (some l)))) ≤ 2 ∧
      (IsNonarchimedean v → v (φ.val (uniformThetaSelfBound.w (U (some l)))) = 1)) ∧
      ∀ j, uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (U (some l))) = uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b')) := by
    intro l
    by_cases h : v (z l / z b) = 1
    · simp only [U, Option.elim, h, ↓reduceIte, hValEval3]
      exact ⟨⟨fun h0 => by simp [h0] at h, by linarith, fun _ => trivial⟩, fun _ => trivial⟩
    · simp only [U, Option.elim, h, ↓reduceIte, uniformThetaSelfBound.shift_eq_one_add_quotient, map_add,
        Derivation.map_one_eq_zero, zero_add]
      have hFormula : φ.val (1 + uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b')) = 1 + z l / z b := by
        have := (aeval_mem_and_val_aeval10 φ (fun _ : Unit => uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b')) (fun _ => (hw _).1)
          (1 + X ())).2
        simpa [hValEval3] using this
      rw [hFormula]
      refine ⟨⟨fun h0 => h ?_, ?_, fun hWitness => le_antisymm ?_ ?_⟩, fun _ => trivial⟩
      · rw [show z l / z b = -1 by linear_combination h0, map_neg_eq_map, map_one]
      · exact (v.add_le 1 _).trans (by rw [map_one]; linarith [hvAux l])
      · exact (hWitness 1 _).trans (max_le (map_one v).le (hvAux l))
      · have h1 := hWitness (1 + z l / z b) (-(z l / z b))
        rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h1
        exact (le_max_iff.mp h1).resolve_right (not_le.mpr (lt_of_le_of_ne (hvAux l) h))
  let V : Option (Fin (r + 1)) → Fin uniformThetaSelfBound.Z.n → F := fun κ j =>
    φ.val (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (U κ))) / φ.val (uniformThetaSelfBound.w (U κ))
  have hFRel : ∀ L : Fin uniformThetaSelfBound.Z.n → Option (Fin (r + 1)),
      specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ (U ∘ L) = (Matrix.of fun i j => V (L i) j).det := fun L => by
    rw [specializedLogDerivativeDet, ← Matrix.det_transpose]
    rfl
  have hDerivAux2 : ∀ l j, φ.val (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b'))) =
      φ.val (uniformThetaSelfBound.w (U (some l))) * V (some l) j := fun l j => by
    simp only [V]
    rw [(hU l).2 j]
    field_simp [(hU l).1.1]
  have hXiAux10 : ∀ l, uniformThetaSelfBound.Z.ξ l ∈ φ.A := fun l => uniformThetaSelfBound.coordEq l ▸ (hw _).1
  have hex : ∃ L : Fin uniformThetaSelfBound.Z.n → Option (Fin (r + 1)), specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ (U ∘ L) ≠ 0 := by
    have hlt : ∀ t : Fin uniformThetaSelfBound.Z.n, ∃ l, ChartVariable.coord2 l = ((uniformThetaSelfBound.free t : uniformThetaSelfBound.T) : ChartVariable r B) :=
      fun t => by
        obtain ⟨l, -, hl⟩ := Finset.mem_image.mp (uniformThetaSelfBound.supportSub (uniformThetaSelfBound.free t).2)
        exact ⟨l, hl⟩
    choose lt hlt using hlt
    have hK : ∀ l j, uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.Z.ξ l) = uniformThetaSelfBound.Z.ξ b * uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b')) -
        uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b') * uniformThetaSelfBound.Z.ξ b ^ 2 * uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.differenceQuotient o b')) := by
      intro l j
      have h1 := congrArg (uniformThetaSelfBound.Z.D j) (uniformThetaSelfBound.quotient_mul_coord_eq l b')
      have h2 := congrArg (uniformThetaSelfBound.Z.D j) (uniformThetaSelfBound.quotient_mul_coord_eq o b')
      have h3 := uniformThetaSelfBound.quotient_mul_coord_eq o b'
      rw [uniformThetaSelfBound.xi_origin_eq_one] at h2 h3
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1 h2
      rw [Derivation.map_one_eq_zero] at h2
      linear_combination (-1 : uniformThetaSelfBound.Z.K) * h1 + (uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b') * uniformThetaSelfBound.Z.ξ b) * h2 -
        (uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b') * uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.Z.ξ b)) * h3
    let γ : Fin uniformThetaSelfBound.Z.n → Option (Fin (r + 1)) → F := fun t κ => κ.elim 0 fun l =>
      φ.val (uniformThetaSelfBound.w (U (some l))) * ((if l = lt t then φ.val (uniformThetaSelfBound.Z.ξ b) else 0) -
        if l = o then φ.val (uniformThetaSelfBound.w (ChartVariable.differenceQuotient (lt t) b')) * φ.val (uniformThetaSelfBound.Z.ξ b) ^ 2 else 0)
    have hAction4 : (Matrix.of fun t j => ∑ κ, γ t κ * V κ j) = 1 := by
      ext t j
      rw [Matrix.one_apply, Matrix.of_apply, Fintype.sum_option]
      have hVal2 := aeval_mem_and_val_aeval10 φ ![uniformThetaSelfBound.Z.ξ b, uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.differenceQuotient (lt t) b')),
        uniformThetaSelfBound.w (ChartVariable.differenceQuotient (lt t) b'), uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.differenceQuotient o b'))]
        (fun i => by fin_cases i <;> simp [hXiAux10, hD, (hw _).1]) (X 0 * X 1 - X 2 * X 0 ^ 2 * X 3)
      simp only [map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hVal2
      have hVanish : uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.Z.ξ (lt t)) = if j = t then 1 else 0 := by
        rw [← uniformThetaSelfBound.coordEq, hlt t]
        exact uniformThetaSelfBound.dual j t
      rw [← hK, hVanish] at hVal2
      have hsum : ∑ l, γ t (some l) * V (some l) j = φ.val (uniformThetaSelfBound.Z.ξ b) *
          φ.val (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.differenceQuotient (lt t) b'))) -
          φ.val (uniformThetaSelfBound.w (ChartVariable.differenceQuotient (lt t) b')) * φ.val (uniformThetaSelfBound.Z.ξ b) ^ 2 *
            φ.val (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.differenceQuotient o b'))) := by
        have hl : ∀ l, γ t (some l) * V (some l) j =
            ((if l = lt t then φ.val (uniformThetaSelfBound.Z.ξ b) else 0) -
              if l = o then φ.val (uniformThetaSelfBound.w (ChartVariable.differenceQuotient (lt t) b')) * φ.val (uniformThetaSelfBound.Z.ξ b) ^ 2
              else 0) * φ.val (uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b'))) := fun l => by
          simp only [γ, Option.elim]
          rw [hDerivAux2]
          ring
        simp only [hl, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum, ← hVal2.2]
      simp only [γ, Option.elim, zero_mul, zero_add]
      by_cases h : t = j
      · simp [h, φ.val_one2]
      · simp [h, Ne.symm h, φ.val_zero2]
    have hDetAux4 := congrArg Matrix.det hAction4
    rw [det_sum_mul_eq_sum_prod_mul_det, Matrix.det_one] at hDetAux4
    obtain ⟨L, -, hL⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hDetAux4 ▸ one_ne_zero)
    exact ⟨L, (hFRel L).symm ▸ right_ne_zero_of_mul hL⟩
  obtain ⟨L₀, hLogEstimate⟩ := Finite.exists_max fun L : Fin uniformThetaSelfBound.Z.n → Option (Fin (r + 1)) =>
    v (specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ (U ∘ L))
  have hmax : ∀ L : Fin uniformThetaSelfBound.Z.n → Option (Fin (r + 1)),
      v (Matrix.of fun i j => V (L i) j).det ≤ v (specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ (U ∘ L₀)) :=
    fun L => hFRel L ▸ hLogEstimate L
  have hNonzero : specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ (U ∘ L₀) ≠ 0 := fun h0 => by
    obtain ⟨L, hL⟩ := hex
    have := hLogEstimate L
    rw [h0, map_zero] at this
    exact hL (v.eq_zero.mp (le_antisymm this (v.nonneg _)))
  choose heightScale hChartSize hDenPos using hLe
  set N := max 1 (v (algebraMap k F θ)) with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  let chartVars : Option (Fin (r + 1)) → ChartVariable r B := fun o' =>
    o'.elim ChartVariable.doubleLowerThreshold fun l => ChartVariable.differenceQuotient l b'
  let coef : Fin ω.g → Fin (r + 1) → uniformThetaSelfBound.Z.K := fun a l =>
    aeval (fun o' => uniformThetaSelfBound.w (chartVars o')) (heightScale a b l)
  have hQAux3 : ∀ l, uniformThetaSelfBound.Z.ξ l / uniformThetaSelfBound.Z.ξ b = uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b') := fun l =>
    (eq_div_of_mul_eq hXiAux2 (uniformThetaSelfBound.quotient_mul_coord_eq l b')).symm
  have hCoeffBound : ∀ a l, aeval (fun l' => uniformThetaSelfBound.Z.ξ l' / uniformThetaSelfBound.Z.ξ b) (ω.c a b l) = coef a l :=
    fun a l => by
      rw [← hDenPos, aeval_specialise_option]
      congr 2
      funext o'
      cases o' with
      | none => exact uniformThetaSelfBound.thresholdEq.symm
      | some l' => exact hQAux3 l'
  have hcSpec : ∀ a l, coef a l ∈ φ.A ∧ v (φ.val (coef a l)) ≤ 2 ^ g * N ^ g ∧
      (IsNonarchimedean v → v (φ.val (coef a l)) ≤ N ^ g) := fun a l => by
    obtain ⟨hm, hWitness⟩ := aeval_mem_and_val_aeval10 φ (fun o' => uniformThetaSelfBound.w (chartVars o')) (fun o' => (hw _).1) (heightScale a b l)
    refine ⟨hm, ?_⟩
    rw [hWitness]
    refine abs_aeval_bounds_of_bounded v (hChartSize a b l) _ hN1 fun o' => ?_
    cases o' with
    | none => exact (congrArg v ((hw _).2)).le.trans (le_max_right _ _)
    | some l' => exact (congrArg v (hValEval3 l')).le.trans ((hvAux l').trans hN1)
  let β : Fin ω.g → Option (Fin (r + 1)) → F := fun a κ => κ.elim 0 fun l =>
    φ.val (coef a l) * φ.val (uniformThetaSelfBound.w (U (some l)))
  let A : ℝ := (if IsNonarchimedean v then 1 else 2 ^ (g + 1)) * N ^ g
  have hA1 : 1 ≤ A := by
    simp only [A]
    split_ifs
    · simpa using one_le_pow₀ hN1
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hN1)
  have hβ : ∀ a κ, v (β a κ) ≤ A := fun a κ => by
    cases κ with
    | none => simpa [β] using zero_le_one.trans hA1
    | some l =>
      simp only [β, Option.elim, map_mul, A]
      have hc := hcSpec a l
      have hu := (hU l).1
      split_ifs with hWitness
      · rw [hu.2.2 hWitness, mul_one, one_mul]
        exact hc.2.2 hWitness
      · calc v (φ.val (coef a l)) * v (φ.val (uniformThetaSelfBound.w (U (some l)))) ≤ (2 ^ g * N ^ g) * 2 :=
            mul_le_mul hc.2.1 hu.2.1 (v.nonneg _) (by positivity)
          _ = 2 ^ (g + 1) * N ^ g := by ring
  have hW : ∀ a j, cotangentRows uniformThetaSelfBound.Z ω a j ∈ φ.A ∧
      φ.val (cotangentRows uniformThetaSelfBound.Z ω a j) = ∑ κ, β a κ * V κ j := by
    intro a j
    have hEvalEq6 : cotangentRows uniformThetaSelfBound.Z ω a j =
        ∑ l, coef a l * uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b')) := by
      simp only [cotangentRows]
      rw [uniformThetaSelfBound.Z.triple_form_eq_sum_chart_derivatives hρ ω uniformThetaSelfBound.eqns a b hXiAux2 (uniformThetaSelfBound.Z.D j)]
      exact Finset.sum_congr rfl fun l _ => by rw [hCoeffBound, hQAux3]
    rw [hEvalEq6]
    obtain ⟨h1, h2⟩ := sum_mem_and_val_sum3 φ Finset.univ _ fun l => φ.A.mul_mem (hcSpec a l).1 (hD j _)
    refine ⟨h1, h2.trans ?_⟩
    rw [Fintype.sum_option]
    simp only [β, Option.elim, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [φ.mem_and_val_mul (hcSpec a l).1 (hD j _), hDerivAux2]
    ring
  have hs' : aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs) / uniformThetaSelfBound.Z.ξ b ^ e = uniformThetaSelfBound.w (ChartVariable.sectionRatio b') := by
    rw [← uniformThetaSelfBound.section_mul_coord_pow_eq b']
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hXiAux2)
  have hwAux12 : uniformThetaSelfBound.w (ChartVariable.sectionRatio b') ≠ 0 := fun h => hValDenNe (by rw [h, φ.val_zero2])
  have hS : ∀ j, uniformThetaSelfBound.Z.chartLogDifferential2 (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b j ∈ φ.A ∧
      φ.val (uniformThetaSelfBound.Z.chartLogDifferential2 (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b j) = V none j := by
    intro j
    simp only [NormalizedFunctionField.chartLogDifferential2, NormalizedFunctionField.derivationVector, hs', Pi.smul_apply, smul_eq_mul]
    refine ⟨φ.A.mul_mem (hinv b') (hD j _), (φ.mem_and_val_mul (hinv b') (hD j _)).trans ?_⟩
    have hi := φ.mem_and_val_mul (hinv b') (hw (ChartVariable.sectionRatio b')).1
    rw [inv_mul_cancel₀ hwAux12, φ.val_one2] at hi
    simp only [V, U, Option.elim]
    rw [eq_inv_of_mul_eq_one_left hi.symm, div_eq_inv_mul]
  have hbound : ∀ α : Fin uniformThetaSelfBound.Z.n → Option (Fin (r + 1)) → F, (∀ i κ, v (α i κ) ≤ A) →
      v (Matrix.of fun i j => ∑ κ, α i κ * V κ j).det ≤
        (if IsNonarchimedean v then 1 else (G^[2] uniformThetaSelfBound.m : ℝ)) *
          N ^ (G^[2] uniformThetaSelfBound.m) * v (specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ (U ∘ L₀)) := by
    intro α hα
    have h := abs_det_row_combinations_le v α V (zero_le_one.trans hA1) hα (v.nonneg _) hmax
    obtain ⟨hc1, hcBound3⟩ := minor_size_le_growth_twice hG (g := g) hrm hgm hn
    have hPowBound8 : (N ^ g) ^ uniformThetaSelfBound.Z.n ≤ N ^ (G^[2] uniformThetaSelfBound.m) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hN1 hcBound3
    have hMBound := v.nonneg (specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ (U ∘ L₀))
    simp only [A] at h
    split_ifs at h ⊢ with hWitness
    · refine (h.2 hWitness).trans ?_
      rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right hPowBound8 hMBound
    · refine h.1.trans ?_
      rw [Fintype.card_option, Fintype.card_fin, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hPowBound8 (by positivity) (by positivity)) hMBound
      exact_mod_cast hc1
  refine ⟨U ∘ L₀, hNonzero, ?_, ?_, ?_⟩
  · refine Real.iSup_le (fun f => ?_) (by positivity)
    obtain ⟨f, hf⟩ := f
    simp only [NormalizedFunctionField.chartMinors, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨I, rfl⟩ | ⟨⟨J, i₀⟩, rfl⟩
    · change v (φ.val (Matrix.of fun i => cotangentRows uniformThetaSelfBound.Z ω (I i)).det) ≤ _
      rw [(det_mem_and_val_det2 φ (Matrix.of fun i => cotangentRows uniformThetaSelfBound.Z ω (I i)) fun i j => (hW _ _).1).2]
      have hM : (Matrix.of fun i j => φ.val ((Matrix.of fun i => cotangentRows uniformThetaSelfBound.Z ω (I i)) i j)) =
          Matrix.of fun i j => ∑ κ, β (I i) κ * V κ j := by
        ext i j
        exact (hW _ _).2
      rw [hM]
      exact hbound _ fun i κ => hβ _ _
    · let α : Fin uniformThetaSelfBound.Z.n → Option (Fin (r + 1)) → F := fun i κ =>
        if i = i₀ then κ.elim 1 fun _ => 0 else β (J i) κ
      have hmem : ∀ i j, Matrix.updateRow (Matrix.of fun i => cotangentRows uniformThetaSelfBound.Z ω (J i)) i₀
          (uniformThetaSelfBound.Z.chartLogDifferential2 (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b) i j ∈ φ.A := by
        intro i j
        rw [Matrix.updateRow_apply]
        split_ifs
        exacts [(hS j).1, (hW _ _).1]
      change v (φ.val (Matrix.updateRow (Matrix.of fun i => cotangentRows uniformThetaSelfBound.Z ω (J i)) i₀
        (uniformThetaSelfBound.Z.chartLogDifferential2 (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b)).det) ≤ _
      rw [(det_mem_and_val_det2 φ _ hmem).2]
      have hM : (Matrix.of fun i j => φ.val (Matrix.updateRow
          (Matrix.of fun i => cotangentRows uniformThetaSelfBound.Z ω (J i)) i₀
          (uniformThetaSelfBound.Z.chartLogDifferential2 (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b) i j)) =
          Matrix.of fun i j => ∑ κ, α i κ * V κ j := by
        ext i j
        simp only [Matrix.of_apply, Matrix.updateRow_apply, α]
        split_ifs
        · rw [(hS j).2, Fintype.sum_option]
          simp
        · exact (hW _ _).2
      rw [hM]
      refine hbound α fun i κ => ?_
      simp only [α]
      split_ifs
      · cases κ with
        | none => simpa using hA1
        | some l => simpa using zero_le_one.trans hA1
      · exact hβ _ _
  · intro t
    cases h : L₀ t with
    | none => exact Or.inr ⟨b', rfl, by simp [U, h]⟩
    | some l =>
      refine Or.inl ⟨l, b', rfl, ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  · intro hWitness hθ t
    cases h : L₀ t with
    | none =>
      refine Or.inr ⟨b', by simp [U, h], ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      have hσ := hs.aeval_const_mul (z b / z o) fun l => z l / z b
      rw [show (fun i => z b / z o * (z i / z b)) = fun l => z l / z o from
        funext fun i => by field_simp] at hσ
      rw [(hw _).2]
      change v (aeval (fun l => z l / z o) (specialise2 θ qs) / (z b / z o) ^ e) ≤ 1
      rw [hσ, mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero hzb hzEq)), aeval_specialise_option]
      refine ((abs_aeval_bounds_of_bounded v hq _ le_rfl fun o' => ?_).2 hWitness).trans (by simp)
      cases o' with
      | none => exact hθ
      | some l => exact hvAux l
    | some l =>
      left
      simp only [Function.comp_apply, h]
      exact (hU l).1.2.2 hWitness

end ChartLift

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem exists_effective_local_frame {G : ℕ → ℕ} (hG : Good G) (hGrowthAux3 : Size2.BoxEstimates G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k}
    {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : CotangentGenerators ρ) (hData4 : DataOfSize2 g θ ρ ω)
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded2 g qs) {e : ℕ}
    (hs : (specialise2 θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀)
    (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀) :
    ∃ 𝒢 : Finset uniformThetaSelfBound.Z.K, Field.IsAdmissible8 (G^[11] uniformThetaSelfBound.m) (fun t : uniformThetaSelfBound.T => uniformThetaSelfBound.w t) 𝒢 ∧
      (∀ j i, uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w i) ∈ 𝒢) ∧
      ∀ φ : ArithmeticCore.V.RationalPoint2 uniformThetaSelfBound.Z.K F, uniformThetaSelfBound.Z.IsSpecialization 𝒢 z φ →
      (∀ i, uniformThetaSelfBound.w i ∈ φ.A ∧ φ.val (uniformThetaSelfBound.w i) = chartPoint θ qs e z o i) →
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          ∃ I : Fin uniformThetaSelfBound.Z.n → ChartVariable r B, specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ I ≠ 0 ∧
            chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ v b ≤
              (if IsNonarchimedean v then 1 else (G^[2] uniformThetaSelfBound.m : ℝ)) *
                max 1 (v (algebraMap k F θ)) ^ (G^[2] uniformThetaSelfBound.m) * v (specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ I) ∧
            (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
                (I t = ChartVariable.differenceQuotient l b' ∨ I t = ChartVariable.shift l b')) ∨
              ∃ b' : B, b'.1 = b ∧ I t = ChartVariable.sectionRatio b') ∧
            (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (uniformThetaSelfBound.w (I t))) = 1 ∨
              ∃ b' : B, I t = ChartVariable.sectionRatio b' ∧ v (φ.val (uniformThetaSelfBound.w (I t))) ≤ 1) := by
  classical
  have hgm : g ≤ uniformThetaSelfBound.m := ((hG.lowerTail g).le.trans hm₀).trans uniformThetaSelfBound.params_bounds
  have hrm : r + 1 ≤ uniformThetaSelfBound.m := hData4.r_succ_le_size.trans hgm
  have hD : ∀ j i, uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w i) ∈ (Finset.univ.image fun p : Fin uniformThetaSelfBound.Z.n × ChartVariable r B =>
      uniformThetaSelfBound.Z.D p.1 (uniformThetaSelfBound.w p.2)) ∪ Finset.univ.image fun b' : B => (uniformThetaSelfBound.w (ChartVariable.sectionRatio b'))⁻¹ :=
    fun j i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))
  refine ⟨_, uniformThetaSelfBound.few_optimal_derivs_and_inverses hG hGrowthAux3 hrm, hD, fun φ hApprox hw v b hvb => ?_⟩
  exact uniformThetaSelfBound.exists_local_frame_of_deriv_bounds hG hρ ω hData4.exists_bounded_specialisation_eq_coeff hq hs hEvalNe50 hB hgm hrm uniformThetaSelfBound.derivation_rank_le φ (uniformThetaSelfBound.order_eq ▸ hApprox.1)
    (fun j i => hApprox.2.1 _ (hD j i))
    (fun b' => hApprox.2.1 _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b'))))
    hw v b hvb

end Vojta

end ArithmeticResults.GeneratedCotangent2
