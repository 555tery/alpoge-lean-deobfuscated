/- Reading edition
Uses a bounded primitive differential model to obtain polynomial relations among
specialized evaluation ratios and weighted combinations of differential coordinates.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
public import P.Consequences.B.BaseChangeOfCurveModels
public import P.Consequences.M.ModelHeightFromInterpolationPoints
public import P.Consequences.S.SpecializationValueArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds
open ModelHeightInterpolation SpecializationArithmetic


private lemma exists_specialized_ratio_relation (hVLoc : PlaceResidueProperties) (hFAux : DifferentialBasisProperties)
    (hModelBound5 : Constructions3 modelDegreeBound)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K) (y : K) (H : ℝ)
    (q : 𝓑.Index2 → points2 F K) (M : Type) [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M))
    (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2) (x : M → points2 F K) (z : RationalPoint2 P.L F) (i₀ : M)
    (hK : IsCurveFunctionField F K) (hOff2 : 𝓑.Smooth2) (hi₀ : i₀ ∉ insert o (Set.range j))
    (hLabelBound : ∀ i, IsGoodPoint 𝓑 y H (x i)) (hz : CompatibleSpecialization P z (Sum.elim q x))
    (hDetAux4 : (Matrix.of fun b c => residueValue (x (j c)) (𝓑.s b)).det ≠ 0)
    (hDistO : ∀ a, z.val (normalizedEvaluation P j a o) ≠ 0)
    (hGood : ∀ i ∉ insert o (Set.range j),
      z.val (normalizedEvaluation P j a₀ i) ≠ 0 ∧ z.val (normalizedFactor2 P j o a₀ a₁ i) ≠ 0) :
    ∃ (hasMonomialDominance : F[X][X]) (htu2 cutAtSix : K) (e : ℕ) (eqv : Fin (genus2 F K) ≃ 𝓑.Index2),
      e ≤ modelDegreeBound (genus2 F K) ∧
      importedIsModel hasMonomialDominance htu2 cutAtSix ∧ DegreeLe2 hasMonomialDominance (modelDegreeBound
          (genus2 F K)) ∧ hasMonomialDominance.IsPrimitive ∧
      ∀ i ∉ insert o (Set.range j), hasMonomialDominance.evalEval (z.val (ratio_const_of_sq_eq P j o a₀ a₁ i))
        (∑ a : Fin (genus2 F K), (e : F) ^ (a : ℕ) *
          (z.val (normalizedFactor2 P j o a₀ a₁ i₀) / z.val (normalizedFactor2 P j o a₀ a₁ i) *
            z.val (ratio_const_of_sq_eq P j o a₀ (eqv a) i))) = 0 := by
  classical
  have hφ : ∀ i, ∃ φ : (x i).1 →+* F, (∀ f : (x i).1, φ f = residueValue (x i) f) ∧
      (∀ c : F, residueValue (x i) (algebraMap F K c) = c) ∧ ∀ f, residueValue (x i) f ≠ 0 → f⁻¹ ∈ (x i).1 :=
    fun i => (hVLoc F K).1 (x i)
  choose φ hPhiDual hφc hVanish4 using hφ
  obtain ⟨hBasisIndep, -, -, hgen, hbij⟩ := hFAux F K 𝓑
  have hKAux6 : genus2 F K = Fintype.card 𝓑.Index2 := hgen hOff2
  have hKaehler : ∀ g : K, KaehlerDifferential.D F K g = 𝓑.D g • KaehlerDifferential.D F K 𝓑.t :=
      fun g => by
    obtain ⟨h, hh⟩ := hbij.2 (KaehlerDifferential.D F K g)
    have := congrArg 𝓑.D.liftKaehlerDifferential hh
    simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, 𝓑.hTrans4, smul_eq_mul,
      mul_one] at this
    rw [← hh, this]
  have ht_mem : ∀ i, 𝓑.t ∈ (x i).1 := fun i => ((hLabelBound i).2.2 𝓑.t (Or.inl rfl)).1
  have hs_mem : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem (ht_mem i) _) ((hLabelBound i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have hDsMem : ∀ i b, 𝓑.D (𝓑.s b) ∈ (x i).1 := fun i b => (hLabelBound i).1 _ (hs_mem i b)
  have hAlgMem4 : ∀ i (c : F), algebraMap F K c ∈ (x i).1 := fun i c => (x i).2.1 c
  have thetaLevel : ∀ i b, P.x (.inr i) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.s b)) = residueValue (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) _ (hs_mem i b)
  have hxDsMem : ∀ i b, P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) = residueValue (x i) (𝓑.D (𝓑.s b)) :=
    fun i b => hz.mem (.inr i) _ (hDsMem i b)
  set V : Matrix 𝓑.Index2 𝓑.Index2 F := Matrix.of fun b c => residueValue (x (j c)) (𝓑.s b) with hV
  have hγ : ∀ a b, inverseEvaluationEntry P j a b ∈ z.A ∧ z.val (inverseEvaluationEntry P j a b) = V⁻¹ a b := by
    intro a b
    let LevelState : Matrix 𝓑.Index2 𝓑.Index2 z.A := fun b' c => ⟨mul_vec_eq_of_cm_fixed_torsion P (.inr (j c)) b',
        (thetaLevel (j c) b').1⟩
    have h2 : z.φ.mapMatrix LevelState = V := by
      ext b' c
      change z.φ ⟨_, (thetaLevel (j c) b').1⟩ = residueValue (x (j c)) (𝓑.s b')
      rw [← val_eq_apply z (thetaLevel (j c) b').1]
      exact (thetaLevel (j c) b').2
    have hWeightEq : z.val (LevelState.det : P.L) = V.det := by
      rw [val_eq_apply z LevelState.det.2, ← h2, ← RingHom.map_det]
    have hinv : (LevelState.det : P.L)⁻¹ ∈ z.A := hz.inv _ LevelState.det.2 (by rw [hWeightEq]; exact hDetAux4)
    have hdc : inverseEvaluationEntry P j a b = (LevelState.det : P.L)⁻¹ * (LevelState.adjugate a b : P.L) := by
      have h1 : (Matrix.of fun b' c => mul_vec_eq_of_cm_fixed_torsion P (.inr (j c)) b') = z.A.subtype.mapMatrix LevelState := rfl
      simp only [inverseEvaluationEntry, h1, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
        Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [hdc]
    refine ⟨mul_mem hinv (LevelState.adjugate a b).2, ?_⟩
    rw [val_mul2 z hinv (LevelState.adjugate a b).2,
      val_inv4 z LevelState.det.2 hinv (by rw [hWeightEq]; exact hDetAux4), hWeightEq,
      val_eq_apply z (LevelState.adjugate a b).2, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul, ← h2, ← RingHom.map_adjugate]
    rfl
  have hdVal : ∀ a i, normalizedEvaluation P j a i ∈ z.A ∧
      z.val (normalizedEvaluation P j a i) = ∑ b, V⁻¹ a b * residueValue (x i) (𝓑.s b) := by
    intro a i
    have h := sum_mem_and_val_sum z Finset.univ (fun b => inverseEvaluationEntry P j a b * mul_vec_eq_of_cm_fixed_torsion P (.inr i) b)
      (fun b _ => mul_mem (hγ a b).1 (thetaLevel i b).1)
    refine ⟨h.1, ?_⟩
    rw [normalizedEvaluation, h.2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [val_mul2 z (b := mul_vec_eq_of_cm_fixed_torsion P (.inr i) b) (hγ a b).1 (thetaLevel i b).1, (hγ a b).2]
    exact congrArg (V⁻¹ a b * ·) (thetaLevel i b).2
  have hPdMem : ∀ a, ∀ i ∉ Set.range j, P.pd (.inr i) (normalizedEvaluation P j a i) ∈ z.A ∧
      z.val (P.pd (.inr i) (normalizedEvaluation P j a i)) = ∑ b, V⁻¹ a b * residueValue (x i) (𝓑.D (𝓑.s b)) := by
    intro a i hi
    rw [CurveBaseChangeProperties.pd_normalizedEval_self P j hi]
    have h := sum_mem_and_val_sum z Finset.univ (fun b => inverseEvaluationEntry P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)))
      (fun b _ => mul_mem (hγ a b).1 (hxDsMem i b).1)
    refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun b _ => ?_)⟩
    rw [val_mul2 z (hγ a b).1 (hxDsMem i b).1, (hγ a b).2, (hxDsMem i b).2]
  let l : 𝓑.Index2 → K := fun a => ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.s b
  have hl : ∀ a i, l a ∈ (x i).1 ∧ residueValue (x i) (l a) = z.val (normalizedEvaluation P j a i) := by
    intro a i
    have h := sum_mem_and_value_sum (hPhiDual i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.s b)
      (fun b _ => mul_mem (hAlgMem4 i _) (hs_mem i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(hdVal a i).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [value_mul2 (hPhiDual i) (hAlgMem4 i _) (hs_mem i b), hφc]
  have hDl : ∀ a, 𝓑.D (l a) = ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b) := by
    intro a
    simp only [l, map_sum, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
      add_zero]
  have hDEstimate2 : ∀ a, ∀ i ∉ Set.range j, 𝓑.D (l a) ∈ (x i).1 ∧
      residueValue (x i) (𝓑.D (l a)) = z.val (P.pd (.inr i) (normalizedEvaluation P j a i)) := by
    intro a i hi
    rw [hDl]
    have h := sum_mem_and_value_sum (hPhiDual i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b))
      (fun b _ => mul_mem (hAlgMem4 i _) (hDsMem i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(hPdMem a i hi).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [value_mul2 (hPhiDual i) (hAlgMem4 i _) (hDsMem i b), hφc]
  have hInvMem33 : ∀ a i, z.val (normalizedEvaluation P j a i) ≠ 0 → (normalizedEvaluation P j a i)⁻¹ ∈ z.A ∧
      z.val (normalizedEvaluation P j a i)⁻¹ = (z.val (normalizedEvaluation P j a i))⁻¹ := fun a i h =>
    ⟨hz.inv _ (hdVal a i).1 h, val_inv4 z (hdVal a i).1 (hz.inv _ (hdVal a i).1 h) h⟩
  have hwAux7 : ∀ a i, z.val (normalizedEvaluation P j a₀ i) ≠ 0 → ratio_const_of_sq_eq P j o a₀ a i ∈ z.A ∧
      z.val (ratio_const_of_sq_eq P j o a₀ a i) = z.val (normalizedEvaluation P j a i) / z.val (normalizedEvaluation P j a o) /
        (z.val (normalizedEvaluation P j a₀ i) / z.val (normalizedEvaluation P j a₀ o)) := by
    intro a i hi
    obtain ⟨m1, v1⟩ := hInvMem33 a o (hDistO a)
    obtain ⟨rho_inv_mul_rho, v2⟩ := hInvMem33 a₀ o (hDistO a₀)
    have hBound2_2 : normalizedEvaluation P j a₀ i * (normalizedEvaluation P j a₀ o)⁻¹ ∈ z.A := mul_mem (hdVal a₀ i).1 rho_inv_mul_rho
    have v3 : z.val (normalizedEvaluation P j a₀ i * (normalizedEvaluation P j a₀ o)⁻¹) ≠ 0 := by
      rw [val_mul2 z (hdVal a₀ i).1 rho_inv_mul_rho, v2]
      exact mul_ne_zero hi (inv_ne_zero (hDistO a₀))
    have hMul2 := hz.inv _ hBound2_2 v3
    have e : ratio_const_of_sq_eq P j o a₀ a i = normalizedEvaluation P j a i * (normalizedEvaluation P j a o)⁻¹ *
        (normalizedEvaluation P j a₀ i * (normalizedEvaluation P j a₀ o)⁻¹)⁻¹ := by
      simp only [ratio_const_of_sq_eq, div_eq_mul_inv]
    rw [e]
    refine ⟨mul_mem (mul_mem (hdVal a i).1 m1) hMul2, ?_⟩
    rw [val_mul2 z (mul_mem (hdVal a i).1 m1) hMul2, val_mul2 z (hdVal a i).1 m1, val_inv4 z hBound2_2 hMul2 v3,
      val_mul2 z (hdVal a₀ i).1 rho_inv_mul_rho, v1, v2]
    simp only [div_eq_mul_inv]
  have hNormNe7 : ∀ i, i ≠ o → i ∉ Set.range j → normalizedEvaluation P j a₀ i ≠ 0 →
      normalizedEvaluation P j a₁ o ≠ 0 → normalizedEvaluation P j a₀ o ≠ 0 →
      normalizedFactor2 P j o a₀ a₁ i * normalizedEvaluation P j a₀ i ^ 3 * normalizedEvaluation P j a₁ o =
        normalizedEvaluation P j a₀ o * (P.pd (.inr i) (normalizedEvaluation P j a₁ i) * normalizedEvaluation P j a₀ i -
          normalizedEvaluation P j a₁ i * P.pd (.inr i) (normalizedEvaluation P j a₀ i)) := by
    intro i hSup2 hi h0 h1 h2
    have hr : ratio_const_of_sq_eq P j o a₀ a₁ i =
        normalizedEvaluation P j a₀ o / normalizedEvaluation P j a₁ o * normalizedEvaluation P j a₁ i /
            normalizedEvaluation P j a₀ i := by
      simp only [ratio_const_of_sq_eq, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    have hκ : P.pd (.inr i) (normalizedEvaluation P j a₀ o / normalizedEvaluation P j a₁ o) = 0 := by
      simp [Derivation.leibniz_div, CurveBaseChangeProperties.pd_normalizedEval_of_ne P j hi hSup2]
    rw [normalizedFactor2, hr, Derivation.leibniz_div, Derivation.leibniz, hκ]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have hGenericAux3 : ∀ i ∉ insert o (Set.range j), i ≠ o ∧ i ∉ Set.range j := fun i hi =>
    ⟨fun h => hi (h ▸ Set.mem_insert _ _), fun h => hi (Set.mem_insert_of_mem _ h)⟩
  have hFactor : ∀ i ∉ insert o (Set.range j), normalizedFactor2 P j o a₀ a₁ i ∈ z.A ∧
      z.val (normalizedFactor2 P j o a₀ a₁ i) * z.val (normalizedEvaluation P j a₀ i) ^ 3 * z.val (normalizedEvaluation P j a₁ o) =
        z.val (normalizedEvaluation P j a₀ o) * (z.val (P.pd (.inr i) (normalizedEvaluation P j a₁ i)) *
          z.val (normalizedEvaluation P j a₀ i) - z.val (normalizedEvaluation P j a₁ i) *
            z.val (P.pd (.inr i) (normalizedEvaluation P j a₀ i))) := by
    intro i hi
    obtain ⟨hSup2, hij⟩ := hGenericAux3 i hi
    have h0 := (hGood i hi).1
    have realSquareMatrix := (hwAux7 a₁ i h0).1
    have m768693 := (hInvMem33 a₀ i h0).1
    have ms : normalizedFactor2 P j o a₀ a₁ i ∈ z.A := by
      rw [normalizedFactor2, div_eq_mul_inv]
      exact mul_mem (hz.bounded_images_form_sublattice _ _ realSquareMatrix) m768693
    refine ⟨ms, ?_⟩
    have e := congrArg z.val (hNormNe7 i hSup2 hij (ne_zero_of_val_ne_zero z h0)
      (ne_zero_of_val_ne_zero z (hDistO a₁))
      (ne_zero_of_val_ne_zero z (hDistO a₀)))
    have m0 := (hdVal a₀ i).1
    have m1 := (hdVal a₁ i).1
    have p0 := (hPdMem a₀ i hij).1
    have p1 := (hPdMem a₁ i hij).1
    rwa [val_mul2 z (mul_mem ms (pow_mem m0 3)) (hdVal a₁ o).1, val_mul2 z ms (pow_mem m0 3),
      val_pow4 z m0, val_mul2 z (hdVal a₀ o).1 (sub_mem (mul_mem p1 m0) (mul_mem m1 p0)),
      val_sub3 z (mul_mem p1 m0) (mul_mem m1 p0), val_mul2 z p1 m0, val_mul2 z m1 p0] at e
  set κ : F := z.val (normalizedEvaluation P j a₀ o) / z.val (normalizedEvaluation P j a₁ o) with hκ
  set htu2 : K := algebraMap F K κ * l a₁ / l a₀ with htSpec
  have hLowerBound : ∀ i ∉ insert o (Set.range j), residueValue (x i) (l a₀) ≠ 0 := fun i hi => by
    rw [(hl a₀ i).2]
    exact (hGood i hi).1
  have hlAux5 : l a₀ ≠ 0 := ne_zero_of_value_ne_zero (hPhiDual i₀) (hLowerBound i₀ hi₀)
  have hlInvMem : ∀ i ∉ insert o (Set.range j), (l a₀)⁻¹ ∈ (x i).1 ∧
      residueValue (x i) (l a₀)⁻¹ = (residueValue (x i) (l a₀))⁻¹ := fun i hi =>
    ⟨hVanish4 i _ (hLowerBound i hi), value_inv (hPhiDual i) (hl a₀ i).1 (hVanish4 i _ (hLowerBound i hi)) (hLowerBound i hi)⟩
  have hMemS3 : ∀ i ∉ insert o (Set.range j), htu2 ∈ (x i).1 ∧
      residueValue (x i) htu2 = z.val (ratio_const_of_sq_eq P j o a₀ a₁ i) := by
    intro i hi
    have e : htu2 = algebraMap F K κ * l a₁ * (l a₀)⁻¹ := by rw [htSpec, div_eq_mul_inv]
    rw [e]
    have m := mul_mem (hAlgMem4 i κ) (hl a₁ i).1
    refine ⟨mul_mem m (hlInvMem i hi).1, ?_⟩
    rw [value_mul2 (hPhiDual i) m (hlInvMem i hi).1, value_mul2 (hPhiDual i) (hAlgMem4 i κ) (hl a₁ i).1, hφc,
      (hlInvMem i hi).2, (hl a₁ i).2, (hl a₀ i).2, (hwAux7 a₁ i (hGood i hi).1).2, hκ]
    have := hDistO a₀
    have := hDistO a₁
    have := (hGood i hi).1
    field_simp
  have hDtu : 𝓑.D htu2 * l a₀ ^ 2 =
      algebraMap F K κ * (𝓑.D (l a₁) * l a₀ - l a₁ * 𝓑.D (l a₀)) := by
    rw [htSpec, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have hDtuMem : ∀ i ∉ insert o (Set.range j), 𝓑.D htu2 ∈ (x i).1 ∧
      residueValue (x i) (𝓑.D htu2) = z.val (normalizedFactor2 P j o a₀ a₁ i) * z.val (normalizedEvaluation P j a₀ i) := by
    intro i hi
    obtain ⟨hSup2, hij⟩ := hGenericAux3 i hi
    have wittOrder := (hLabelBound i).1 _ (hMemS3 i hi).1
    refine ⟨wittOrder, ?_⟩
    have e := congrArg (residueValue (x i)) hDtu
    obtain ⟨m0, v0⟩ := hl a₀ i
    obtain ⟨m1, v1⟩ := hl a₁ i
    obtain ⟨d0, w0⟩ := hDEstimate2 a₀ i hij
    obtain ⟨d1, hWidthBound⟩ := hDEstimate2 a₁ i hij
    rw [value_mul2 (hPhiDual i) wittOrder (pow_mem m0 2), value_pow2 (hPhiDual i) m0,
      value_mul2 (hPhiDual i) (hAlgMem4 i κ) (sub_mem (mul_mem d1 m0) (mul_mem m1 d0)), hφc,
      value_sub (hPhiDual i) (mul_mem d1 m0) (mul_mem m1 d0), value_mul2 (hPhiDual i) d1 m0,
      value_mul2 (hPhiDual i) m1 d0, v0, v1, w0, hWidthBound] at e
    have hs := (hFactor i hi).2
    have h0 := (hGood i hi).1
    have h1 := hDistO a₁
    have h2 := hDistO a₀
    rw [hκ] at e
    have key : (residueValue (x i) (𝓑.D htu2) - z.val (normalizedFactor2 P j o a₀ a₁ i) * z.val (normalizedEvaluation P j a₀ i)) *
        (z.val (normalizedEvaluation P j a₀ i) ^ 2 * z.val (normalizedEvaluation P j a₁ o)) = 0 := by
      field_simp at e
      linear_combination e - hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero _ h0) h1))
  have hDtuNe : 𝓑.D htu2 ≠ 0 := ne_zero_of_value_ne_zero (hPhiDual i₀) (by
    rw [(hDtuMem i₀ hi₀).2]
    exact mul_ne_zero (hGood i₀ hi₀).2 (hGood i₀ hi₀).1)
  have hStepError : Transcendental F htu2 := fun halg => by
    obtain ⟨c, hc⟩ := hK.2 _ halg
    exact hDtuNe (by rw [← hc]; exact 𝓑.D.map_algebraMap c)
  have hreg : ∀ (c : F) (a : 𝓑.Index2),
      (algebraMap F K c * l a) • KaehlerDifferential.D F K 𝓑.t ∈ regularDifferentials F K := by
    intro c a
    simp only [l, Finset.mul_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← mul_assoc, ← map_mul, mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (hOff2 b)
  have hRegular28 : ∀ (f : K) (c : F) (a : 𝓑.Index2), f * 𝓑.D htu2 = algebraMap F K c * l a →
      IsRegularDifferentialCoeff F htu2 f := fun f c a hf => by
    unfold IsRegularDifferentialCoeff
    rw [hKaehler htu2, smul_smul, hf]
    exact hreg c a
  set s : K := l a₀ / 𝓑.D htu2 with hsDef2
  have hs0 : s ≠ 0 := div_ne_zero hlAux5 hDtuNe
  have hRegS : IsRegularDifferentialCoeff F htu2 s :=
    hRegular28 s 1 a₀ (by rw [hsDef2, div_mul_cancel₀ _ hDtuNe, map_one, one_mul])
  have hRegTS : IsRegularDifferentialCoeff F htu2 (htu2 * s) := hRegular28 _ κ a₁ (by
    rw [hsDef2, mul_assoc, div_mul_cancel₀ _ hDtuNe, htSpec, div_mul_cancel₀ _ hlAux5])
  set scale : 𝓑.Index2 → F := fun a => z.val (normalizedFactor2 P j o a₀ a₁ i₀) * z.val (normalizedEvaluation P j a₀ o) /
    z.val (normalizedEvaluation P j a o) with hEq24
  have hScale9 : ∀ a, scale a ≠ 0 := fun a =>
    div_ne_zero (mul_ne_zero (hGood i₀ hi₀).2 (hDistO a₀)) (hDistO a)
  set σ' : 𝓑.Index2 → K := fun a => algebraMap F K (scale a) * l a / 𝓑.D htu2 with hScale34
  have hRegSigma : ∀ a, IsRegularDifferentialCoeff F htu2 (σ' a) := fun a => hRegular28 _ (scale a) a (div_mul_cancel₀ _ hDtuNe)
  have hSigmaIndep : LinearIndependent F σ' := by
    rw [Fintype.linearIndependent_iff] at hBasisIndep ⊢
    intro g hg a
    have h1 : ∀ a, g a • σ' a * 𝓑.D htu2 = ∑ b, algebraMap F K (g a * scale a * V⁻¹ a b) * 𝓑.s b := by
      intro a
      rw [smul_mul_assoc, hScale34, div_mul_cancel₀ _ hDtuNe, Algebra.smul_def, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_mul]
      ring
    have h2 : ∑ b, (∑ a, g a * scale a * V⁻¹ a b) • 𝓑.s b = 0 := by
      have h3 : (∑ a, g a • σ' a) * 𝓑.D htu2 = 0 := by rw [hg, zero_mul]
      rw [Finset.sum_mul] at h3
      simp only [h1] at h3
      rw [Finset.sum_comm] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => Algebra.smul_def _ _
    have h3 := hBasisIndep _ h2
    have hWitness : Matrix.vecMul (fun a => g a * scale a) V⁻¹ = 0 := funext fun b => by
      simpa [Matrix.vecMul, dotProduct] using h3 b
    have h4 : Matrix.vecMul (Matrix.vecMul (fun a => g a * scale a) V⁻¹) V = Matrix.vecMul 0 V := by
      rw [hWitness]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDetAux4),
      Matrix.vecMul_one,
      Matrix.zero_vecMul] at h4
    exact (mul_eq_zero.mp (congrFun h4 a)).resolve_right (hScale9 a)
  let eqv : Fin (genus2 F K) ≃ 𝓑.Index2 := (finCongr hKAux6).trans (Fintype.equivFin _).symm
  obtain ⟨e, hasMonomialDominance, he, hGProperty, hdeg, hprim⟩ := hModelBound5 F K hK htu2 s hStepError hs0 hRegS hRegTS (σ' ∘ eqv)
    (hSigmaIndep.comp _ eqv.injective) (fun a => hRegSigma (eqv a))
  refine ⟨hasMonomialDominance, htu2, _, e, eqv, he, hGProperty, hdeg, hprim, fun i hi => ?_⟩
  obtain ⟨relation_consequence_of_bounds, hDtuAux⟩ := hMemS3 i hi
  obtain ⟨wittOrder, digitInputVar⟩ := hDtuMem i hi
  have hD0 : residueValue (x i) (𝓑.D htu2) ≠ 0 := by
    rw [digitInputVar]
    exact mul_ne_zero (hGood i hi).2 (hGood i hi).1
  have hDtuInvMem : (𝓑.D htu2)⁻¹ ∈ (x i).1 := hVanish4 i _ hD0
  have hLocalMem6 := value_inv (hPhiDual i) wittOrder hDtuInvMem hD0
  have hValSigma : ∀ a, σ' a ∈ (x i).1 ∧ residueValue (x i) (σ' a) =
      z.val (normalizedFactor2 P j o a₀ a₁ i₀) / z.val (normalizedFactor2 P j o a₀ a₁ i) * z.val (ratio_const_of_sq_eq P j o a₀ a i) := by
    intro a
    have e1 : σ' a = algebraMap F K (scale a) * l a * (𝓑.D htu2)⁻¹ := div_eq_mul_inv _ _
    have m := mul_mem (hAlgMem4 i (scale a)) (hl a i).1
    rw [e1]
    refine ⟨mul_mem m hDtuInvMem, ?_⟩
    rw [value_mul2 (hPhiDual i) m hDtuInvMem, value_mul2 (hPhiDual i) (hAlgMem4 i _) (hl a i).1, hφc, hLocalMem6, digitInputVar,
      (hl a i).2, (hwAux7 a i (hGood i hi).1).2, hEq24]
    have := hDistO a
    have := hDistO a₀
    have := (hGood i hi).1
    have := (hGood i hi).2
    field_simp
  have hPowBound8 : ∀ m : ℕ, (e : K) ^ m ∈ (x i).1 ∧ residueValue (x i) ((e : K) ^ m) = (e : F) ^ m := by
    intro m
    have h : (e : K) ^ m = algebraMap F K ((e : F) ^ m) := by simp
    rw [h]
    exact ⟨hAlgMem4 i _, hφc i _⟩
  have hBoundE2 := sum_mem_and_value_sum (hPhiDual i) Finset.univ
    (fun a : Fin (genus2 F K) => (σ' ∘ eqv) a * (e : K) ^ a.val)
    (fun a _ => mul_mem (hValSigma (eqv a)).1 (hPowBound8 a.val).1)
  have hMainBound := evalEval_value_eq_zero (hPhiDual i) (hφc i) hasMonomialDominance relation_consequence_of_bounds
      hBoundE2.1 hGProperty.root
  rw [hDtuAux, hBoundE2.2] at hMainBound
  convert hMainBound using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply, value_mul2 (hPhiDual i) (hValSigma (eqv a)).1 (hPowBound8 a.val).1, (hPowBound8 a.val).2,
    (hValSigma (eqv a)).2, mul_comm]

theorem evaluation_ratio_relation_reduction : BoundedModelConsequenceAssembly := by
  intro hVLoc hFAux hModelBound5 G G' hL F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hK hOff2 _ hcard hLabelBound hz hDetAux4
    hDistO hGood
  classical
  obtain ⟨-, -, -, hgen, -⟩ := hFAux F K 𝓑
  have hgAux3 : genus2 F K = Fintype.card 𝓑.Index2 := hgen hOff2
  let good : Finset M := Finset.univ.filter fun i => i ∉ insert o (Set.range j)
  have hGoodCard : 2 * modelDegreeBound (genus2 F K) ^ 2 + 1 ≤ good.card := by
    have h1 : (insert o (Finset.univ.map j)).card ≤ Fintype.card 𝓑.Index2 + 1 :=
      (Finset.card_insert_le _ _).trans (by rw [Finset.card_map, Finset.card_univ])
    have h2 : Finset.univ \ insert o (Finset.univ.map j) ⊆ good := fun i hi => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        not_or, not_exists] at hi
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_range, not_or, not_exists]
      exact ⟨hi.1, fun x hx => hi.2 x (by simpa using hx)⟩
    have h3 := Finset.card_le_card_sdiff_add_card (s := (Finset.univ : Finset M))
      (t := insert o (Finset.univ.map j))
    have h4 := Finset.card_le_card h2
    rw [Finset.card_univ] at h3
    generalize modelDegreeBound (genus2 F K) ^ 2 = r at *
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < good.card)
  have hgd : ∀ {i}, i ∈ good → i ∉ insert o (Set.range j) := fun hi => (Finset.mem_filter.mp hi).2
  have hi₀' := hgd hi₀
  obtain ⟨hasMonomialDominance, htu2, cutAtSix, e, eqv, he, hM, hD, hP, hSolution⟩ :=
    exists_specialized_ratio_relation hVLoc hFAux hModelBound5 𝓑 y H q M P j o a₀ a₁ x z i₀ hK hOff2 hi₀' hLabelBound hz hDetAux4 hDistO
      (fun i hi => ⟨(hGood i hi).1, (hGood i hi).2.1⟩)
  have hconst := interpolation_bound_le_lift hL (genus2 F K)
  generalize hn : modelDegreeBound (genus2 F K) = n at he hD hGoodCard hconst ⊢
  obtain ⟨pt⟩ : Nonempty (Fin (2 * n ^ 2 + 1) ↪ good) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hGoodCard)
  let p : Fin (2 * n ^ 2 + 1) → F × F := fun m =>
    (z.val (ratio_const_of_sq_eq P j o a₀ a₁ (pt m)), ∑ a : Fin (genus2 F K), (e : F) ^ (a : ℕ) *
      (z.val (normalizedFactor2 P j o a₀ a₁ i₀) / z.val (normalizedFactor2 P j o a₀ a₁ (pt m)) *
        z.val (ratio_const_of_sq_eq P j o a₀ (eqv a) (pt m))))
  have hB : 0 ≤ B := (ht_nonneg4 _).trans ((hGood i₀ hi₀').2.2.1 a₀)
  have hInj27 : Function.Injective (Prod.fst ∘ p) := by
    intro m m' hmm
    by_contra hNonzero
    have hne' : (pt m : M) ≠ pt m' := fun h => hNonzero (pt.injective (Subtype.ext h))
    exact ((hGood _ (hgd (pt m).2)).2.2.2 _ (hgd (pt m').2)).1 hne' hmm
  obtain ⟨LayoutOutputIndex, hCLe12⟩ : ∃ LayoutOutputIndex : ℕ, LayoutOutputIndex = genus2 F K ^ 2 * n + 2 * genus2 F K + 1 := ⟨_, rfl⟩
  have h1 : (1 : ℝ) ≤ LayoutOutputIndex := by
    rw [hCLe12]
    exact_mod_cast Nat.le_add_left 1 _
  have hh : ∀ m, ht (p m).1 ≤ LayoutOutputIndex * (1 + B) ∧ ht (p m).2 ≤ LayoutOutputIndex * (1 + B) := by
    intro m
    have hi := hgd (pt m).2
    have hy := ht_weighted_power_sum_le (genus2 F K) n e he B hB
      (z.val (normalizedFactor2 P j o a₀ a₁ i₀) / z.val (normalizedFactor2 P j o a₀ a₁ (pt m)))
      (fun a => z.val (ratio_const_of_sq_eq P j o a₀ (eqv a) (pt m))) ((hGood i₀ hi₀').2.2.2 _ hi).2
      (fun a => (hGood _ hi).2.2.1 _)
    rw [← hCLe12] at hy
    refine ⟨?_, hy⟩
    calc ht (p m).1 ≤ B := (hGood _ hi).2.2.1 a₁
      _ ≤ LayoutOutputIndex * (1 + B) := by nlinarith
  obtain ⟨c, N, hc0, hN, hHeight⟩ := exists_rescaling_height_le_of_points hasMonomialDominance htu2 cutAtSix n hM hP hD p hInj27
    (fun m => hSolution _ (hgd (pt m).2)) (LayoutOutputIndex * (1 + B)) (by positivity) hh
  refine ⟨C (C c) * hasMonomialDominance, htu2, cutAtSix, CurveBaseChangeProperties.curveModel_const_mul hM hc0,
    CurveBaseChangeProperties.degreeLe_const_mul hD c, ?_⟩
  have hconst' : ((N * N ^ N * (N * (2 * n * LayoutOutputIndex) + 1) : ℕ) : ℝ) ≤ G' (genus2 F K) := by
    rw [hCLe12]
    exact_mod_cast hconst N hN
  have hdiff : ((N * N ^ N * (N * (2 * n * LayoutOutputIndex) + 1) : ℕ) : ℝ) * (1 + B) -
      N * ((N : ℝ) ^ N * (N * (2 * n * (LayoutOutputIndex * (1 + B))) + 1)) = N * (N : ℝ) ^ N * B := by
    push_cast
    ring
  have hpos : 0 ≤ (N : ℝ) * (N : ℝ) ^ N * B := by positivity
  calc height2 (C (C c) * hasMonomialDominance) ≤ N * ((N : ℝ) ^ N * (N * (2 * n * (LayoutOutputIndex * (1 + B))) + 1)) := hHeight
    _ ≤ ((N * N ^ N * (N * (2 * n * LayoutOutputIndex) + 1) : ℕ) : ℝ) * (1 + B) := by linarith
    _ ≤ G' (genus2 F K) * (1 + B) := by gcongr

end ArithmeticResults.Curves2
