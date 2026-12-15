/- Reading edition
Combines chart generation and homogeneous lifting hypotheses with differentiation
identities to construct arithmetic data for compatible models in characteristic zero.
-/

import P.Hyperbolicity.F.FiniteGenerationAcrossLogCharts

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 Filter

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ImportedModel k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem mem_log_derivation_pairs_iff {b : Fin (Y.M + 1)} {J : Submodule (Y.chart2 b) K} {w : TwistedDerivation k K} :
    w ∈ preservingFields Y b J ↔ (∀ a ∈ Y.chart2 b, w.1 a ∈ Y.chart2 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.chart2 b :=
  Iff.rfl

theorem mem_log_forms_iff {b : Fin (Y.M + 1)} {N : Submodule (Y.chart2 b) (TwistedDerivation k K)}
    {ω : Module.Dual K (TwistedDerivation k K)} : ω ∈ dualSubmodule2 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.chart2 b :=
  Iff.rfl

theorem pair_action_smul (c : K) (w : TwistedDerivation k K) (y : K) : twistedApply (c • w) y = c * twistedApply w y := by
  simp only [twistedApply, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
  ring

theorem span_eq_span_raised_degree {W : Type} [AddCommGroup W] [Module K W] (Y : ImportedModel k K) (b : Fin (Y.M + 1))
    (E t : ℕ) {R : ℕ} (f : Fin R → W) :
    Submodule.span (Y.chart2 b) (Set.range fun i => (Y.x b ^ E)⁻¹ • f i) =
      Submodule.span (Y.chart2 b) (Set.range fun j : Fin (R * (Y.M + 1)) =>
        (Y.x b ^ (E + t))⁻¹ •
          (Y.x (finProdFinEquiv.symm j).2 ^ t • f (finProdFinEquiv.symm j).1)) := by
  have hb := Y.x_ne b
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i, b), ?_⟩
    simp only [Equiv.symm_apply_apply, smul_smul]
    congr 1
    rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hb), mul_one]
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmem : (Y.x (finProdFinEquiv.symm j).2 / Y.x b) ^ t ∈ Y.chart2 b :=
      pow_mem (coord_ratio_mem_chart2 Y b _) t
    have := Submodule.smul_mem (Submodule.span (Y.chart2 b) (Set.range fun i => (Y.x b ^ E)⁻¹ • f i))
      (⟨_, hmem⟩ : Y.chart2 b) (Submodule.subset_span ⟨(finProdFinEquiv.symm j).1, rfl⟩)
    rw [SetLike.mem_coe]
    convert this using 1
    rw [Subalgebra.smul_def]
    simp only [smul_smul]
    congr 1
    rw [div_pow, pow_add, mul_inv, div_eq_mul_inv]
    ring

theorem scalar_pair_mem_log_pairs (b : Fin (Y.M + 1)) (J : Submodule (Y.chart2 b) K) :
    ((0, 1) : TwistedDerivation k K) ∈ preservingFields Y b J := by
  refine mem_log_derivation_pairs_iff.2 ⟨fun a _ => ?_, fun h _ => ?_, ?_⟩
  · simp
  · simp
  · simp

theorem pair_action_div_coord_mem_chart {b : Fin (Y.M + 1)} {J : Submodule (Y.chart2 b) K} {w : TwistedDerivation k K}
    (hw : w ∈ preservingFields Y b J) (l : Fin (Y.M + 1)) : twistedApply w (Y.x l) / Y.x b ∈ Y.chart2 b := by
  obtain ⟨h1, -, h3⟩ := mem_log_derivation_pairs_iff.1 hw
  have hb := Y.x_ne b
  have key : w.1 (Y.x l) = w.1 (Y.x l / Y.x b * Y.x b) := by rw [div_mul_cancel₀ _ hb]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at key
  have : twistedApply w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [twistedApply, key]
    field_simp
    ring
  rw [this]
  exact add_mem (h1 _ (coord_ratio_mem_chart2 Y b l)) (mul_mem (coord_ratio_mem_chart2 Y b l) h3)

theorem boundary_span_mem_chart (hS : ProductCompatibility Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) {h : K}
    (hh : h ∈ chartFunctionSpan Y₀ Y g d (b₀ b) b) : h ∈ Y.chart2 b := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact chartFunction_mem_chart hS.homogeneous (hS.hChartLe2 b) l
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem a.2 hx

theorem mul_mem_chart_submodule {b : Fin (Y.M + 1)} {J : Submodule (Y.chart2 b) K} {a h : K}
    (ha : a ∈ Y.chart2 b) (hh : h ∈ J) : a * h ∈ J := by
  simpa [Subalgebra.smul_def] using J.smul_mem ⟨a, ha⟩ hh

theorem derivation_pow_log (D : Derivation k K K) {y : K} (hy : y ≠ 0) (m : ℕ) :
    D (y ^ m) = (m : K) * y ^ m * (D y / y) := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

theorem normalized_pair_action_mem_submodule {b : Fin (Y.M + 1)} {J : Submodule (Y.chart2 b) K} {w : TwistedDerivation k K} {E : ℕ}
    (hw : (Y.x b ^ E)⁻¹ • w ∈ preservingFields Y b J) {h : K} (hh : h ∈ J) (D : ℕ) :
    (w.1 (h * Y.x b ^ D) + (D : K) * w.2 * (h * Y.x b ^ D)) / Y.x b ^ (E + D) ∈ J := by
  obtain ⟨-, h2, h3⟩ := mem_log_derivation_pairs_iff.1 hw
  have hb := Y.x_ne b
  have hmem := add_mem (h2 h hh) (nsmul_mem (mul_mem_chart_submodule h3 hh) D)
  convert hmem using 1
  rw [nsmul_eq_mul, Derivation.leibniz, derivation_pow_log _ hb]
  simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem derivation_aeval_eq_sum_pderiv27 {N : ℕ} (x : Fin N → K) (D : Derivation k K K) (F : MvPolynomial (Fin N) k) :
    D (aeval x F) = ∑ j, aeval x (pderiv j F) * D (x j) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hs : ∀ j, aeval x (pderiv j (p * X i)) =
        aeval x (pderiv j p) * x i + if j = i then aeval x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hji : j = i
      · subst hji
        simp
        ring
      · simp [hji, Ne.symm hji, mul_comm]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    simp_rw [hs, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem homogeneous_pair_action_identity {N : ℕ} (x : Fin N → K) (w : TwistedDerivation k K) {F : MvPolynomial (Fin N) k}
    {D : ℕ} (hF : F.IsHomogeneous D) :
    ∑ j, twistedApply w (x j) * aeval x (pderiv j F) = w.1 (aeval x F) + (D : K) * w.2 * aeval x F := by
  have he := congrArg (aeval x) hF.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, nsmul_eq_mul, map_natCast] at he
  rw [derivation_aeval_eq_sum_pderiv27, show (D : K) * w.2 * aeval x F = w.2 * ((D : K) * aeval x F) by ring, ← he,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [twistedApply]
  ring

theorem eventually_exists_homogeneous_lift (hF : EventualHomogeneousSpanExpansion) (Y : ImportedModel k K) (e : ℕ) {w : K}
    (hw : ∀ b, w / Y.x b ^ e ∈ Y.chart2 b) :
    ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k, F.IsHomogeneous (e + t) ∧
      aeval Y.x F = Y.x c ^ t * w := by
  have := hF k K Y 1 0 e (fun _ => 1) w fun b => by
    have hm := Submodule.smul_mem (Submodule.span (Y.chart2 b) (Set.range fun _ : Fin 1 =>
      (1 : K) / Y.x b ^ 0)) (⟨_, hw b⟩ : Y.chart2 b) (Submodule.subset_span ⟨0, rfl⟩)
    convert hm using 1
    simp [Subalgebra.smul_def]
  filter_upwards [this] with t ht c
  obtain ⟨A, hA, hAx⟩ := ht c
  exact ⟨A 0, hA 0, by simpa using hAx.symm⟩

theorem isHomogeneous_of_degree_eq {N : ℕ} {F : MvPolynomial (Fin N) k} {a c : ℕ} (h : a = c)
    (hF : F.IsHomogeneous a) : F.IsHomogeneous c :=
  h ▸ hF

theorem arithmeticData_nonempty [CharZero k] (hS : ProductCompatibility Y₀ Y g d n b₀) (hT : CommonTwistedChartGenerators)
    (hF : EventualHomogeneousSpanExpansion) : Nonempty (DualLatticeSpanData Y₀ Y g d b₀) := by
  classical
  obtain ⟨R, hKPow, ν, hν⟩ := hT k K (TwistedDerivation k K) Y (fun b => fieldsOn Y₀ Y g d b₀ b)
    (fun b => log_pairs_on_fg b) (log_pairs_change_chart hS)
  obtain ⟨P, E2, ω, hω⟩ := hT k K (Module.Dual K (TwistedDerivation k K)) Y
    (fun b => dualLatticeAt Y₀ Y g d b₀ b) (fun b => formsOn_fg hS b) (formsOn_change_chart hS)
  obtain ⟨S, GeometricPointStabilizers, β, hβ⟩ := hT k K K Y (fun b => chartFunctionSpan Y₀ Y g d (b₀ b) b)
    (fun b => boundary_span_fg b) (boundary_span_change_chart hS)
  have hNu : ∀ b i, (Y.x b ^ hKPow)⁻¹ • ν i ∈ fieldsOn Y₀ Y g d b₀ b := fun b i => by
    rw [hν b]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hFormMem : ∀ b a, (Y.x b ^ E2)⁻¹ • ω a ∈ dualLatticeAt Y₀ Y g d b₀ b := fun b a => by
    rw [hω b]
    exact Submodule.subset_span ⟨a, rfl⟩
  have hBetaLtSub : ∀ b l, (Y.x b ^ GeometricPointStabilizers)⁻¹ • β l ∈ chartFunctionSpan Y₀ Y g d (b₀ b) b := fun b l => by
    rw [hβ b]
    exact Submodule.subset_span ⟨l, rfl⟩
  have hSigma4 : ∀ i l b, twistedApply (ν i) (Y.x l) / Y.x b ^ (hKPow + 1) ∈ Y.chart2 b := fun i l b => by
    have := pair_action_div_coord_mem_chart (hNu b i) l
    rw [pair_action_smul] at this
    convert this using 1
    have := Y.x_ne b
    rw [pow_succ]
    field_simp
  have hContAux : ∀ i a b, ω a (ν i) / Y.x b ^ (hKPow + E2) ∈ Y.chart2 b := fun i a b => by
    have := (mem_log_forms_iff.1 (hFormMem b a)) _ (hNu b i)
    convert this using 1
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    have := Y.x_ne b
    rw [pow_add]
    field_simp
  have huc : ∀ a b, ω a (0, 1) / Y.x b ^ E2 ∈ Y.chart2 b := fun a b => by
    have := (mem_log_forms_iff.1 (hFormMem b a)) _ (scalar_pair_mem_log_pairs b _)
    convert this using 1
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_div]
  have hBetaLe2 : ∀ l b, β l / Y.x b ^ GeometricPointStabilizers ∈ Y.chart2 b := fun l b => by
    have := boundary_span_mem_chart hS b (hBetaLtSub b l)
    rwa [smul_eq_mul, inv_mul_eq_div] at this
  have hu : ∀ a, ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (E2 + t) ∧ aeval Y.x F = Y.x c ^ t * ω a (0, 1) :=
    fun a => eventually_exists_homogeneous_lift hF Y E2 (huc a)
  have hB : ∀ l, ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (GeometricPointStabilizers + t) ∧ aeval Y.x F = Y.x c ^ t * β l :=
    fun l => eventually_exists_homogeneous_lift hF Y GeometricPointStabilizers (hBetaLe2 l)
  obtain ⟨t, htLower, hut, hBt⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_all.2 hu).and (eventually_all.2 hB))).exists
  choose U hUtHom hUtEval using hut
  choose bPoly hBtHom hBtEval using hBt
  let theta_transport_of_fixes_level_eight : Fin R → Fin S → Fin (Y.M + 1) → K := fun i l c' =>
    (ν i).1 (Y.x c' ^ t * β l) + ((GeometricPointStabilizers + t : ℕ) : K) * (ν i).2 * (Y.x c' ^ t * β l)
  have hwk : ∀ i l c' b, theta_transport_of_fixes_level_eight i l c' / Y.x b ^ (GeometricPointStabilizers + (hKPow + t)) ∈
      Submodule.span (Y.chart2 b) (Set.range fun l' => β l' / Y.x b ^ GeometricPointStabilizers) := fun i l c' b => by
    have hh : (Y.x c' / Y.x b) ^ t * ((Y.x b ^ GeometricPointStabilizers)⁻¹ • β l) ∈ chartFunctionSpan Y₀ Y g d (b₀ b) b :=
      mul_mem_chart_submodule (pow_mem (coord_ratio_mem_chart2 Y b c') t) (hBetaLtSub b l)
    have := normalized_pair_action_mem_submodule (hNu b i) hh (GeometricPointStabilizers + t)
    have e1 : (Y.x c' / Y.x b) ^ t * ((Y.x b ^ GeometricPointStabilizers)⁻¹ • β l) * Y.x b ^ (GeometricPointStabilizers + t) =
        Y.x c' ^ t * β l := by
      have := Y.x_ne b
      rw [smul_eq_mul, div_pow, pow_add]
      field_simp
    rw [e1, show hKPow + (GeometricPointStabilizers + t) = GeometricPointStabilizers + (hKPow + t) by omega, hβ b] at this
    have hLevelSet : (Set.range fun l' => β l' / Y.x b ^ GeometricPointStabilizers) =
        Set.range fun l' => (Y.x b ^ GeometricPointStabilizers)⁻¹ • β l' := by
      congr 1
      funext l'
      rw [smul_eq_mul, inv_mul_eq_div]
    rw [hLevelSet]
    exact this
  have hK : ∀ i l c', ∀ᶠ T in atTop, ∀ c, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
      (∀ l', (A l').IsHomogeneous (hKPow + t + T)) ∧
        Y.x c ^ T * theta_transport_of_fixes_level_eight i l c' = ∑ l', aeval Y.x (A l') * β l' :=
    fun i l c' => hF k K Y S GeometricPointStabilizers (hKPow + t) β (theta_transport_of_fixes_level_eight i l c') (hwk i l c')
  have hσ : ∀ i l, ∀ᶠ T in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (hKPow + 1 + (T + t)) ∧
        aeval Y.x F = Y.x c ^ (T + t) * twistedApply (ν i) (Y.x l) :=
    fun i l => (tendsto_add_atTop_nat t).eventually (eventually_exists_homogeneous_lift hF Y (hKPow + 1) (hSigma4 i l))
  have hθ : ∀ i a, ∀ᶠ T in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (hKPow + E2 + (T + t)) ∧ aeval Y.x F = Y.x c ^ (T + t) * ω a (ν i) :=
    fun i a => (tendsto_add_atTop_nat t).eventually (eventually_exists_homogeneous_lift hF Y (hKPow + E2) (hContAux i a))
  obtain ⟨T, hCardSigma2, hThetaMem17, hKT⟩ := ((eventually_all.2 fun i => eventually_all.2 (hσ i)).and
    ((eventually_all.2 fun i => eventually_all.2 (hθ i)).and
      (eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 (hK i l)))).exists
  choose sigmaPoly isHomogeneous_sigma aeval_sigma using hCardSigma2
  choose thetaPoly2 isHomogeneous_theta aeval_theta using hThetaMem17
  choose Af isHomogeneous_aux hEvalCoord using hKT
  have hkv : ∀ i m c' c, aeval Y.x (∑ varIdx, sigmaPoly i varIdx c * pderiv varIdx (bPoly m c')) =
      Y.x c ^ t * ∑ l'', aeval Y.x (Af i m c' c l'') * β l'' := by
    intro i m c' c
    rw [map_sum]
    simp_rw [map_mul, aeval_sigma, mul_assoc, ← Finset.mul_sum]
    rw [homogeneous_pair_action_identity Y.x (ν i) (hBtHom m c'), hBtEval, ← hEvalCoord i m c' c]
    simp only [theta_transport_of_fixes_level_eight]
    ring
  refine ⟨{
    R := R * (Y.M + 1), P := P * (Y.M + 1), S := S * (Y.M + 1)
    e := hKPow + (T + t) + 1, kf := E2 + (t - 1), eB := GeometricPointStabilizers + t
    ν := fun j => Y.x (finProdFinEquiv.symm j).2 ^ (T + t) • ν (finProdFinEquiv.symm j).1
    ω := fun a => Y.x (finProdFinEquiv.symm a).2 ^ t • ω (finProdFinEquiv.symm a).1
    β := fun l => Y.x (finProdFinEquiv.symm l).2 ^ t • β (finProdFinEquiv.symm l).1
    σ := fun j l => sigmaPoly (finProdFinEquiv.symm j).1 l (finProdFinEquiv.symm j).2
    θ := fun j a => X (finProdFinEquiv.symm a).2 ^ t *
      thetaPoly2 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm j).2
    u := fun a => U (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    B := fun l => bPoly (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
    hOneLeE7 := by omega
    heBPos := by omega
    hSigmaHom := fun j l => isHomogeneous_of_degree_eq (by omega) (isHomogeneous_sigma _ _ _)
    hThetaHom := fun j a => isHomogeneous_of_degree_eq (by omega) ((isHomogeneous_X_pow _ t).mul (isHomogeneous_theta _ _ _))
    hUHom := fun a => isHomogeneous_of_degree_eq (by omega) (hUtHom _ _)
    hBHom := fun l => hBtHom _ _
    hSigmaEval2 := fun j l => by rw [aeval_sigma, pair_action_smul]
    hThetaEval3 := fun j a => by
      simp only [map_mul, map_pow, aeval_X, aeval_theta, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring
    hUEval3 := fun a => by simp only [hUtEval, LinearMap.smul_apply, smul_eq_mul]
    hBEval := fun l => by rw [hBtEval, smul_eq_mul]
    hSpanNu := fun b => (hν b).trans (by
      rw [Nat.add_sub_cancel]; exact span_eq_span_raised_degree Y b hKPow (T + t) ν)
    hSpanOmega := fun b => (hω b).trans (by
      rw [show E2 + (t - 1) + 1 = E2 + t by omega]; exact span_eq_span_raised_degree Y b E2 t ω)
    hSpanBeta := fun b => (hβ b).trans (span_eq_span_raised_degree Y b GeometricPointStabilizers t β)
    eval_pairing_cancels := fun j l => ?_ }⟩
  refine ⟨fun l' => if (finProdFinEquiv.symm l').2 = (finProdFinEquiv.symm j).2 then
      Af (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
        (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm l').1 else 0, fun l' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact isHomogeneous_of_degree_eq (by omega) (isHomogeneous_aux _ _ _ _ _)
    · exact isHomogeneous_zero _ _ _
  · rw [hkv, map_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Equiv.symm_apply_apply, map_mul, apply_ite (aeval Y.x), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hBtEval]
    ring

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
