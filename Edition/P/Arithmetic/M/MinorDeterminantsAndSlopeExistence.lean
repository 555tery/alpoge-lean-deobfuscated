/- Reading edition
Introduces the coefficient distortion constant of a basis, bounds valuations of
nonsingular minors by powers of it times volumes, and combines these estimates to prove
the slope existence step.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SlopeExistence

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem val_det_le_prod_row_sup (b : Valuation Ω ℝ≥0) {m : ℕ} (M : Matrix (Fin m) (Fin m) Ω) :
    b M.det ≤ ∏ i, Finset.univ.sup fun j => b (M i j) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Valuation.map_sum_le b fun σ _ => ?_
  have hs : b (Equiv.Perm.sign σ • ∏ i, M.transpose (σ i) i) = b (∏ i, M.transpose (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · rw [one_smul]
    · rw [Units.neg_smul, one_smul, Valuation.map_neg]
  rw [hs, map_prod]
  exact Finset.prod_le_prod fun i _ =>
    Finset.le_sup (f := fun j => b (M i j)) (Finset.mem_univ (σ i))

theorem exists_nonsingular_submatrix {m n : ℕ} (G : Matrix (Fin m) (Fin n) Ω)
    (hG : ∀ v : Fin m → Ω, (∀ k, ∑ i, v i * G i k = 0) → v = 0) :
    ∃ S : Fin m → Fin n, (G.submatrix id S).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hSpan, hli⟩ :=
    exists_linearIndependent' Ω (fun k i => G i k : Fin n → Fin m → Ω)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hEvalZero : ∀ v : Fin m → Ω, (∀ j, ∑ i, v i * G i (a j) = 0) → v = 0 := by
    intro v hWitness
    refine hG v fun k => ?_
    let φ : (Fin m → Ω) →ₗ[Ω] Ω := ∑ i, v i • LinearMap.proj i
    have hφ : ∀ c, φ c = ∑ i, v i * c i := fun c => by simp [φ]
    have hle : Submodule.span Ω (Set.range ((fun k i => G i k : Fin n → Fin m → Ω) ∘ a)) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, Function.comp_apply]
      exact hWitness j
    have hk : (fun i => G i k) ∈
        Submodule.span Ω (Set.range ((fun k i => G i k : Fin n → Fin m → Ω) ∘ a)) := by
      rw [hSpan]; exact Submodule.subset_span ⟨k, rfl⟩
    have := hle hk
    rwa [LinearMap.mem_ker, hφ] at this
  have hrows : LinearIndependent Ω (fun i (j : κ) => G i (a j)) := by
    rw [Fintype.linearIndependent_iff]
    intro v hWitness i
    refine congrFun (hEvalZero v fun j => ?_) i
    have := congrFun hWitness j
    simpa [Finset.sum_apply] using this
  have h1 := hrows.fintype_card_le_finrank
  have h2 := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h1 h2
  let σ : Fin m ≃ κ := (Fintype.equivFinOfCardEq (le_antisymm h2 h1)).symm
  refine ⟨a ∘ σ, fun hd => ?_⟩
  obtain ⟨v, hNz2, hWitness⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  refine hNz2 (hEvalZero v fun j => ?_)
  have := congrFun hWitness (σ.symm j)
  simpa [Matrix.vecMul, dotProduct] using this

theorem exists_coeff_sup_bound (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {n : ℕ} (e : Fin n → V)
    (he : LinearIndependent Ω e) (hL : HasOrthogonalBasis b ν (Submodule.span Ω (Set.range e))) :
    ∃ M : ℝ≥0, ∀ a : Fin n → Ω,
      Finset.univ.sup (fun k => b (a k)) ≤ M * ν (∑ k, a k • e k) := by
  obtain ⟨s, d, hd, hNear⟩ := hL
  have hP : ∀ i, ∃ P : Fin n → Ω, ∑ k, P k • e k = d i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).mp
      (by rw [← hd]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose P hP using hP
  refine ⟨Finset.univ.sup fun integrable_fderiv_smul : Fin s × Fin n => b (P integrable_fderiv_smul.1 integrable_fderiv_smul.2), fun a => ?_⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin s → Ω, ∑ i, a' i • d i = ∑ k, a k • e k :=
    (Submodule.mem_span_range_iff_exists_fun Ω).mp (by
      rw [hd]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hsum : ∑ i, a' i • d i = ∑ k, (∑ i, a' i * P i k) • e k := by
    simp_rw [← hP, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hCoord : ∀ k, a k = ∑ i, a' i * P i k := by
    have := Fintype.linearIndependent_iff.mp he (fun k => a k - ∑ i, a' i * P i k) (by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hsum, ha', sub_self])
    exact fun k => sub_eq_zero.mp (this k)
  rw [← ha', hNear a']
  refine Finset.sup_le fun k _ => ?_
  rw [hCoord k]
  refine Valuation.map_sum_le b fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (Finset.le_sup (f := fun integrable_fderiv_smul : Fin s × Fin n => b (P integrable_fderiv_smul.1 integrable_fderiv_smul.2))
    (Finset.mem_univ (i, k))) (Finset.le_sup (f := fun i => b (a' i)) (Finset.mem_univ i))
    zero_le zero_le

def coeffDistortion (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {n : ℕ} (e : Fin n → V) : ℝ≥0 :=
  max 1 (⨆ a : Fin n → Ω, Finset.univ.sup (fun k => b (a k)) / ν (∑ k, a k • e k))

theorem coeff_sup_le_distortion_mul (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {n : ℕ} (e : Fin n → V) (M : ℝ≥0)
    (hM : ∀ a : Fin n → Ω, Finset.univ.sup (fun k => b (a k)) ≤ M * ν (∑ k, a k • e k))
    (a : Fin n → Ω) :
    Finset.univ.sup (fun k => b (a k)) ≤ coeffDistortion b ν e * ν (∑ k, a k • e k) := by
  have hbdd : BddAbove (Set.range fun a : Fin n → Ω =>
      Finset.univ.sup (fun k => b (a k)) / ν (∑ k, a k • e k)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨a, rfl⟩
    by_cases h0 : ν (∑ k, a k • e k) = 0
    · simp [h0]
    · exact (div_le_iff₀ (pos_iff_ne_zero.mpr h0)).mpr (hM a)
  by_cases h0 : ν (∑ k, a k • e k) = 0
  · have := hM a
    rw [h0, mul_zero] at this
    rw [h0, mul_zero]
    exact this
  · calc Finset.univ.sup (fun k => b (a k))
        = Finset.univ.sup (fun k => b (a k)) / ν (∑ k, a k • e k) * ν (∑ k, a k • e k) :=
          (div_mul_cancel₀ _ h0).symm
      _ ≤ coeffDistortion b ν e * ν (∑ k, a k • e k) := by
        gcongr
        exact le_max_of_le_right (le_ciSup hbdd a)

theorem distortion_eq_one_of_orthonormal {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {n : ℕ} {e : Fin n → V}
    (hNear : IsOrthonormal2 b ν e) : coeffDistortion b ν e = 1 := by
  refine max_eq_left (ciSup_le fun a => ?_)
  rw [hNear a]
  exact div_self_le_one _

theorem distortion_eq_of_twist (b b' : Valuation Ω ℝ≥0) (ν ν' : V → ℝ≥0) {n : ℕ} (e : Fin n → V)
    (γ : Ω ≃ Ω) (hb : ∀ x, b' x = b (γ x))
    (hν : ∀ a : Fin n → Ω, ν' (∑ k, a k • e k) = ν (∑ k, γ (a k) • e k)) :
    coeffDistortion b' ν' e = coeffDistortion b ν e := by
  unfold coeffDistortion
  congr 1
  have hs : Function.Surjective fun a : Fin n → Ω => fun k => γ (a k) :=
    fun c => ⟨fun k => γ.symm (c k), by simp⟩
  simp_rw [hb, hν]
  unfold iSup
  conv_rhs => rw [← hs.range_comp]
  rfl

theorem val_minor_det_le_pow_mul_volume (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {m n : ℕ} (e : Fin n → V)
    (f : Fin m → V) (G : Matrix (Fin m) (Fin n) Ω) (hf : ∀ i, f i = ∑ k, G i k • e k)
    (S : Fin m → Fin n) (K : ℝ≥0) (hK0 : 0 < K)
    (hK : ∀ a : Fin n → Ω, Finset.univ.sup (fun k => b (a k)) ≤ K * ν (∑ k, a k • e k)) :
    b (G.submatrix id S).det ≤ K ^ m * determinantNorm Ω ν f := by
  rw [← div_le_iff₀' (pow_pos hK0 m)]
  refine le_ciInf fun g => ?_
  rw [div_le_iff₀' (pow_pos hK0 m)]
  have hu : ∀ i, ∑ j, g.1 i j • f j = ∑ k, (g.1 * G) i k • e k := by
    intro i
    simp_rw [hf, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hDetAux4 : (G.submatrix id S).det = ((g.1 * G).submatrix id S).det := by
    have : (g.1 * G).submatrix id S = g.1 * G.submatrix id S := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, Matrix.det_mul, g.2, one_mul]
  rw [hDetAux4]
  refine (val_det_le_prod_row_sup b _).trans ?_
  calc ∏ i, Finset.univ.sup (fun j => b (((g.1 * G).submatrix id S) i j))
      ≤ ∏ i, K * ν (∑ j, g.1 i j • f j) := Finset.prod_le_prod fun i _ => by
        rw [hu i]
        exact (Finset.sup_le fun j _ => Finset.le_sup (f := fun k => b ((g.1 * G) i k))
          (Finset.mem_univ (S j))).trans (hK fun k => (g.1 * G) i k)
    _ = K ^ m * ∏ i, ν (∑ j, g.1 i j • f j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem dim_le_add_log_of_le {x v K : ℝ≥0} {m n : ℕ} (hx : 0 < x) (hK : 1 ≤ K) (hmn : m ≤ n)
    (h : x ≤ K ^ m * v) : size2 v ≤ size2 x + n * Real.log K := by
  have hK0 : (0 : ℝ) < K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hWitness : (0 : ℝ) < v := by
    rcases (zero_le : 0 ≤ v).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h
      exact absurd h (not_le.mpr hx)
    · exact_mod_cast h0
  have h1 : Real.log x ≤ m * Real.log K + Real.log v := by
    have := Real.log_le_log (by exact_mod_cast hx)
      (show (x : ℝ) ≤ (K : ℝ) ^ m * v by exact_mod_cast h)
    rwa [Real.log_mul (pow_pos hK0 m).ne' hWitness.ne', Real.log_pow] at this
  have h2 : (m : ℝ) * Real.log K ≤ n * Real.log K :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (Real.log_nonneg (by exact_mod_cast hK))
  unfold size2
  linarith

theorem span_fin_basis_eq (U : Submodule Ω V) [Module.Finite Ω U] :
    Submodule.span Ω (Set.range fun k => (Module.finBasis Ω U k : V)) = U := by
  have : (Set.range fun k => (Module.finBasis Ω U k : V)) =
      U.subtype '' Set.range (Module.finBasis Ω U) := by
    rw [← Set.range_comp]; rfl
  rw [this, ← Submodule.map_span, (Module.finBasis Ω U).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem linear_independent_fin_basis (U : Submodule Ω V) [Module.Finite Ω U] :
    LinearIndependent Ω fun k => (Module.finBasis Ω U k : V) :=
  (Module.finBasis Ω U).linearIndependent.map' U.subtype U.ker_subtype

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem firstMoment_mono3 (hM : MeanValueAxioms L t) {φ ψ : NormalizedPlace L t → ℝ} (hφ : IsAdmissiblePlaceFunction φ) (hψ : IsAdmissiblePlaceFunction ψ)
    (h : ∀ b, φ b ≤ ψ b) : mean2 φ ≤ mean2 ψ := by
  have hd : IsAdmissiblePlaceFunction fun b => ψ b - φ b := hM.map₂ (fun x y => y - x) φ ψ (by simp) hφ hψ
  have heq : ψ = φ + fun b => ψ b - φ b := by funext b; simp
  rw [heq, hM.linear2.add _ _ hφ hd]
  have := hM.linear2.nonneg _ hd (fun b => sub_nonneg.mpr (h b))
  linarith

end SlopeExistence

open Module SlopeExistence
open scoped NNReal

theorem slope_existence_step_holds : SlopeExistenceStep := by
  intro hNoeth hM hSub hB hInduction8 L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν W hW
  have hML : MeanValueAxioms L t := hM L Ω t hb
  rcases isEmpty_or_nonempty (NormalizedPlace L t) with hE | hNonzero
  · refine ⟨0, fun W' _ => ?_⟩
    have h0 : ∀ U : Submodule Ω V, avgLogCovolume ν U = 0 := by
      intro U
      have hp := hML.product 1 one_ne_zero
      unfold avgLogCovolume
      rw [← hp.2]
      congr 1
      funext b
      exact isEmptyElim b
    simp [h0]
  obtain ⟨prodB⟩ := hNonzero
  obtain ⟨s, d, hd, -⟩ := hW.1 prodB
  have hFinite4 : FiniteDimensional Ω W := hd ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range d)
  let B := Module.finBasis Ω W
  let e : Fin (finrank Ω W) → V := fun k => (B k : V)
  have hWEq8 : Submodule.span Ω (Set.range e) = W := span_fin_basis_eq W
  have heIndependent : LinearIndependent Ω e := linear_independent_fin_basis W
  obtain ⟨-, -, ⟨N, hwAux7⟩, hNear⟩ :=
    hB L Ω t hb V V V ν (finrank Ω W) e (by rw [hWEq8]; exact hW) heIndependent
  let θ : NormalizedPlace L t → ℝ := fun b => (finrank Ω W : ℝ) * Real.log (coeffDistortion b.1 (ν b) e)
  have hθ : IsAdmissiblePlaceFunction θ := by
    refine ⟨⟨N, fun b b' hbb' => ?_⟩, ?_⟩
    · obtain ⟨γ, hγ⟩ := hML.conj N b b' hbb'
      simp only [θ]
      rw [distortion_eq_of_twist b.1 b'.1 (ν b) (ν b') e γ.toEquiv hγ (hwAux7 γ b b' hγ)]
    · obtain ⟨a, ha, imported_bound_spec⟩ := hNear
      exact ⟨a, ha, fun b hb1 => by simp [θ, distortion_eq_one_of_orthonormal (imported_bound_spec b hb1)]⟩
  have hbound : ∀ W' ≤ W, avgLogCovolume ν W' ≤ mean2 θ := by
    intro W' hW'
    have hWFinite : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
    have hmn : finrank Ω W' ≤ finrank Ω W := Submodule.finrank_mono hW'
    let B' := Module.finBasis Ω W'
    let f : Fin (finrank Ω W') → V := fun i => (B' i : V)
    have hSpanEq19 : Submodule.span Ω (Set.range f) = W' := span_fin_basis_eq W'
    have hfIndependent : LinearIndependent Ω f := linear_independent_fin_basis W'
    have hSubspace2 : HasGaloisOrthonormalBasis ν W' := hSub L Ω t hb V V V ν W W' hW hW'
    obtain ⟨basisData2, hDegBound4, -, -⟩ :=
      hB L Ω t hb V V V ν (finrank Ω W') f (by rw [hSpanEq19]; exact hSubspace2) hfIndependent
    rw [hSpanEq19] at hDegBound4
    have hResult3 : ∀ i, f i ∈ W := fun i => hW' (B' i).2
    let G : Matrix (Fin (finrank Ω W')) (Fin (finrank Ω W)) Ω := fun i k => B.repr ⟨f i, hResult3 i⟩ k
    have hG : ∀ i, f i = ∑ k, G i k • e k := by
      intro i
      have := congrArg Subtype.val (B.sum_repr ⟨f i, hResult3 i⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have hKernelTrivial : ∀ v : Fin (finrank Ω W') → Ω, (∀ k, ∑ i, v i * G i k = 0) → v = 0 := by
      intro v hWitness
      have h0 : ∑ i, v i • f i = 0 := by
        simp_rw [hG, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul, hWitness, zero_smul, Finset.sum_const_zero]
      funext i
      exact Fintype.linearIndependent_iff.mp hfIndependent v h0 i
    obtain ⟨S, hS⟩ := exists_nonsingular_submatrix G hKernelTrivial
    have hp := hML.product _ hS
    have hPoint4 : ∀ b : NormalizedPlace L t, size2 (determinantNorm Ω (ν b) f) ≤ size2 (b.1 (G.submatrix id S).det) + θ b := by
      intro b
      obtain ⟨M, hM⟩ := exists_coeff_sup_bound b.1 (ν b) e heIndependent (by rw [hWEq8]; exact hW.1 b)
      have hK1 : 1 ≤ coeffDistortion b.1 (ν b) e := le_max_left _ _
      exact dim_le_add_log_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hS)) hK1 hmn
        (val_minor_det_le_pow_mul_volume b.1 (ν b) e f G hG S _ (zero_lt_one.trans_le hK1)
          (coeff_sup_le_distortion_mul b.1 (ν b) e M hM))
    have hsum : IsAdmissiblePlaceFunction fun b => size2 (b.1 (G.submatrix id S).det) + θ b :=
      hML.map₂ (fun x y => x + y) _ _ (by simp) hp.1 hθ
    calc avgLogCovolume ν W' = mean2 fun b => size2 (determinantNorm Ω (ν b) f) := hDegBound4
      _ ≤ mean2 fun b => size2 (b.1 (G.submatrix id S).det) + θ b := firstMoment_mono3 hML basisData2 hsum hPoint4
      _ = mean2 θ := by
        rw [show (fun b => size2 (b.1 (G.submatrix id S).det) + θ b) =
          (fun b => size2 (b.1 (G.submatrix id S).det)) + θ from rfl,
          hML.linear2.add _ _ hp.1 hθ, hp.2, zero_add]
  refine ⟨max 0 (mean2 θ - avgLogCovolume ν W), fun W' hW' => ?_⟩
  have hWFinite : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
  rcases eq_or_lt_of_le (Submodule.finrank_mono hW') with h | h
  · have : W' = W := Submodule.eq_of_le_of_finrank_eq hW' h
    subst this
    simp
  · have h1 : (1 : ℝ) ≤ (finrank Ω W : ℝ) - finrank Ω W' := by
      have : ((finrank Ω W' + 1 : ℕ) : ℝ) ≤ (finrank Ω W : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith
    have h2 := hbound W' hW'
    have ha : 0 ≤ max 0 (mean2 θ - avgLogCovolume ν W) := le_max_left _ _
    have haAux6 : mean2 θ - avgLogCovolume ν W ≤ max 0 (mean2 θ - avgLogCovolume ν W) := le_max_right _ _
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h1)]

end ArithmeticCore.ValuedFunctionFields
