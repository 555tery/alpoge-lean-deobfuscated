/- Reading edition
Uses diagonal derivative evaluations to establish linear independence and combines nonzero
minors with inverse matrix bounds to control derivations.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.L.LogJacobianTranscendenceCriterion

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.TensorValuationExtension ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound.DerivationCriterion Matrix

section Homogeneous5
variable {τ K : Type} [Field K]

private theorem alg_of_size_mono2 (y : τ → K) {a a' : ℕ} {x : K} (h : AlgOfSize2 a y x)
    (ha : a ≤ a') : AlgOfSize2 a' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans ha, hs.trans (Nat.pow_le_pow_right (by norm_num) ha)⟩, he⟩

private theorem alg_of_size_zero (y : τ → K) : AlgOfSize2 1 y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  norm_num

end Homogeneous5

variable {G : ℕ → ℕ}

private theorem alg_of_size_zero_and_one (hL : Size2.BoxEstimates G) (hG : Good G) (E : IndependentParameterField) {a : ℕ} (ha : G 1 ≤ a) :
    AlgOfSize2 a E.y 0 ∧ AlgOfSize2 a E.y 1 := by
  have h0 := alg_of_size_zero E.y
  have h1 := (hL.1 E 1 0 0 h0 h0).2.2.2.2.2 1 (by norm_num)
  rw [Int.cast_one] at h1
  exact ⟨alg_of_size_mono2 E.y h0 ((hG.lowerTail 1).trans_le ha).le, alg_of_size_mono2 E.y h1 ha⟩

private theorem alg_of_size_inv_matrix_entry (hL : Size2.BoxEstimates G) (hG : Good G) (E : IndependentParameterField) {n a : ℕ}
    (M : Matrix (Fin n) (Fin n) E.K) (hn : n ≤ a) (hPairZeroOne : AlgOfSize2 a E.y 0 ∧ AlgOfSize2 a E.y 1)
    (hM : ∀ i j, AlgOfSize2 a E.y (M i j)) (i j : Fin n) :
    AlgOfSize2 (G (G (G a))) E.y (M⁻¹ i j) := by
  have hn' : Fintype.card (Fin n) ≤ a := by simpa using hn
  have hadj : AlgOfSize2 (G a) E.y (M.adjugate i j) := by
    rw [adjugate_apply]
    refine (hL.2.1 E a (Fin n)).2 _ hn' fun k l => ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [hPairZeroOne.2, hPairZeroOne.1]
    · exact hM k l
  have hDetSize4 : AlgOfSize2 (G a) E.y M.det := (hL.2.1 E a (Fin n)).2 M hn' hM
  have hinv := (hL.1 E (G a) _ _ hDetSize4 hDetSize4).2.2.2.1
  have hAdjoinEq3 := alg_of_size_mono2 E.y hadj (hG.lowerTail (G a)).le
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hL.1 E (G (G a)) _ _ hinv hAdjoinEq3).2.1

private theorem coordinate_card_le_size (X : GaussianRayAgreement) {g : ℕ} (hS : X.Size2 g) :
    Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

private theorem alg_of_size_coordinate_derivation (hL : Size2.BoxEstimates G) (hG : Good G) (X : GaussianRayAgreement) {g : ℕ}
    (hS : X.Size2 g) (a : Fin X.s) {x : X.K} (hx : AlgOfSize2 g X.y x) :
    AlgOfSize2 (G (G g)) X.y (X.D a x) := by
  let E : IndependentParameterField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := coordinate_card_le_size X hS
  have hCardCast : Fintype.card E.τ ≤ G g := hcard.trans (hG.lowerTail g).le
  refine (hL.2.2.2.2.2.2.2.1 E (G g) (X.D a) x ⟨hCardCast, hCardCast, fun l => ?_⟩
    (alg_of_size_mono2 X.y hx (hG.lowerTail g).le))
  have hg : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨l⟩) hcard
  have hPairZeroOne := alg_of_size_zero_and_one hL hG E (hG.1 hg)
  change AlgOfSize2 (G g) X.y (X.D a (X.y l))
  rcases l with k | i
  · have hk : X.y (.inl k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    rw [X.vertical a _ hk]
    exact hPairZeroOne.1
  · change AlgOfSize2 (G g) X.y (X.D a (X.T i))
    rw [X.dual]
    split_ifs
    exacts [hPairZeroOne.2, hPairZeroOne.1]

private theorem linearIndependent_of_diagonal_action {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (D : ι → Derivation ℚ K K) (u w : ι → K) (hw : ∀ l, w l ≠ 0)
    (h : ∀ k l, D k (u l) = if k = l then w l else 0) : LinearIndependent K D := by
  refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
  have h1 := congrArg (fun d : Derivation ℚ K K => d (u l)) hc
  simp only [sum_smul_derivations_apply, h, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Derivation.zero_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_right (hw l)

private theorem exists_det_submatrix_ne_zero_of_left_inverse {K : Type} [Field K] {m n : ℕ} (N : Matrix (Fin n) (Fin m) K)
    (P : Matrix (Fin m) (Fin n) K) (h : N * P = 1) :
    ∃ R : Fin n → Fin m, (P.submatrix R id).det ≠ 0 := by
  have hAction4 : N * P = fun i => ∑ j, N i j • P j := by
    ext i l
    simp [mul_apply, Finset.sum_apply]
  have key :
      (N * P).det = ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det := by
    rw [hAction4]
    change (detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).toMultilinearMap
      (fun i => ∑ j, N i j • P j) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have h1 : ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det ≠ 0 := by
    rw [← key, h, det_one]
    exact one_ne_zero
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨f, right_ne_zero_of_mul hf⟩

theorem bounded_derivations_of_dual_expansion : DerivationDetCriterionStep := by
  intro dual hComp12 G G' hLift2 hL X g hS
  have hG := hLift2.1
  let E : IndependentParameterField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := coordinate_card_le_size X hS
  have hsg : X.s ≤ g := le_trans (by simp) hcard
  have hInd2 : ∀ {x : X.K} (i : ℕ), i ≤ 99 → AlgOfSize2 (G^[i] g) X.y x →
      AlgOfSize2 (G' g) X.y x :=
    fun i hi hx => alg_of_size_mono2 X.y hx (hLift2.le le_rfl hi)
  refine ⟨fun ξ hξ hDetSize4 => ?_, fun b t ht hind => ?_⟩
  · set M : Matrix (Fin X.s) (Fin X.s) X.K := Matrix.of fun a i => X.D a (ξ i) / ξ i with hM
    have hdet' : M.det ≠ 0 := hDetSize4
    let D : Fin X.s → Derivation ℚ X.K X.K := fun c => ∑ a, M⁻¹ c a • X.D a
    have hD : relativeDerivationSpace X.κ D ξ := by
      refine ⟨fun c x hx => ?_, fun c j => ?_⟩
      · change (∑ a, M⁻¹ c a • X.D a) x = 0
        rw [sum_smul_derivations_apply]
        exact Finset.sum_eq_zero fun a _ => by rw [X.vertical a x hx, mul_zero]
      · change (∑ a, M⁻¹ c a • X.D a) (ξ j) / ξ j = _
        have h2 := congrFun (congrFun (nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet')) c) j
        rw [mul_apply, one_apply] at h2
        rw [sum_smul_derivations_apply, Finset.sum_div]
        simp_rw [mul_div_assoc]
        exact h2
    have hXiNeZero : ∀ j, ξ j ≠ 0 := fun j hj => by
      have h1 := hD.2 j j
      rw [hj, div_zero] at h1
      simp at h1
    have hDXi : ∀ c j, D c (ξ j) = if c = j then ξ j else 0 := fun c j => by
      have h1 := hD.2 c j
      rw [div_eq_iff (hXiNeZero j)] at h1
      rw [h1]
      split_ifs <;> simp
    refine ⟨D, hD, hD.1, linearIndependent_of_diagonal_action D ξ ξ hXiNeZero hDXi, fun c i => ?_⟩
    have hValEq14 : D c (X.T i) = M⁻¹ c i := by
      change (∑ a, M⁻¹ c a • X.D a) (X.T i) = _
      simp [X.dual]
    rw [hValEq14]
    have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos c).ne') hsg
    have hEntrySize2 : ∀ a i, AlgOfSize2 (G (G (G (G g)))) X.y (M a i) := fun a i => by
      have hEvalNe := alg_of_size_coordinate_derivation hL hG X hS a (hξ i)
      have hXi := alg_of_size_mono2 X.y (hξ i) (hG.le_growth_iterate 2 g)
      have hinv := (hL.1 E (G (G g)) _ _ hXi hXi).2.2.2.1
      have hDeriv16 := alg_of_size_mono2 X.y hEvalNe (hG.lowerTail _).le
      have := (hL.1 E (G (G (G g))) _ _ hDeriv16 hinv).2.1
      rw [hM, of_apply, div_eq_mul_inv]
      exact this
    have hPairZeroOne := alg_of_size_zero_and_one hL hG E (a := G (G (G (G g))))
      ((hG.1 hg1).trans (hG.le_growth_iterate 3 (G g)))
    exact hInd2 7 (by norm_num) (alg_of_size_inv_matrix_entry hL hG E M (hsg.trans (hG.le_growth_iterate 4 g)) hPairZeroOne hEntrySize2 c i)
  · classical
    obtain ⟨B, hsub, hB⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) hind.to_subtype_range
    obtain ⟨D', hD'⟩ := dual X.K X.κ B Subtype.val hB
    let F : Fin b → Derivation ℚ X.K X.K := fun k => D' ⟨t k, hsub ⟨k, rfl⟩⟩
    have hF : ∀ k l, F k (t l) = if k = l then 1 else 0 := fun k l => by
      have h := hD'.2 ⟨t k, hsub ⟨k, rfl⟩⟩ ⟨t l, hsub ⟨l, rfl⟩⟩
      by_cases hkLeLam : k = l
      · subst hkLeLam
        simpa using h
      · have hNonzero : (⟨t k, hsub ⟨k, rfl⟩⟩ : B) ≠ ⟨t l, hsub ⟨l, rfl⟩⟩ :=
          fun e => hkLeLam (hind.injective (congrArg Subtype.val e))
        simpa [hkLeLam, hNonzero] using h
    have hExp := hComp12 X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩
    let P : Matrix (Fin X.s) (Fin b) X.K := Matrix.of fun j l => X.D j (t l)
    let N : Matrix (Fin b) (Fin X.s) X.K := Matrix.of fun k j => F k (X.T j)
    have hNormAux : N * P = 1 := by
      ext k l
      have h := congrArg (fun d : Derivation ℚ X.K X.K => d (t l)) (hExp (F k) (hD'.1 _))
      simp only [sum_smul_derivations_apply] at h
      rw [mul_apply, one_apply, ← hF, h]
      rfl
    obtain ⟨R, hR⟩ := exists_det_submatrix_ne_zero_of_left_inverse N P hNormAux
    have hRInjective : Function.Injective R := by
      intro r₁ r₂ h
      by_contra hNonzero
      exact hR (det_zero_of_row_eq hNonzero (by ext l; simp [h]))
    have hbs : b ≤ X.s := by simpa using Fintype.card_le_of_injective R hRInjective
    set Q := P.submatrix R id with hQ
    let D : Fin b → Derivation ℚ X.K X.K := fun k => ∑ r, Q⁻¹ k r • X.D (R r)
    have hDNe : ∀ k l, D k (t l) = if k = l then 1 else 0 := fun k l => by
      have h2 := congrFun (congrFun (nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hR)) k) l
      rw [mul_apply, one_apply] at h2
      change (∑ r, Q⁻¹ k r • X.D (R r)) (t l) = _
      rw [sum_smul_derivations_apply]
      exact h2
    refine ⟨D, ⟨fun k x hx => ?_, hDNe⟩, fun k x hx => ?_,
      linearIndependent_of_diagonal_action D t 1 (fun _ => one_ne_zero) (by simpa using hDNe), fun k i => ?_⟩
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_smul_derivations_apply]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_smul_derivations_apply]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne') hsg
      by_cases h : ∃ r, R r = i
      · obtain ⟨r₀, rfl⟩ := h
        have hValEq14 : D k (X.T (R r₀)) = Q⁻¹ k r₀ := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T (R r₀)) = _
          simp [X.dual, hRInjective.eq_iff]
        rw [hValEq14]
        have hEntrySize2 : ∀ r l, AlgOfSize2 (G (G g)) X.y (Q r l) := fun r l =>
          alg_of_size_coordinate_derivation hL hG X hS (R r) (ht l)
        have hPairZeroOne := alg_of_size_zero_and_one hL hG E (a := G (G g)) ((hG.1 hg1).trans (hG.lowerTail _).le)
        exact hInd2 5 (by norm_num)
          (alg_of_size_inv_matrix_entry hL hG E Q ((hbs.trans hsg).trans (hG.le_growth_iterate 2 g)) hPairZeroOne hEntrySize2 k r₀)
      · simp only [not_exists] at h
        have hValEq14 : D k (X.T i) = 0 := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T i) = _
          rw [sum_smul_derivations_apply]
          exact Finset.sum_eq_zero fun r _ => by simp [X.dual, h r]
        rw [hValEq14]
        exact alg_of_size_mono2 X.y (alg_of_size_zero X.y)
          (hLift2.le (i := 0) hg1 (by norm_num))

end ArithmeticCore.V.Main7.Main9
