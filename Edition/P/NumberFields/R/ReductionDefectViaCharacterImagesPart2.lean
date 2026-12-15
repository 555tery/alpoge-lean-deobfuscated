/- Reading edition
Uses independence of distinct ring characters and stacked matrix images to derive a
reduction defect bound from the assumed prime bound.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

universe u

section FieldRingLemmas
variable {K G T : Type} [Field K] [CommRing G]

private theorem span_character_evaluations_eq_top (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra hNonzero
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNonzero)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0)) (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def stackMatrices {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : FiniteRankModel.{u} K}

private theorem map_stackMatrices_eq_stack (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ} (hDataZ : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (stackMatrices s R) = SubmoduleModel.Sub.stack fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), act2 M.W (R τ) x = fun k => act2 M.W (stackMatrices s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact SubmoduleModel.Sub.mem_pi2.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => SubmoduleModel.Sub.mem_map2.1 (SubmoduleModel.Sub.mem_pi2.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        act2 M.W (R τ) w = (if τ = σ then (1 : K) else 0) • act2 M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, act2 M.W (R τ) w = v τ • act2 M.W (R τ) (z σ) := by
        intro v hvSpan
        induction hvSpan using Submodule.span_induction with
        | mem v hvSpan =>
          obtain ⟨a, rfl⟩ := hvSpan
          exact ⟨act2 M.W (ρ a) (z σ), hDataZ a ⟨z σ, hz σ, rfl⟩, fun τ => by rw [← arithmeticAction_mul_apply, hR, arithmeticAction_smul_apply]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ hvSpan hv' =>
          obtain ⟨w, hw, e⟩ := hvSpan
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw', fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ hvSpan =>
          obtain ⟨w, hw, e⟩ := hvSpan
          exact ⟨c • w, Z.1.smul_mem c hw, fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [span_character_evaluations_eq_top s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem sum_rel_character_images_le (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ} (hDataZ : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (SubmoduleModel.Sub.stack fun τ : s => Z'.map (R τ)) (SubmoduleModel.Sub.stack fun τ : s => Z.map (R τ)) :=
        (MeasuredSystem.rel_stack _ _ _).symm
    _ = M.rel (Z'.map (stackMatrices s R)) (Z.map (stackMatrices s R)) := by
        rw [map_stackMatrices_eq_stack s χ hχ R ρ hR hZ', map_stackMatrices_eq_stack s χ hχ R ρ hR hDataZ]
    _ ≤ M.rel Z' Z := MeasuredSystem.rel_map_le _ _ _ _

end FieldRingLemmas


section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem expand_scalar_matrix_apply {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    restrictScalarsMatrix b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k = i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [restrictScalarsMatrix]
  · simp [restrictScalarsMatrix, h]

private theorem intMatrixCast_mul2 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : intMatrixCast L (s * t) = intMatrixCast L s * intMatrixCast L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem expand_intMatrixCast {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℤ) :
    restrictScalarsMatrix b (intMatrixCast 𝔽 t) = intMatrixCast ℚ (matrixTensorIdentity n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [restrictScalarsMatrix, matrixTensorIdentity, intMatrixCast, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem repr_integral_basis_cast {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem expand_integral_scalar_cast {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    restrictScalarsMatrix b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) = intMatrixCast ℚ (restrictScalarsMatrix ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [expand_scalar_matrix_apply, intMatrixCast, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← repr_integral_basis_cast hb]
    push_cast
    rfl
  · simp

private theorem expanded_scalar_mul_replicated {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t =
      matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t * restrictScalarsMatrix ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, expand_scalar_matrix_apply, matrixTensorIdentity, mul_comm]

private theorem reduction_matrix_mul_expanded_scalar (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    residueBasisMatrix ω π κ * intMatrixCast (algClosureZMod π.1) (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) = π.upper_companion a • residueBasisMatrix ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.upper_companion (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : algClosureZMod π.1) = π.upper_companion a * π.upper_companion (ω j) := by
    have h1 : ∀ j', π.upper_companion (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : algClosureZMod π.1) =
        π.upper_companion ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, residueBasisMatrix, expand_scalar_matrix_apply, intMatrixCast, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, residueBasisMatrix, expand_scalar_matrix_apply, intMatrixCast, h]

private theorem intMatrixCast_mul_reduction_matrix (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    intMatrixCast (algClosureZMod π.1) t * residueBasisMatrix ω π ι = residueBasisMatrix ω π κ * intMatrixCast (algClosureZMod π.1) (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, residueBasisMatrix, matrixTensorIdentity, intMatrixCast, mul_comm]

end Extension

section Stable
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω)

private theorem embed_map_integral_scalar_le {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (intMatrixCast ℚ (restrictScalarsMatrix ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← expand_integral_scalar_cast E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]
  exact U.1.smul_mem _ hx

private theorem red_embed_map_integral_scalar_le (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (intMatrixCast (algClosureZMod P) (restrictScalarsMatrix ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.red_shift_bounds P _ _).1.trans ((A.red P).monotone (embed_map_integral_scalar_le E U a))

end Stable

theorem reduction_bound_of_prime_bound : ReductionDefectBoundFromWittResidues := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (intMatrixCast 𝔽 t)) = (E.st.e ι S).map (intMatrixCast ℚ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, expand_intMatrixCast]
  refine le_trans ?_ (A.red_shift_bounds P (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P, E.reduce2 ⟨P, τ⟩ (S.map (intMatrixCast 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (intMatrixCast ℚ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t)))).map (residueBasisMatrix ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [EquivariantScalarExtension.reduce2, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P, (E.reduce2 ⟨P, τ⟩ S).map (intMatrixCast _ t) =
      ((A.red P (E.st.e ι S)).map (intMatrixCast (algClosureZMod P) (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t))).map (residueBasisMatrix ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [EquivariantScalarExtension.reduce2, SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, intMatrixCast_mul_reduction_matrix]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (intMatrixCast ℚ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t)))).map
      (intMatrixCast (algClosureZMod P) (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (intMatrixCast ℚ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact red_embed_map_integral_scalar_le E P _ a
  have hDataZ : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map (intMatrixCast (algClosureZMod P) (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t))).map
      (intMatrixCast (algClosureZMod P) (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (intMatrixCast (algClosureZMod P) (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [SubmoduleModel.Sub.map_map2, ← intMatrixCast_mul2, expanded_scalar_mul_replicated, intMatrixCast_mul2, ← SubmoduleModel.Sub.map_map2]
    exact SubmoduleModel.Sub.map_mono2 _ (red_embed_map_integral_scalar_le E P S a)
  refine sum_rel_character_images_le s (fun τ => Pair.upper_companion ⟨P, τ⟩) ?_ (fun τ => residueBasisMatrix ω ⟨P, τ⟩ κ)
    (fun a => intMatrixCast (algClosureZMod P) (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) (fun τ a => reduction_matrix_mul_expanded_scalar ⟨P, τ⟩ a)
    hDataZ hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end ArithmeticCore.NumberFields
