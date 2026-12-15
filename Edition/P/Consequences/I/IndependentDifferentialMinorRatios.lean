/- Reading edition
Shows how evaluation determinants transform under changes of derivation basis and obtains
algebraically independent ratios of minors with a common nonzero denominator.
-/

module
public import P.Consequences.W.WeightedChartCoefficientDeterminants
public import P.Consequences.D.DifferentialDeterminantRatios

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction
open NumberField Height Module MvPolynomial StatementData ArithmeticCore.V ArithmeticCore.V.Vojta

private theorem eval_det_change_basis {K : Type} [Field K] [CharZero K] {p m d : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K)
    (b b' : Basis (Fin d) K (Derivation ℚ K K)) (J : Fin d → Fin p) :
    (Matrix.of fun i t => ∑ l, V (J i) l * b' t (z l)).det =
      (Matrix.of fun i t => ∑ l, V (J i) l * b t (z l)).det * (b.toMatrix b').det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i t
  have h : ∀ x, b' t x = ∑ u, b.toMatrix b' u t * b u x := by
    intro x
    conv_lhs => rw [← b.sum_toMatrix_smul_self b' t]
    rw [NoNumberFieldSpecialisation.derivation_finset_sum_apply]
    simp [smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.mul_apply, h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => by ring

private theorem basis_change_det_ne_zero {K M : Type} [Field K] [AddCommGroup M] [Module K M] {d : ℕ}
    (b b' : Basis (Fin d) K M) : (b.toMatrix b').det ≠ 0 := by
  have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem exists_independent_eval_det_ratios (S : ProductCompatibility) (g : ℕ) (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ)
    (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.InChart2 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value2 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (hPreserves3 : ∀ D, PreservesFormImage w D → D = 0)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (hNonzero : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => coordinateGenerators θ lam y t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => coordinateGenerators θ lam y t))
      (coordinateGenerators θ lam y i)) {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (j₀ : Fin N) :
    ∃ J : Fin (d + 1) → Fin d → Fin p, selectedRowDet S θ lam y hθ n o j₀ shiftDerivation (J 0) ≠ 0 ∧
      AlgebraicIndependent ℚ fun s : Fin d =>
        selectedRowDet S θ lam y hθ n o j₀ shiftDerivation (J s.succ) / selectedRowDet S θ lam y hθ n o j₀ shiftDerivation (J 0) := by
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let V : Fin p → Fin (S.r + 1) → gen (coordinateGenerators θ lam y) := coeff S θ lam y hθ n o j₀
  let z : Fin (S.r + 1) → gen (coordinateGenerators θ lam y) := trivialAbelianVariety S θ lam y j₀
  have hnNonneg : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have hwW : ∀ D : Derivation S.E C C, w D = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    have h := (hy j₀).2.2.2 D i
    rw [nsmul_eq_mul] at h
    have h2 : w D i = (n j₀ : C)⁻¹ * ∑ b, lam (i, b) • S.ω.value2 b (o j₀) (fun l => y (j₀, l)) D := by
      rw [h, inv_mul_cancel_left₀ hnNonneg]
    rw [h2]
    simp only [importedLogForms.value2, Algebra.smul_def, Finset.mul_sum, V, z, coeff, normalizedCoeffValue, trivialAbelianVariety, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hClosed4 : ∀ (D D' : Derivation S.E C C) i, D (w D' i) - D' (w D i) = w ⁅D, D'⁆ i := by
    intro D D' i
    have hWitness : ∀ X : Derivation S.E C C,
        (n j₀ : C) * w X i = ∑ b, lam (i, b) • S.ω.value2 b (o j₀) (fun l => y (j₀, l)) X := fun X => by
      rw [← nsmul_eq_mul]; exact ((hy j₀).2.2.2 X i).symm
    have hc : ∀ b, D (S.ω.value2 b (o j₀) (fun l => y (j₀, l)) D') - D' (S.ω.value2 b (o j₀) (fun l => y (j₀, l)) D) =
        S.ω.value2 b (o j₀) (fun l => y (j₀, l)) (⁅D, D'⁆ : Derivation S.E C C) := by
      intro b
      have hFunEq11 : (⇑(⁅D.restrictScalars S.k, D'.restrictScalars S.k⁆ : Derivation S.k C C) : C → C) = ⇑(⁅D, D'⁆ : Derivation S.E C C) :=
        funext fun a => by simp [Derivation.commutator_apply]
      have h := S.closed C (o j₀) (fun l => y (j₀, l)) (hy j₀).2.2.1 b (D.restrictScalars S.k)
        (D'.restrictScalars S.k)
      rw [hFunEq11] at h
      exact h
    have hmul : ∀ (X : Derivation S.E C C) (c : C), X ((n j₀ : C) * c) = (n j₀ : C) * X c := fun X c => by
      simp [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul]
    refine mul_left_cancel₀ hnNonneg ?_
    rw [mul_sub, ← hmul, ← hmul, hWitness, hWitness, hWitness, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.map_smul, Derivation.map_smul, ← smul_sub, hc]
  have hStepAux10 : ∀ D, w D = 0 → PreservesFormImage w D := fun D hD u => ⟨⁅D, u⁆, funext fun i => by
    have h := hClosed4 D u i
    rw [hD] at h
    simpa using h⟩
  have hinj : ∀ D : Derivation S.E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0 :=
    fun D h => hPreserves3 D (hStepAux10 D (by rw [hwW]; exact h))
  have hPreserves : ∀ D, PreservesFormImage (fun (D : Derivation S.E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0 :=
    fun D h => hPreserves3 D (by rw [funext hwW]; exact h)
  have hNonzero19 : ∃ D : Derivation S.E C C, D ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := hNonzero
    let x : gen (coordinateGenerators θ lam y) := ⟨coordinateGenerators θ lam y t₀, IntermediateField.subset_adjoin _ _ ⟨t₀, rfl⟩⟩
    have hStepError : Transcendental ℚ (coordinateGenerators θ lam y t₀) := hind.transcendental ⟨t₀, ht₀⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : Derivation ℚ (gen (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y)), δ x ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : IsAlgebraic (⊥ : IntermediateField ℚ (gen (coordinateGenerators θ lam y))) x :=
        GeneratedCotangent2.isAlgebraic_of_derivations_vanish ⊥ fun D _ => h D
      haveI : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ (gen (coordinateGenerators θ lam y))) :=
        Algebra.IsAlgebraic.of_finite ℚ _
      exact hStepError ((h1.restrictScalars ℚ).algHom (gen (coordinateGenerators θ lam y)).val)
    obtain ⟨Δ, hΔ⟩ := NoNumberFieldSpecialisation.exists_derivation_extension4 (gen (coordinateGenerators θ lam y)) hE δ
    refine ⟨Δ, fun h0 => hδ (Subtype.ext ?_)⟩
    have h := hΔ x
    rw [h0] at h
    simpa using h.symm
  have hfg : ∃ (m : ℕ) (ξ : Fin m → gen (coordinateGenerators θ lam y)), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, adjoin_pair_coords_eq_top (coordinateGenerators θ lam y)⟩
  obtain ⟨hSubNeZero, hDescend5, hDerivConditions⟩ :=
    NoNumberFieldSpecialisation.descend_derivation_conditions (gen (coordinateGenerators θ lam y)) hfg hE V z hNonzero19 hinj hPreserves
  have hK : (⊤ : IntermediateField ℚ (gen (coordinateGenerators θ lam y))).FG :=
    ⟨Finset.univ.image (pairCoords (coordinateGenerators θ lam y)), by simpa using adjoin_pair_coords_eq_top (coordinateGenerators θ lam y)⟩
  obtain ⟨d', integral_of_inputs, J, -, hJNonneg, hIndep44⟩ := NoNumberFieldSpecialisation.exists_algIndep_det_ratios hK V z hSubNeZero hDescend5 hDerivConditions
  have hd : d' = d := by
    have h1 := Module.finrank_eq_card_basis shiftDerivation
    have h2 := Module.finrank_eq_card_basis integral_of_inputs
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hd
  have hP := basis_change_det_ne_zero shiftDerivation integral_of_inputs
  have hm : ∀ s, (Matrix.of fun i t => ∑ l, V (J s i) l * integral_of_inputs t (z l)).det =
      selectedRowDet S θ lam y hθ n o j₀ shiftDerivation (J s) * (shiftDerivation.toMatrix integral_of_inputs).det :=
    fun s => eval_det_change_basis V z shiftDerivation integral_of_inputs (J s)
  refine ⟨J, fun h => hJNonneg (by rw [hm, h, zero_mul]), ?_⟩
  have hFunEq11 : (fun s : Fin _ => selectedRowDet S θ lam y hθ n o j₀ shiftDerivation (J s.succ) / selectedRowDet S θ lam y hθ n o j₀ shiftDerivation (J 0)) =
      fun s => (Matrix.of fun i t => ∑ l, V (J s.succ i) l * integral_of_inputs t (z l)).det /
        (Matrix.of fun i t => ∑ l, V (J 0 i) l * integral_of_inputs t (z l)).det := by
    funext s
    rw [hm, hm, mul_div_mul_right _ _ hP]
  rw [hFunEq11]
  exact hIndep44

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
