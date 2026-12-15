/- Reading edition
Defines theta transformation and reduction conditions, establishes the geometry of
symmetric period coordinates, and constructs indices for expressions involving theta
values and Wronskians.
-/

import P.AdditionalResults.F.FourierSystemsAndProjectedCones
import P.Periods.T.ThetaJetAnalyticityAndDerivativesPart2

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def jetDeterminant2 (Ω : Matrix ν ν ℂ) (A : Option ν → RealCoordinatePair ν) : ℂ :=
  (of fun i j => jets2 Ω (A i) j).det

def TorsionCongruent (n : ℕ) (a a' : RealCoordinatePair ν) : Prop := ∃ l, a - a' = scaledLatticePoint n l

noncomputable def partialInversion (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive ForwardStep : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : ForwardStep Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) :
      ForwardStep Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : ForwardStep Ω (partialInversion i Ω)

structure ThetaTransformation3 (ν : Type) where
  map : RealCoordinatePair ν ≃ RealCoordinatePair ν
  phase : RealCoordinatePair ν → ℂ
  reducesIff : ∀ n a a', TorsionCongruent n (map a) (map a') ↔ TorsionCongruent n a a'
  map_zero : TorsionCongruent 2 (map 0) 0
  phaseNorm : ∀ a, ‖phase a‖ = 1
  phasePow : ∀ M l, Even M → phase (scaledLatticePoint M l) ^ (4 * M) = 1

def ThetaTransformation3.AffineCompatible (γ : ThetaTransformation3 ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, theta7 Ω a = c * γ.phase a * theta7 Ω' (γ.map a)) ∧ ∀ A, jetDeterminant2 Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * jetDeterminant2 Ω' fun i => γ.map (A i)) ^ 4

def ThetaTransformation3.IsBijectiveOnPeriods (γ : ThetaTransformation3 ν) : Prop :=
  (∀ Ω, IsPeriodMatrix Ω → ∃ Ω', IsPeriodMatrix Ω' ∧ γ.AffineCompatible Ω Ω') ∧ ∀ Ω', IsPeriodMatrix Ω' →
    ∃ Ω, IsPeriodMatrix Ω ∧ γ.AffineCompatible Ω Ω'

def ImaginaryPartLowerBound (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop :=
  ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def periodMatrixOfCoords (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure IsFundamentalDomain2 (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  isPeriodMatrix : ∀ Ω ∈ F, IsPeriodMatrix Ω
  reduce : ∀ Ω, IsPeriodMatrix Ω → ∃ Ω' ∈ F, Relation.ReflTransGen ForwardStep Ω Ω'
  imLowerBound : ∀ Ω ∈ F, ImaginaryPartLowerBound (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, IsPeriodMatrix Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r →
    Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : BoundedCoordinatePair ν N, 1 / 2 ≤ ‖theta7 Ω (boundedToRealPair b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → BoundedCoordinatePair ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖jetDeterminant2 Ω fun i =>
      a + boundedToRealPair (I i)‖) ∧
      ∃ q, TorsionCongruent 4 q 0 ∧ ∀ a, TorsionCongruent 2 a q → ‖theta7 Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  hDerivNondeg : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : BoundedCoordinatePair ν N, HasDerivAt (fun t : ℂ => theta7 (Ω + t • Z) (boundedToRealPair b))
      (c * theta7 Ω (boundedToRealPair b)) 0) → Z = 0

end

def JetsQuasiperiodicity : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsPeriodMatrix Ω → ∀ a,
  jets2 Ω a none = theta7 Ω a ∧
  ∀ m j, jets2 Ω (a + integerToRealPair m) j = expPiI (symplecticPairing3 a (integerToRealPair m) +
    (m.1 ⬝ᵥ m.2 : ℤ)) * jets2 Ω a j

def ReductionStepRealization : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), IsPeriodMatrix Ω → Relation.ReflTransGen ForwardStep Ω Ω' →
  ∃ γ : ThetaTransformation3 (Fin g), γ.IsBijectiveOnPeriods ∧ γ.AffineCompatible Ω Ω'

def ThetaNonvanishingInClass : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsPeriodMatrix Ω → ∀ q, ∃ a, TorsionCongruent 2 a q ∧
  theta7 Ω a ≠ 0

def ExistsComputableReductionDomain : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), IsFundamentalDomain2 (N g) (R g) F

def JetBound : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → ImaginaryPartLowerBound (1 / R) Ω →
  ∀ a j, ‖jets2 Ω a j‖ ≤ (10 * R) ^ (g + 1)

def JetsHolomorphic : Prop := ∀ (g M : ℕ) (b : BoundedCoordinatePair (Fin g) M) (j : Option (Fin g)),
  BoundedFourierSystems.HasBoundedFourierExpansion {ξ | IsPeriodMatrix (periodMatrixOfCoords M ξ)} (2 * g + 2) fun ξ =>
    j.elim 1 (fun _ => (M : ℂ)) * jets2 (periodMatrixOfCoords M ξ) (boundedToRealPair b) j

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g M : ℕ} {ξ : Sym2 (Fin g) → ℂ}

theorem period_matrix_add_smul (ξ v : Sym2 (Fin g) → ℂ) (t : ℂ) :
    periodMatrixOfCoords M (ξ + t • v) = periodMatrixOfCoords M ξ + t • periodMatrixOfCoords M v := by
  ext i j
  simp only [periodMatrixOfCoords, of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> ring

theorem period_matrix_is_symm (ξ : Sym2 (Fin g) → ℂ) : (periodMatrixOfCoords M ξ).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp only [periodMatrixOfCoords, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), Sym2.eq_swap (a := j)]

private noncomputable def periodMatrixLinearMap (g M : ℕ) :
    (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ where
  toFun := periodMatrixOfCoords M
  map_add' ξ v := by simpa using period_matrix_add_smul ξ v 1
  map_smul' t v := by
    have h0 : periodMatrixOfCoords M (0 : Sym2 (Fin g) → ℂ) = 0 := by
      ext i j
      simp [periodMatrixOfCoords]
    simpa [h0] using period_matrix_add_smul (M := M) 0 v t

private theorem siegel_period_matrix_iff :
    IsPeriodMatrix (periodMatrixOfCoords M ξ) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ (periodMatrixOfCoords M ξ).map Complex.im *ᵥ x := by
  refine ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨period_matrix_is_symm ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa using h x hx
  exact isHermitian_iff_isSymm.2 ((period_matrix_is_symm ξ).map _)

private theorem period_im_quadratic_shift (t : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (periodMatrixOfCoords M fun j => ξ j + t).map Complex.im *ᵥ x = x ⬝ᵥ (periodMatrixOfCoords M ξ).map Complex.im *ᵥ x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x))) := by
  have e : (periodMatrixOfCoords M fun j => ξ j + t).map Complex.im = (periodMatrixOfCoords M ξ).map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 2) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [periodMatrixOfCoords, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, one_apply,
      smul_eq_mul, hM,
      Complex.im_ofReal_mul, Finset.sum_add_distrib]
    split_ifs
    · simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul,
    dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

theorem eq_zero_of_period_matrix_eq_zero (hM : M ≠ 0) (h : periodMatrixOfCoords M ξ = 0) : ξ = 0 := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : ∀ i j, i ≠ j → ξ s(i, j) = 0 := fun i j hij => by
    simpa [periodMatrixOfCoords, hij, hM] using congrFun (congrFun h i) j
  funext e
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : i = j
    · subst hij
      have h2 := congrFun (congrFun h i) i
      simp only [periodMatrixOfCoords, of_apply, ite_true, Matrix.zero_apply] at h2
      rw [Finset.sum_eq_single i (fun k _ hk => h1 i k hk.symm) (by simp)] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left hM'
      rw [Pi.zero_apply]
      linear_combination h3 / 4
    · exact h1 i j hij

theorem exists_period_coords_of_is_symm (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) :
    ∃ ξ, periodMatrixOfCoords M ξ = Ω := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine ⟨Sym2.lift ⟨fun i j => (if i = j then (Ω i i - ∑ k ∈ Finset.univ.erase i,
    Ω i k) / 4 else Ω i j) / M ^ 2,
    fun i j => ?_⟩, ?_⟩
  · by_cases hij : i = j
    · rw [hij]
    · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), h.apply i j]
  · ext i j
    simp only [periodMatrixOfCoords, of_apply, Sym2.lift_mk]
    by_cases hij : i = j
    · subst hij
      have e : ∑ k ∈ Finset.univ.erase i,
          (if i = k then (Ω i i - ∑ k ∈ Finset.univ.erase i, Ω i k) / 4 else Ω i k) / (M : ℂ) ^ 2 =
          (∑ k ∈ Finset.univ.erase i, Ω i k) / M ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      rw [← Finset.add_sum_erase Finset.univ (fun k => (if i = k then _ else Ω i k) / (M : ℂ) ^ 2)
        (Finset.mem_univ i), e]
      simp only [ite_true]
      field_simp
      ring
    · simp only [ite_eq_right hij]
      field_simp
      ring

theorem is_open_period_domain : IsOpen {ξ : Sym2 (Fin g) → ℂ | IsPeriodMatrix (periodMatrixOfCoords M ξ)} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) =>
    z.2 ⬝ᵥ (periodMatrixOfCoords M z.1).map Complex.im *ᵥ z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => periodMatrixOfCoords M z.1 :=
      (periodMatrixLinearMap g M).continuous_of_finiteDimensional.comp continuous_fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < x ⬝ᵥ (periodMatrixOfCoords M η).map Complex.im *ᵥ x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (siegel_period_matrix_iff.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine siegel_period_matrix_iff.2 fun x hx => ?_
  have hInvNormPos : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left hInvNormPos).1 ((mul_pos_iff_of_pos_left hInvNormPos).1 h3)

theorem is_preconnected_period_domain :
    IsPreconnected {ξ : Sym2 (Fin g) → ℂ | IsPeriodMatrix (periodMatrixOfCoords M ξ)} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => siegel_period_matrix_iff.2 fun x hx => ?_
  have e : (periodMatrixOfCoords M (a • ξ + b • η)).map Complex.im =
      a • (periodMatrixOfCoords M ξ).map Complex.im + b • (periodMatrixOfCoords M η).map Complex.im := by
    have e1 : periodMatrixOfCoords M (a • ξ + b • η) = (a : ℂ) • periodMatrixOfCoords M ξ + (b : ℂ) • periodMatrixOfCoords M η := by
      have := (periodMatrixLinearMap g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (siegel_period_matrix_iff.1 hξ x hx) (siegel_period_matrix_iff.1 hη x hx) ha hb hab

theorem is_compact_period_preimage (hM : M ≠ 0) {K : Set (Matrix (Fin g) (Fin g) ℂ)}
    (hK : IsCompact K) :
    IsCompact {ξ : Sym2 (Fin g) → ℂ | periodMatrixOfCoords M ξ ∈ K} := by
  exact ((periodMatrixLinearMap g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => eq_zero_of_period_matrix_eq_zero hM h)).isCompact_preimage hK

theorem siegel_period_shift_of_im_nonneg (h : IsPeriodMatrix (periodMatrixOfCoords M ξ)) {t : ℂ} (ht : 0 ≤ t.im) :
    IsPeriodMatrix (periodMatrixOfCoords M fun j => ξ j + t) := by
  refine siegel_period_matrix_iff.2 fun x hx => ?_
  rw [period_im_quadratic_shift]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (siegel_period_matrix_iff.1 h x hx) (by positivity)

theorem ImaginaryPartLowerBound.isPeriodMatrix2 {ε : ℝ} (hε : 0 < ε) (h : ImaginaryPartLowerBound ε (periodMatrixOfCoords M ξ)) :
    IsPeriodMatrix (periodMatrixOfCoords M ξ) := by
  refine siegel_period_matrix_iff.2 fun x hx => lt_of_lt_of_le (mul_pos hε ?_) (h x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem ImaginaryPartLowerBound.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (2 * g + 2) * R ≤ B)
    (h : ImaginaryPartLowerBound (2 / R) (periodMatrixOfCoords M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : ImaginaryPartLowerBound (1 / R) (periodMatrixOfCoords M fun j => ξ j + t) := by
  intro x
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h3 : (M : ℝ) ^ 2 * (2 * g + 2) / B ≤ 1 / R := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) hR', one_mul]
      exact_mod_cast hB
  have h4 : (M : ℝ) ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x)) / B ≤ 1 / R * (x ⬝ᵥ x) :=
    calc _ ≤ (M : ℝ) ^ 2 * ((2 * g + 2) * (x ⬝ᵥ x)) / B := by
          gcongr
          linarith
      _ = (M : ℝ) ^ 2 * (2 * g + 2) / B * (x ⬝ᵥ x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 h1
  rw [period_im_quadratic_shift, ht]
  have h5 := h x
  have e : (2 : ℝ) / R = 1 / R + 1 / R := by ring
  rw [e, add_mul] at h5
  rw [div_mul_eq_mul_div (-1 : ℝ), neg_one_mul, neg_div]
  linarith

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

abbrev ThetaExpressionIndex (g N M : ℕ) : Type :=
  BoundedCoordinatePair (Fin g) M ⊕ BoundedCoordinatePair (Fin g) M ⊕ (Option (Fin g) → BoundedCoordinatePair (Fin g) N) × BoundedCoordinatePair
    (Fin g) M

variable {g : ℕ}

noncomputable def ThetaTransformation3.transformedJets2 (γ : ThetaTransformation3 (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (a : RealCoordinatePair (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * jets2 Ω (γ.map a) j

noncomputable def thetaExpressionValue (N M : ℕ) (a : RealCoordinatePair (Fin g)) (χ : BoundedCoordinatePair (Fin g) 2 →
    BoundedCoordinatePair (Fin g) M)
    (ρ : RealCoordinatePair (Fin g) → Option (Fin g) → ℂ) : ThetaExpressionIndex g N M → ℂ
  | .inl b => ρ (boundedToRealPair b) none ^ coordinateHeightExponent g
  | .inr (.inl b) =>
    (∏ c, ρ (boundedToRealPair (χ c)) none) ^ 4 * ρ
      (boundedToRealPair b) none ^ ((g + 2) * fourPowerFactor g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * ρ
      (a + boundedToRealPair (I i)) j).det) ^ fourPowerFactor g * ρ (boundedToRealPair b) none

def CoversQuarterClasses {M : ℕ} (χ : BoundedCoordinatePair (Fin g) 2 → BoundedCoordinatePair (Fin g) M) : Prop :=
  ∀ q : RealCoordinatePair (Fin g), TorsionCongruent 4 q 0 → ∃ c, TorsionCongruent 2 (boundedToRealPair (χ c)) q

end Reduction24

end
