/- Reading edition
Constructs replicated block rows and weights, proves local frame preservation and combines
coordinate shift and weighted distance estimates to establish the lift distance reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped NNReal BigOperators
open Matrix

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace LiftDistance

theorem linear_independent_replicated_rows {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have hWitness : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM hWitness) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]

variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]

def replicatedBlockRows (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then tripleForm w' β (k β') else 0

def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l

omit [DecidableEq ι] in
theorem triple_form_shift_eq_sum (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    tripleForm u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * tripleForm u α (k β) := by
  simp only [tripleForm, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring


theorem compatible_shift_of_triple_form_eq_zero [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, tripleForm w α (k β) = 0) (i : ι) :
    IsRowFormPullback (shift k i) (Sum.elim w w') fun α => replicatedBlockRows w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, tripleForm (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [triple_form_shift_eq_sum]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [tripleForm, Fintype.sum_sum_type, replicatedBlockRows]
    · rw [triple_form_shift_eq_sum]
      simp [tripleForm, Fintype.sum_sum_type, Fintype.sum_prod_type, replicatedBlockRows, mul_comm]

theorem local_frame_replicated_block_rows {A : LocalExpansionData} (P : A.pairConsistencyIndicator) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜 → A.CoordPolynomial) (k : σ' → 𝒜 → ℤ) (hw : IsFrameAtPrime P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => tripleForm w' β (k β')).det)) :
    IsFrameAtPrime P (replicatedBlockRows (ι := ι) w w' k) := by
  set f : A.CoordPolynomial →+* PrimeCoordinates.PrimeFieldClosure P.1 := WittVector.constantCoeff.comp P.2 with hf
  have hDetOne5 : (Matrix.of fun β β' => f (tripleForm w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => tripleForm w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => tripleForm w' β (k β')) =
        Matrix.of fun β β' => f (tripleForm w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine linear_independent_replicated_rows (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw hDetOne5
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [replicatedBlockRows]
  · simp only [Matrix.of_apply, replicatedBlockRows, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp

variable {n : ℕ}

def singleBlockWeights2 (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0

def scaledBaseWeights (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0

theorem sum_block_weights_dist_bound {A : LocalExpansionData} (S : IntervalDimensionModel A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : WeightedBoundEstimates) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    hRelation3 S (∑ i : Fin N, singleBlockWeights2 a i) (scaledBaseWeights (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.kappa_nonneg3))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, singleBlockWeights2 a i) (.inl α, j) : ℝ) -
      scaledBaseWeights (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, singleBlockWeights2, scaledBaseWeights]
  have h2 : ∀ i β j, |((∑ i' : Fin N, singleBlockWeights2 a i') (.inr (i, β), j) : ℝ) -
      scaledBaseWeights (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, singleBlockWeights2, scaledBaseWeights]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg

theorem compatible_left_projection [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    IsRowFormPullback (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (replicatedBlockRows (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [tripleForm, Fintype.sum_sum_type, replicatedBlockRows]⟩

theorem local_representation_mono (mod_approx_mono2 : ArithmeticCore.E.ModularApproximationMonotonicity) {A : LocalExpansionData} {n : ℕ} {S : IntervalDimensionModel A n} {P : A.pairConsistencyIndicator}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → IntegerObservable} {w : σ → 𝒜 → A.CoordPolynomial}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.IsFrameApproximationAtPrime P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.IsFrameApproximationAtPrime P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (mod_approx_mono2 _ _ _ _ _ hE hp)).trans he⟩

theorem parameter_bounds_and_identities {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n} (hL : L.ParameterConditions) :
    100 ≤ L.ε ∧ L.S.sizeLogCost ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.levelBounds3 ≤ L.μ₁ := by
  obtain ⟨⟨hU, hEnergyNonneg, hTenNLeU⟩, ⟨hLamBound, -, hErrorBound⟩, -, hEstimateAux, ⟨hKParam, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have hNeg : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have hUPos : (0 : ℝ) < L.U := by linarith
  have hTenNLeU2 : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast hTenNLeU
  have hU6LeLam : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hLamBound
  have hHundredU5 : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos hUPos 5]
  have hJNonneg : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.additionLawsExistIff.nonneg
  have hOneLeWidth : (1 : ℝ) ≤ L.S.depth5 := by exact_mod_cast L.S.one_le
  have hUPowFive := pow_pos hUPos 5
  have hU3Pos := pow_pos hUPos 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LiftParameters.ε, le_div_iff₀ hUPowFive]
    linarith
  · have exists_homogenization12 : L.S.sizeLogCost * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.sizeLogCost ≤ 2 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) := by
        rw [IntervalDimensionModel.sizeLogCost]
        have : (L.S.depth5 : ℝ) ^ 2 ≤ (L.S.depth5 : ℝ) ^ 3 := pow_le_pow_right₀ hOneLeWidth (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hULeLam : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans hU6LeLam
      have hExpEqPow2 : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have hCoeffMulWidthCubeNonneg : 0 ≤ L.S.c₀ * (L.S.depth5 : ℝ) ^ 3 := by positivity
      have hCostNonneg : 0 ≤ L.S.sizeLogCost := by rw [IntervalDimensionModel.sizeLogCost]; positivity
      calc L.S.sizeLogCost * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 hU3Pos.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right hExpEqPow2 hJNonneg
    rw [LiftParameters.h, le_div_iff₀ hU3Pos]
    exact exists_homogenization12
  · rw [LiftParameters.top, LiftParameters.h]
    field_simp
  · rw [LiftParameters.h]
    positivity
  · rw [LiftParameters.ε]
    field_simp
  · nlinarith
  · have hUPowFifteen : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have hU14Pos := pow_pos hUPos 14
    have hJSqNonneg := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right hUPowFifteen hJSqNonneg).trans hJ2
    rcases le_or_gt L.S.levelBounds3 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hU14Pos.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.levelBounds3) ≤ (L.U : ℝ) ^ 15 * L.S.levelBounds3 := by
        rw [e]
        nlinarith [mul_pos hU14Pos h]
      nlinarith

theorem lift_exp_errors_le_pi {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n} (hL : L.ParameterConditions) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.logP2 - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, hLParam, hN, -⟩, -⟩ := hL
  have hNeg : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have hOneLeN : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have hUPowFifteen : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have hUPowFive : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have hU15LeU20 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.logP2 - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.logP2 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.logP2 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hLParam])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩

theorem exists_adapted_shift_renaming {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n} (hL : L.ParameterConditions) (hExtension24 : CoordinateShiftProfileEstimates)
    (disagreement_map : ArithmeticCore.E.disagreementUnderFunctions) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → IntegerObservable) (V : Fin N × σ' → IntegerObservable)
    (hGeodesic2 : JointLawApproximation (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (map_mem2 (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have hCardLeExp : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, disagreement_map _ _ _ hg fun l v => v (.inl l)⟩)
    ((hExtension24 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x hGeodesic2).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v hWitness α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := hWitness _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have hExpEqPow2 : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, hExpEqPow2]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right hCardLeExp (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp

theorem local_representation_shift_block (hModelGeom2 : ModelPointGeometry) (hFrameLaws2 : FrameApproximationLawsHold) {A : LocalExpansionData} {n : ℕ} {S : IntervalDimensionModel A n}
    {P : A.pairConsistencyIndicator} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → IntegerObservable} (hDataZ : ∀ l, PrimeCoordinates.Loc (Z l))
    (V : Fin N × σ' → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜 → A.CoordPolynomial) (k : σ' → 𝒜 → ℤ)
    (hKernelEq : ∀ α β, tripleForm w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : finiteRenamingGroup) (hrep : S.IsFrameApproximationAtPrime P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => tripleForm w' β (k β')).det))
    (hoff : IsAdapted (renameFamily2 g Z) (map_mem2 (shift k i) (Sum.elim Z V)) p') :
    S.IsFrameApproximationAtPrime P (Sum.elim Z V) (replicatedBlockRows w w' k) (singleBlockWeights2 a i) (g • y) e (p - p') := by
  classical
  have hfr : IsFrameAtPrime P (replicatedBlockRows (ι := Fin N) w w' k) := local_frame_replicated_block_rows P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (hFrameLaws2 S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' hDataZ hoff (compatible_shift_of_triple_form_eq_zero w w' k hKernelEq i)
  have hs := ((hModelGeom2 S P (replicatedBlockRows w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (singleBlockWeights2 a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [singleBlockWeights2]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [singleBlockWeights2, this]

theorem local_representation_of_block_sum (hModelGeom2 : ModelPointGeometry) (mod_approx_mono2 : ArithmeticCore.E.ModularApproximationMonotonicity) {A : LocalExpansionData} {n : ℕ}
    {S : IntervalDimensionModel A n} {P : A.pairConsistencyIndicator} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜 → A.CoordPolynomial) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.IsFrameApproximationAtPrime P Z (replicatedBlockRows w w' k) (∑ i : Fin N, singleBlockWeights2 a i) x e p)
    (hgd : hRelation3 S (∑ i : Fin N, singleBlockWeights2 a i) (scaledBaseWeights (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.IsFrameApproximationAtPrime P Z (replicatedBlockRows (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have hRepl := mod_approx_mono2 _ _ _ _ _ hE hp
  have additionLawsExistIff := hModelGeom2 S P (replicatedBlockRows (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.point2 (replicatedBlockRows (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.point2 (replicatedBlockRows w w' k) (scaledBaseWeights (N : ℝ≥0) a) P E :=
    (additionLawsExistIff.sub (τ := σ) Sum.inl (scaledBaseWeights (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [scaledBaseWeights]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.restrictValue P x) (S.point2 (replicatedBlockRows w w' k) (scaledBaseWeights (N : ℝ≥0) a) P E)
        ≤ dist (A.restrictValue P x) (S.point2 (replicatedBlockRows w w' k) (∑ i, singleBlockWeights2 a i) P E) +
          dist (S.point2 (replicatedBlockRows w w' k) (∑ i, singleBlockWeights2 a i) P E)
            (S.point2 (replicatedBlockRows w w' k) (scaledBaseWeights (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E hRepl) (by rw [(additionLawsExistIff.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl

end LiftDistance

open LiftDistance in
theorem lift_distance_reduction : witnessReduction := by
  intro hMost hInitial hModelGeom2 hFrameLaws2 hExtension24 hSumAux hTruncFiber A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c hWithin hσ'
    hKernelEq hDetOne5 hDetAux3 hk hLift2 Z hDataZ
  obtain ⟨y, hYMem2, hYSpec2⟩ := hLift2 Z hDataZ
  obtain ⟨-, -, -, -, disagreement_map, -, -, hFiniteFamily, hBoxApprox, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, mod_approx_mono2, -, hAuxConclusion2, -, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  obtain ⟨hε, exists_homogenization12, htop, hh, hParamEq, hκ, hμ⟩ := parameter_bounds_and_identities hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have hErrLeOne : L.S.translateWitt ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have hNPos : 0 < N := hN ▸ pow_pos (by have := hL.sizes2.1; omega) _
  have hNCast : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose supportSet3 hIntegrable13 using hDataZ.1
  have hDependsOn : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion supportSet3 : Finset CoordSlot) : Set CoordSlot) := fun l =>
    (hIntegrable13 l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem supportSet3 (Finset.mem_univ l)))
  obtain ⟨V, I', hVSpec, hV⟩ := hFiniteFamily (τ := Fin N × σ') (Finset.univ.biUnion supportSet3) fun _ => L.x
  have hGeodesic2 : JointLawApproximation (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := hBoxApprox Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV hVSpec (fun _ _ _ _ => rfl) hDependsOn hDataZ
      (fun _ => le_rfl) (PrimeCoordinates.Locality.prob_eq_zero fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → IntegerObservable) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact hAuxConclusion2 _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add hWithin.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨hBaseRelation2, hCardAux⟩ := lift_exp_errors_le_pi hL hcard
  have hMainAppl := (hExtension24 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x hGeodesic2).1 L.S
    (by rintro (l | m); exacts [hWithin.hundred_le_lam l, le_rfl])
  choose g hoff using exists_adapted_shift_renaming hL hExtension24 disagreement_map z k Z V hGeodesic2 hσ' hk
  have hunit := (hMost L.S).unit _ (L.J ^ 2) hDetOne5 hDetAux3
  have hReplicated : L.S.ForMostGoodPrimes (c * L.μ₁ + 2 * L.J ^ 2) fun P => IsFrameAtPrime P (replicatedBlockRows (ι := Fin N) w w' k) ∧
      ∀ i, L.S.IsFrameApproximationAtPrime P (Sum.elim Z V) (replicatedBlockRows w w' k) (singleBlockWeights2 a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (hMost L.S).mono ((hMost L.S).and hYSpec2 hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨local_frame_replicated_block_rows P w w' k hrep.1 hu, fun i => ?_⟩
    exact local_representation_shift_block hModelGeom2 hFrameLaws2 hP hDataZ.1 V w w' k hKernelEq a y _ _ _ i (g i) hrep hu (hoff i)
  have hTranslates : ∀ i, A.AdmissibleData L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨hYMem2.1.modularAction _, FiltrationApproximation.isIntegerStep_modularAction hYMem2.2.1 _, (A.D_modularAction _ hYMem2.1).trans_le hYMem2.2.2⟩
  have hCardMulLe : Fintype.card (Fin N) * L.ρ ≤ L.S.depth5 := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.sizes2.1; omega)
      (by norm_num))) hL.low.1
  have hLeTop : D + c * L.h + L.S.sizeLogCost ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast hWithin.left_independent_input_proof
    have hFourULeSq : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have hSqLeFourth : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := hWithin.ht
    rw [htop] at this ⊢
    nlinarith
  have hTopNonneg : 0 ≤ L.top := by rw [htop]; positivity
  have hSumLe2 : ∑ _i : Fin N, (D + c * L.h + L.S.sizeLogCost) ≤ L.S.Db := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNCast]
    have hU14LeU16 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.sizeLogCost) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left hLeTop (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right hU14LeU16 hTopNonneg
      _ ≤ L.S.Db := hL.low.2.1
  obtain ⟨x, hXMem, hXSpec⟩ := hSumAux L.S (Sum.elim Z V) (replicatedBlockRows w w' k) (singleBlockWeights2 a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ hTranslates hCardMulLe hSumLe2 hReplicated
  have hgd : hRelation3 L.S (∑ i : Fin N, singleBlockWeights2 a i) (scaledBaseWeights (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := sum_block_weights_dist_bound L.S hInitial N a L.U (by exact_mod_cast hWithin.sum)
    have h0 : 0 ≤ hRelation3 L.S (∑ i : Fin N, singleBlockWeights2 a i) (scaledBaseWeights (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [hNCast, mul_div_assoc', hParamEq]
        ring
      rw [e, hNCast]
      have hU16Nonneg : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have hNeg : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ hU16Nonneg, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast hNPos)
      (show 0 < L.ε / 5 by linarith)]
  have hInlProp : L.S.IsWittRepresentation (Sum.elim Z V) (replicatedBlockRows (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.translateWitt + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.levelBounds3) := by
    refine (hMost L.S).mono hXSpec (by simp) fun P hP hrep => ?_
    have h := local_representation_of_block_sum hModelGeom2 mod_approx_mono2 hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [hCardAux, hL.piBound2.1])
    refine local_representation_mono mod_approx_mono2 h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.sizeLogCost) := hXMem.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have hPiProp : L.S.StructuralData (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := hMainAppl P hP
    exact ⟨E, mod_approx_mono2 _ _ _ _ _ hE hBaseRelation2⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := hWithin.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', hYMem, hYSpec⟩ := hTruncFiber L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (replicatedBlockRows (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.translateWitt + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.levelBounds3) (by exact_mod_cast hNPos) hXMem.1 hD hInlProp hPiProp hGeodesic2.1
    ((PrimeCoordinates.Locality.prob_eq_zero fun ω ⟨α, h⟩ => h rfl).le.trans hL.piBound2.1.le)
    (compatible_left_projection w w' k) hWithin.card hsum
  have hEpsSum : c * L.ε + L.S.translateWitt + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.levelBounds3 ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [hNCast]
    push_cast
    linarith
  exact ⟨y', hYMem, (hMost L.S).mono hYSpec hm fun P _ h => local_representation_mono mod_approx_mono2 h hEpsSum le_rfl⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
