/- Reading edition
Uses approximation estimates and frame transport to derive the Gram formula, row
restriction and left invariance, then establishes Teichmüller diagonal and shear
identities.
-/

import P.NumberFields.W.WittFrameTransportAndLabelSymmetry

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace FrameGramOfTransport

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_one (σ : Type) [Fintype σ] [DecidableEq σ] : IsFrame2 (1 : Matrix σ σ (ResidueClosureWittVectors p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (ResidueClosureWittVectors p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : PrimeCoordinates.PrimeFieldClosure p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold IsFrame2
  rw [key]
  convert (Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem nonpos_of_small_error_bound {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem abs_gram_sub_le_of_dist_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y x' y' : X)
    {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |pairing2 x y - pairing2 x' y'| ≤ norm2 x * ε + (norm2 y + ε) * ε := by
  have first : |pairing2 x y - pairing2 x y'| ≤ norm2 x * ε :=
    (abs_inner_sub_le_norm_mul_dist x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (normOf_nonneg x))
  have hny : norm2 y' ≤ norm2 y + ε := by
    have := dist_triangle y' y 0
    simp only [MetricCone.norm2] at *
    linarith
  have second : |pairing2 x y' - pairing2 x' y'| ≤ (norm2 y + ε) * ε := by
    rw [inner_comm x y', inner_comm x' y']
    exact (abs_inner_sub_le_norm_mul_dist y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((normOf_nonneg y').trans hny))
  calc |pairing2 x y - pairing2 x' y'| = |(pairing2 x y - pairing2 x y') + (pairing2 x y' - pairing2 x' y')| := by ring_nf
    _ ≤ |pairing2 x y - pairing2 x y'| + |pairing2 x y' - pairing2 x' y'| := abs_add_le _ _
    _ ≤ norm2 x * ε + (norm2 y + ε) * ε := add_le_add first second

end FrameGramOfTransport

open FrameGramOfTransport in
theorem frame_gram_of_transport : FrameGramOfTransport := by
  intro hNLe p _ _ W n ζ ξ κ _ _ hex hPushforward hStepError A σ _ _ _ _ Z w a b hDataZ hw
  obtain ⟨κ₁, l, hZetaHeight⟩ := hex.zeta
  obtain ⟨E, hE, hApproxDist⟩ := hStepError (I := Bool) (τ := fun _ => σ) Z w
      (fun _ => (1 : Matrix σ σ (ResidueClosureWittVectors p)))
    (fun i => if i then a else b) hDataZ hw fun _ => isFrame_one σ
  have hG := hZetaHeight.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |pairing2 (ξ Z w a) (ξ Z w b) - G| ≤
      (norm2 (ξ Z w a) + norm2 (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := hApproxDist ε hε
    have hApproxTransfer : ∀ c : σ × Fin n → ℝ≥0, ControlledApprox (mapFilt hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (mapFilt hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [hPushforward.base E c hE] at h
      exact (hNLe p W.M fun _ => mapFilt hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have hCoeffA := hApproxTransfer a (by simpa using hN true)
    have hCoeffB := hApproxTransfer b (by simpa using hN false)
    have hip : pairing2 (mapFilt hΦ (ζ E a)) (mapFilt hΦ (ζ E b)) = G := by
      rw [FiniteRankModel.inner_isoTransfer]; exact hG
    have := abs_gram_sub_le_of_dist_le (ξ Z w a) (ξ Z w b) _ _ hCoeffA hCoeffB
    rw [hip] at this
    nlinarith
  have h0 := nonpos_of_small_error_bound (add_nonneg (normOf_nonneg _) (normOf_nonneg _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace RowRestrictionOfTransport

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_forall_controlled_approx3 {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L} (h : ∀ ε > 0,
    ControlledApprox x y ε) : x = y := by
  have le : ∀ {x y : Filtration2 L}, (∀ ε > 0, ControlledApprox x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact Filtration2.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem nondegenerate_comp_embedding {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : ℕ} [NeZero q] {E : σ → SampleDomain → ZMod q}
    (hE : Uniform2 fun ω α => E α ω) (i : τ ↪ σ) : Uniform2 fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)

theorem is_frame_of_coeff_zero_pivots {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ)
    (M : Matrix τ σ (ResidueClosureWittVectors p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : IsFrame2 M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold IsFrame2
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end RowRestrictionOfTransport

open RowRestrictionOfTransport in
theorem row_restriction_of_transport : RowRestrictionOfTransport := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a hDataZ hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let instFintypeT : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (ResidueClosureWittVectors p) := fun b => match b with
    | false => (1 : Matrix σ σ (ResidueClosureWittVectors p))
    | true => S.map (Int.cast : ℤ → ResidueClosureWittVectors p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have hCastFrame : IsFrame2 (S.map (Int.cast : ℤ → ResidueClosureWittVectors p)) := is_frame_of_coeff_zero_pivots i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have frame_one : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], IsFrame2 (1 : Matrix ρ ρ (ResidueClosureWittVectors p)) :=
      fun {ρ} _ _ =>
    is_frame_of_coeff_zero_pivots (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, hESpec⟩ := tr Z w L b hDataZ hw fun b => by cases b; exacts [frame_one, hCastFrame]
  have hNondegSubfamily : Uniform2 fun ω k => E (i k) ω := nondegenerate_comp_embedding hE i
  have hSumEqSubfamily : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : Uniform2 fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert hNondegSubfamily using 3 with ω k
    exact congrFun (congrFun hSumEqSubfamily k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (ResidueClosureWittVectors p)) a' hE hU frame_one
  rw [hSumEqSubfamily, rule.base _ a' hNondegSubfamily, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have hMulEqSubmatrix : S.map (Int.cast : ℤ → ResidueClosureWittVectors p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine eq_of_forall_controlled_approx3 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := hESpec (ε / 2) (half_pos hε)
  have h0 : ControlledApprox (mapFilt hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : ControlledApprox (mapFilt hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → ResidueClosureWittVectors p)) a' := sub.trans pulled
    rw [e, ← hMulEqSubmatrix]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace LeftInvarianceOfTransport

variable {p : ℕ} [Fact p.Prime]

theorem is_frame_of_is_unit_det2 {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (ResidueClosureWittVectors p))
    (hM : IsUnit M.det) : IsFrame2 M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem eq_of_forall_controlled_approx3 (hNLe : FiltrationApproximationLaws) {M : FiniteRankModel.{0}
    (PrimeCoordinates.PrimeFieldClosure p)} {x y : M.F}
    (h : ∀ ε > 0, ControlledApprox x y ε) : x = y := by
  have hx : HasGeometricApproximation p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using CoordinateModels.ControlledApprox.refl2 x le_rfl⟩
  have hy : HasGeometricApproximation p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (hNLe p M (fun _ => x)).2.1 x y hx hy

end LeftInvarianceOfTransport

open LeftInvarianceOfTransport in
theorem left_invariance_of_transport : LeftInvarianceOfTransport := by
  intro hNLe p _ _ W n ζ ξ κ _ _ _ hPushforward hT σ _ _ M a hM hbase A _ _ Z w hDataZ hw
  obtain ⟨E, hE, hApproxDist⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1)
      (fun _ => a) hDataZ hw
    (fun b => by cases b
                 · exact is_frame_of_is_unit_det2 1 (by simp)
                 · exact is_frame_of_is_unit_det2 M hM)
  have hXiEq : ξ E M a = ξ E 1 a := (hbase E hE).trans (hPushforward.base E a hE).symm
  refine eq_of_forall_controlled_approx3 hNLe fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := hApproxDist (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [hXiEq] at top
  simpa using (top.symm.trans bot)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (ControlledApprox unitAction2 GradingRep)

namespace TeichmullerDiagonalOfTransport

variable {p : ℕ} [Fact p.Prime]

def partialTeichmullerDiagonal {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    Matrix σ σ (ResidueClosureWittVectors p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p) else 1

theorem partial_diagonal_empty {σ : Type} [DecidableEq σ] (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    partialTeichmullerDiagonal ∅ t = 1 := by
  simp [partialTeichmullerDiagonal]

theorem partial_diagonal_univ {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    partialTeichmullerDiagonal Finset.univ t = Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p) := by
  simp [partialTeichmullerDiagonal]

theorem partial_diagonal_insert [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ}
    (hβ : β ∉ s)
    (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) : partialTeichmullerDiagonal (insert β s) t =
        scaleWittColumn β (t β) (partialTeichmullerDiagonal s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [partialTeichmullerDiagonal, scaleWittColumn, hβ]
    · simp [partialTeichmullerDiagonal, scaleWittColumn, Matrix.diagonal_apply_ne _ hα]
  · simp [partialTeichmullerDiagonal, scaleWittColumn, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem isFrame_partial_diagonal [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    IsFrame2 (partialTeichmullerDiagonal s t) := by
  let u : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (partialTeichmullerDiagonal s t α l).coeff 0) = u • fun α =>
      Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [partialTeichmullerDiagonal, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [partialTeichmullerDiagonal, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold IsFrame2
  rw [e]
  exact (Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ).linearIndependent.units_smul u

theorem limit_eq_of_controlled_approx (lim : FiltrationApproximationLaws) {M : FiniteRankModel.{0}
    (PrimeCoordinates.PrimeFieldClosure p)} (N : GradingRep M) {y z : M.F}
    (hy : N.CancelsOnSteps y)
    (s : ℕ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) (h : HasGeometricApproximation p (fun D => unitAction2 (N.tor p D (s D)) • y) z) :
        z = y := by
  have fix : (fun D => unitAction2 (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => AuxiliaryTheory.CoordinateModels.smul_eq_self_of_stab fun a => GradingRep.stab_diagonal (hy a) _
  rw [fix] at h
  have const : HasGeometricApproximation p (fun _ => y) y := ⟨0, .of_forall fun _ => ControlledApprox.refl2 y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end TeichmullerDiagonalOfTransport

open TeichmullerDiagonalOfTransport in
theorem teichmuller_diagonal_of_transport : TeichmullerDiagonalOfTransport := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (partialTeichmullerDiagonal s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [partial_diagonal_empty]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, hNSpec, hTorsion⟩ := hR.torusElement E β hE
      have h := hTorsion (partialTeichmullerDiagonal s t) a (t β) (isFrame_partial_diagonal s t)
      beta_reduce at h hNSpec
      rw [ih, ← partial_diagonal_insert hβ] at h
      exact limit_eq_of_controlled_approx lim N (hNSpec a) _ h
  simpa [partial_diagonal_univ] using key Finset.univ

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace AdmissibleRowAdditionInvariance

def rowShearMatrix {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem det_rowShearMatrix {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ)
    (c : R) :
    (rowShearMatrix α γ c).det = 1 := by
  have hSingleEqIdentityRow : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold rowShearMatrix
  rw [hSingleEqIdentityRow α, hSingleEqIdentityRow γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem updateRow_eq_rowShearMatrix_mul {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = rowShearMatrix α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [rowShearMatrix, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply,
        Finset.sum_add_distrib,
      add_mul]
  · simp [rowShearMatrix, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end AdmissibleRowAdditionInvariance

theorem admissible_row_addition_invariance : AdmissibleRowAdditionInvariance := by
  intro hN hSqrtBound hSB p _ _ W n ζ ξ κ hn hp hex hPushforward hT hU A σ _ _ _ _ Z w a α γ i χ hPowNeZero hDataZ hw hComp
  rw [AdmissibleRowAdditionInvariance.updateRow_eq_rowShearMatrix_mul]
  refine hSqrtBound hN p W n ζ ξ κ hn hp hex hPushforward hT
      (AdmissibleRowAdditionInvariance.rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i * χ)) a ?_ ?_ Z w hDataZ hw
  · rw [AdmissibleRowAdditionInvariance.det_rowShearMatrix hPowNeZero]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex hPushforward hT hU E a α γ i χ hPowNeZero hE hComp

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end
