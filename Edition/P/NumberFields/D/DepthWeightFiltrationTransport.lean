/- Reading edition
Transfers depth weight filtration witnesses from identity matrices to arbitrary Witt
frames using approximation, residue invariance and finite projective averages.
-/

import P.NumberFields.D.DepthWeightWitnessReductions

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace DepthWitnessOfIdentityFrame

variable {p : ℕ} [Fact p.Prime]

theorem countable_residueClosure : Countable (PrimeCoordinates.PrimeFieldClosure p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)
  rw [max_eq_right Cardinal.mk_le_aleph0] at h
  exact Cardinal.mk_le_aleph0_iff.1 h

theorem is_frame_one5 {σ : Type} [Fintype σ] [DecidableEq σ] : IsFrame2 (1 : Matrix σ σ (ResidueClosureWittVectors p)) := by
  rw [IsFrame2, Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Matrix.one_apply, apply_ite (fun x : ResidueClosureWittVectors p => x.coeff 0), Finset.sum_apply] using h

theorem isFrame_row_shear {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (ResidueClosureWittVectors p)} {α γ : σ} (hαγ : α ≠ γ)
    (t : ResidueClosureWittVectors p) (hw : IsFrame2 w) : IsFrame2 (rowShear α γ t w) := by
  rw [IsFrame2, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, (rowShear α γ t w x l).coeff 0 =
      (w x l).coeff 0 + if x = α then t.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    simp [rowShear, inverseBasisMatrix, WittVector.add_coeff_zero, apply_ite (fun x : ResidueClosureWittVectors p => x.coeff 0),
      WittVector.mul_coeff_zero, eq_comm]
  have key := hw (g + Pi.single γ (g α * t.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx; simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

theorem row_shear_one_mul {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (ResidueClosureWittVectors p))
    (α γ : σ) (t : ResidueClosureWittVectors p) :
    rowShear α γ t (1 : Matrix σ σ (ResidueClosureWittVectors p)) * w = rowShear α γ t w := by
  ext x l
  simp [rowShear, inverseBasisMatrix, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul]

theorem projective_map_of_unit_dim_condition {K : Type} [Field K] [Infinite K] {Λ : LocalModels.FrobeniusData K}
    {M N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (c :
        LocalModels.ProjectiveFiltration Λ M) :
    (c.hom φ hφ).extendedDegree ≤ c.extendedDegree :=
  MeasureTheory.lintegral_mono fun a => LocalModels.ApproximableFamily.degree_hom_le φ hφ (c.step a)

def extendByZeroAtInfinity {X : Type} [Zero X] (y : PrimeCoordinates.PrimeFieldClosure p →
    X) (v : OnePoint (PrimeCoordinates.PrimeFieldClosure p)) : X := v.elim 0 y

theorem reduction_dist_sq_le_step_error_sum {M : FiniteRankModel.{0} (PrimeCoordinates.PrimeFieldClosure p)}
    (T : Finset (PrimeCoordinates.PrimeFieldClosure p)) (hT : T.Nonempty)
    (y : PrimeCoordinates.PrimeFieldClosure p → M.F) {r δ D : ℝ} (hr : 0 ≤ r) (hy : ∀ t ∈ T, norm2 (y t) = r)
    {c : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2
        (PrimeCoordinates.PrimeFieldClosure p) p) M} (hc : c.HasFiniteDegree2) (third_joint_of_generation_and_bounds :
        c.degree4 ≤ D) (hn : norm2 c = r)
    (hcon : ∀ t ∈ T, r ^ 2 - δ ≤ LocalModels.ProjectiveFiltration.localPairing (t :
        OnePoint (PrimeCoordinates.PrimeFieldClosure p)) (y t) c) :
    dist c (((T.card : ℝ≥0)⁻¹) • PrimeCoordinates.projectiveLimit p (T.map ⟨((↑) : PrimeCoordinates.PrimeFieldClosure p →
        OnePoint (PrimeCoordinates.PrimeFieldClosure p)),
      OnePoint.coe_injective⟩) (extendByZeroAtInfinity y)) ^ 2 ≤ 2 * δ + 2 * D / T.card := by
  set N := T.map ⟨((↑) : PrimeCoordinates.PrimeFieldClosure p → OnePoint (PrimeCoordinates.PrimeFieldClosure p)), OnePoint.coe_injective⟩
  set h := PrimeCoordinates.projectiveLimit p N (extendByZeroAtInfinity y)
  have H := PrimeCoordinates.projective_limit_condition p N (extendByZeroAtInfinity y)
  have hm : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∀ ξ : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2
      (PrimeCoordinates.PrimeFieldClosure p) p) M,
      LocalModels.ProjectiveFiltration.filtrationScore N (extendByZeroAtInfinity y) ξ = ∑ t ∈ T,
          LocalModels.ProjectiveFiltration.localPairing (t : OnePoint (PrimeCoordinates.PrimeFieldClosure p))
          (y t) ξ - ξ.degree4 := fun ξ => by
    simp only [LocalModels.ProjectiveFiltration.filtrationScore, N, Finset.sum_map]
    rfl
  have low : T.card * (r ^ 2 - δ) - D ≤ pairing2 c h := by
    have le := H.le c hc
    rw [hsum] at le
    have s := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul] at s
    linarith
  have up : norm2 h ≤ T.card * r := by
    have e := H.eq
    rw [hsum] at e
    have hPointwiseNormBound : ∀ t ∈ T, LocalModels.ProjectiveFiltration.localPairing (t :
        OnePoint (PrimeCoordinates.PrimeFieldClosure p)) (y t) h ≤ r * norm2 h := fun t ht => by
      have l := LocalModels.ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm h (t :
          OnePoint (PrimeCoordinates.PrimeFieldClosure p)) (y t) 0
      rw [LocalModels.ProjectiveFiltration.local_pairing_zero_left, show dist (y t) 0 = norm2 (y t) from rfl, hy t ht] at l
      linarith
    have s := Finset.sum_le_sum hPointwiseNormBound
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have hDegreeNonneg : 0 ≤ h.degree4 := ENNReal.toReal_nonneg
    have n0 := normOf_nonneg h
    nlinarith [mul_nonneg hm.le hr]
  set u := ((T.card : ℝ≥0)⁻¹) • h
  have nu : norm2 u ≤ r := by
    rw [normOf_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hm]
    exact up
  have hGramScaleEq : pairing2 c u = (T.card : ℝ)⁻¹ * pairing2 c h := by
    rw [inner_comm, inner_smul_left2, NNReal.coe_inv, NNReal.coe_natCast, inner_comm]
  have hGramLowerBound : r ^ 2 - δ - D / T.card ≤ pairing2 c u := by
    rw [hGramScaleEq, le_inv_mul_iff₀ hm]
    have : (T.card : ℝ) * (r ^ 2 - δ - D / T.card) = T.card * (r ^ 2 - δ) - D := by field_simp
    linarith
  rw [dist_sq_eq_norm_sq_sub_inner, hn]
  have := pow_le_pow_left₀ (normOf_nonneg u) nu 2
  have two : 2 * D / T.card = 2 * (D / T.card) := by ring
  linarith

section Rule
variable [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ξ :
    WittFrameCombination W n} {κ : ℝ}

def HasIdentityDepthWitness (ξ : WittFrameCombination W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (α γ : A) (j : Fin n)
    (F : Finset (PrimeCoordinates.PrimeFieldClosure p)), α ≠ γ → Uniform2 (fun ω α => Z α ω) →
    ∃ c, GenericFiberPairingData ξ κ Z (1 : Matrix A A (ResidueClosureWittVectors p)) α γ (adjacentPairWeights α γ j) F c

theorem norm_eq2 (hR : WittFrameCombinationLaws ζ ξ κ) {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n)) (Z' : A' → SampleDomain →
        ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p))
    (w' : Matrix σ A' (ResidueClosureWittVectors p)) (a : σ × Fin n → ℝ≥0) (hDataZ : Uniform2 (fun ω α =>
        Z α ω)) (hZ' : Uniform2 (fun ω α => Z' α ω))
    (hw : IsFrame2 w) (hw' : IsFrame2 w') : norm2 (ξ Z w a) = norm2 (ξ Z' w' a) := by
  have e := (hR.gram Z w a a hDataZ hw).trans (hR.gram Z' w' a a hZ' hw').symm
  rw [inner_self, inner_self] at e
  exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 e

omit [NeZero p] in
theorem dist_le_sqrt_of_rel_le (lim : FiltrationApproximationLaws) {x y : W.M.F} {ε : ℝ} (hε : 0 ≤ ε) (h :
    CoordinateModels.ControlledApprox x y ε) :
    dist x y ≤ ε :=
  (lim p W.M fun _ => x).2.2 x y ε W.mass hε h

theorem depth_shear_eq_teichmuller_lift (lim : FiltrationApproximationLaws) (hLim3 : frameTransport ξ)
    (exists_universal_exponential : HasIdentityDepthWitness ξ κ) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w :
        Matrix σ A (ResidueClosureWittVectors p)) {α γ : σ}
    (j : Fin n) (hαγ : α ≠ γ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (hw : IsFrame2 w) (t :
        PrimeCoordinates.PrimeFieldClosure p) (t' : ResidueClosureWittVectors p)
    (ht : t'.coeff 0 = t) :
    ξ Z (rowShear α γ t' w) (adjacentPairWeights α γ j) =
      ξ Z (rowShear α γ (WittVector.teichmuller p t) w) (adjacentPairWeights α γ j) := by
  obtain ⟨E, hE, controlled_approx_of_same_point⟩ := hLim3 (I := Bool) (τ := fun _ => σ) Z w
    (fun b => rowShear α γ (if b then t' else WittVector.teichmuller p t) 1) (fun _ => adjacentPairWeights α γ j) hDataZ hw
    (fun _ => isFrame_row_shear hαγ _ is_frame_one5)
  obtain ⟨c, -, -, B, hB, fib⟩ := exists_universal_exponential E α γ j {t} hαγ hE
  have hTNotMemB : t ∉ B := Finset.disjoint_singleton_right.1 hB
  have hXiTeichmullerEq : ξ E (rowShear α γ t' 1) (adjacentPairWeights α γ j) =
      ξ E (rowShear α γ (WittVector.teichmuller p t) 1) (adjacentPairWeights α γ j) :=
    (fib t hTNotMemB t' ht).1.symm.trans (fib t hTNotMemB _ (WittVector.teichmuller_coeff_zero p t)).1
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := controlled_approx_of_same_point (ε / 2) (half_pos hε)
  have h₁ := dist_le_sqrt_of_rel_le lim (half_pos hε).le (h true)
  have h₂ := dist_le_sqrt_of_rel_le lim (half_pos hε).le (h false)
  simp only [ite_true, ite_false, Bool.false_eq_true, row_shear_one_mul, hXiTeichmullerEq] at h₁ h₂
  linarith [dist_triangle_left (ξ Z (rowShear α γ t' w) (adjacentPairWeights α γ j))
    (ξ Z (rowShear α γ (WittVector.teichmuller p t) w) (adjacentPairWeights α γ j))
    (CoordinateModels.mapFilt hΦ (ξ E (rowShear α γ (WittVector.teichmuller p t) 1) (adjacentPairWeights α γ j)))]

theorem exists_eventually_reindex_sequence (lim : FiltrationApproximationLaws) (hLim3 : frameTransport ξ) (hR :
    WittFrameCombinationLaws ζ ξ κ) (exists_universal_exponential : HasIdentityDepthWitness ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) {α γ : σ} (j : Fin n) (hαγ : α ≠ γ) (hDataZ : Uniform2 (fun ω α =>
        Z α ω)) (hw : IsFrame2 w)
    (T : Finset (PrimeCoordinates.PrimeFieldClosure p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2
        (PrimeCoordinates.PrimeFieldClosure p) p) W.M, c.HasFiniteDegree2 ∧
      c.degree4 ≤ mass2 n κ (fun i => adjacentPairWeights α γ j (α, i)) - mass2 n κ (fun i => adjacentPairWeights α γ j (γ, i)) ∧
      norm2 c = norm2 (ξ Z w (adjacentPairWeights α γ j)) ∧ ∀ t ∈ T,
        dist (c.eval2 t) (ξ Z (rowShear α γ (WittVector.teichmuller p t) w) (adjacentPairWeights α γ j)) ≤ ε ∧
        norm2 (ξ Z w (adjacentPairWeights α γ j)) ^ 2 ≤ c.localPairing t (c.eval2 t) := by
  obtain ⟨E, hE, controlled_approx_of_same_point⟩ := hLim3 (I := T) (τ := fun _ => σ) Z w
    (fun t => rowShear α γ (WittVector.teichmuller p t.1) 1) (fun _ => adjacentPairWeights α γ j) hDataZ hw
    (fun _ => isFrame_row_shear hαγ _ is_frame_one5)
  obtain ⟨c, fin, dg, B, hB, fib⟩ := exists_universal_exponential E α γ j T hαγ hE
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := controlled_approx_of_same_point ε hε
  have hFiberOutsideB : ∀ t ∉ B, c.eval2 t = ξ E (rowShear α γ (WittVector.teichmuller p t) 1) (adjacentPairWeights α γ j) ∧
      norm2 (ξ E 1 (adjacentPairWeights α γ j)) ^ 2 ≤
        c.localPairing t (ξ E (rowShear α γ (WittVector.teichmuller p t) 1) (adjacentPairWeights α γ j)) :=
    fun t ht => fib t ht _ (WittVector.teichmuller_coeff_zero p t)
  have hXiNormEq : norm2 (ξ E 1 (adjacentPairWeights α γ j)) = norm2 (ξ Z w (adjacentPairWeights α γ j)) :=
    norm_eq2 hR E Z 1 w _ hE hDataZ is_frame_one5 hw
  have Dg := projective_map_of_unit_dim_condition Φ (hΦ Unit) c
  refine ⟨c.hom Φ (hΦ Unit), ne_top_of_le_ne_top fin Dg, (ENNReal.toReal_mono fin Dg).trans dg, ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset B
    have iso : ∀ x : W.M.F, norm2 (FiniteRankModel.mapFiltration Φ (hΦ Unit) x) = norm2 x := fun x => by
      have d := (FiniteRankModel.isometry_isoTransfer Φ (hΦ Unit)).dist_eq x 0
      rw [FiniteRankModel.isoTransfer_zero] at d
      exact d
    rw [← LocalModels.ProjectiveFiltration.normFromZero_genericFiber _ (t₀ : OnePoint (PrimeCoordinates.PrimeFieldClosure p)),
        LocalModels.ProjectiveFiltration.generic_fiber_hom, iso, (hFiberOutsideB t₀ ht₀).1]
    exact norm_eq2 hR E Z _ w _ hE hDataZ (isFrame_row_shear hαγ _ is_frame_one5) hw
  · have d := dist_le_sqrt_of_rel_le lim hε.le (h ⟨t, ht⟩)
    rw [LocalModels.ProjectiveFiltration.generic_fiber_hom, (hFiberOutsideB t (Finset.disjoint_right.1 hB ht)).1]
    simpa only [row_shear_one_mul] using d
  · rw [LocalModels.ProjectiveFiltration.generic_fiber_hom, LocalModels.ProjectiveFiltration.local_pairing_hom, ← hXiNormEq]
    have f := hFiberOutsideB t (Finset.disjoint_right.1 hB ht)
    rw [f.1]
    exact f.2

theorem tendsto_const_div_nat_add_one (C : ℝ) : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem exists_analytic_tangent_curve (lim : FiltrationApproximationLaws) (hLim3 : frameTransport ξ) (hR :
    WittFrameCombinationLaws ζ ξ κ) (exists_universal_exponential : HasIdentityDepthWitness ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) {α γ : σ} (j : Fin n) (F : Finset (PrimeCoordinates.PrimeFieldClosure p)) (hαγ : α ≠ γ)
    (hDataZ : Uniform2 (fun ω α => Z α ω)) (hw : IsFrame2 w) : ∃ c, GenericFiberPairingData ξ κ Z w α γ
        (adjacentPairWeights α γ j) F c := by
  have := countable_residueClosure (p := p)
  have : Denumerable (PrimeCoordinates.PrimeFieldClosure p) := (nonempty_denumerable _).some
  have := Filtration2.importedComplete (L := LocalModels.ApproximableFamily (LocalModels.FrobeniusData.iterateFrobenius2
      (PrimeCoordinates.PrimeFieldClosure p) p) W.M)
  set q : ℕ ≃ PrimeCoordinates.PrimeFieldClosure p := (Denumerable.eqv (PrimeCoordinates.PrimeFieldClosure p)).symm
  set e := adjacentPairWeights α γ j
  set D := mass2 n κ (fun i => e (α, i)) - mass2 n κ (fun i => e (γ, i))
  set r := norm2 (ξ Z w e)
  set z : PrimeCoordinates.PrimeFieldClosure p → W.M.F := fun t => ξ Z (rowShear α γ (WittVector.teichmuller p t) w) e
  set T : ℕ → Finset (PrimeCoordinates.PrimeFieldClosure p) := fun k => (Finset.range (k + 1)).map q.toEmbedding
  have hr : 0 ≤ r := normOf_nonneg _
  have hz : ∀ t, norm2 (z t) = r := fun t => norm_eq2 hR Z Z _ w e hDataZ hDataZ (isFrame_row_shear hαγ _ hw) hw
  have hMemOfIndexLe : ∀ t k, q.symm t ≤ k → t ∈ T k := fun t k h =>
    Finset.mem_map.2 ⟨q.symm t, Finset.mem_range.2 (by omega), q.apply_symm_apply t⟩
  choose c fin dg norm controlled_approx_of_same_point using fun k : ℕ =>
    exists_eventually_reindex_sequence lim hLim3 hR exists_universal_exponential Z w j hαγ hDataZ hw (T k) (ε :=
        1 / ((k : ℝ) + 1)) (by positivity)
  have con : ∀ k, ∀ t ∈ T k, r ^ 2 - r / ((k : ℝ) + 1) ≤ (c k).localPairing t (z t) := fun k t ht => by
    have l := LocalModels.ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (c k) (t :
        OnePoint (PrimeCoordinates.PrimeFieldClosure p)) ((c k).eval2 t) (z t)
    have d := mul_le_mul_of_nonneg_right (controlled_approx_of_same_point k t ht).1 (normOf_nonneg (c k))
    rw [norm k] at d l
    have : 1 / ((k : ℝ) + 1) * r = r / ((k : ℝ) + 1) := by ring
    linarith [(controlled_approx_of_same_point k t ht).2]
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (dg 0)
  have hCauchy : CauchySeq c := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √((2 * r + 2 * D) / ((N : ℝ) + 1))) (fun k l N hk hl => ?_) ?_
    · have card : ((T N).card : ℝ) = (N : ℝ) + 1 := by simp [T]
      have bound : ∀ m, N ≤ m → dist (c m) (((T N).card : ℝ≥0)⁻¹ • PrimeCoordinates.projectiveLimit p ((T N).map
          ⟨((↑) : PrimeCoordinates.PrimeFieldClosure p → OnePoint (PrimeCoordinates.PrimeFieldClosure p)),
              OnePoint.coe_injective⟩) (extendByZeroAtInfinity z)) ≤
            √((2 * r + 2 * D) / ((N : ℝ) + 1)) := fun m hm => by
        refine Real.le_sqrt_of_sq_le ?_
        have le := reduction_dist_sq_le_step_error_sum (T N) ⟨q 0, hMemOfIndexLe _ N (by simp)⟩ z hr (fun t _ =>
            hz t) (fin m) (dg m) (norm m)
          (δ := r / ((N : ℝ) + 1)) fun t ht => by
            have mono : r / ((m : ℝ) + 1) ≤ r / ((N : ℝ) + 1) :=
              div_le_div_of_nonneg_left hr (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            have sub : T N ⊆ T m := Finset.map_subset_map.2 fun x hx => by
              simp only [Finset.mem_range] at hx ⊢; omega
            linarith [con m t (sub ht)]
        rw [card] at le
        have : 2 * (r / ((N : ℝ) + 1)) + 2 * D / ((N : ℝ) + 1) = (2 * r + 2 * D) / ((N : ℝ) + 1) := by ring
        linarith
      linarith [dist_triangle_right (c k) (c l) (((T N).card : ℝ≥0)⁻¹ • PrimeCoordinates.projectiveLimit p ((T N).map
          ⟨((↑) : PrimeCoordinates.PrimeFieldClosure p → OnePoint (PrimeCoordinates.PrimeFieldClosure p)),
              OnePoint.coe_injective⟩) (extendByZeroAtInfinity z)), bound k hk,
        bound l hl]
    · have h := ((Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_nat_add_one (2 * r + 2 * D))).const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  obtain ⟨c', lim'⟩ := cauchySeq_tendsto_of_complete hCauchy
  have Dg : c'.extendedDegree ≤ ENNReal.ofReal D := by
    refine (LocalModels.ProjectiveFiltration.extendedDegree_le_liminf c' c lim').trans (Filter.liminf_le_of_frequently_le'
        (Frequently.of_forall fun k => ?_))
    rw [← ENNReal.ofReal_toReal (fin k)]
    exact ENNReal.ofReal_le_ofReal (dg k)
  have hLimitFinite : c'.HasFiniteDegree2 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top Dg
  have hDistTendstoZero := tendsto_iff_dist_tendsto_zero.1 lim'
  have hFiberTendsto : ∀ s : OnePoint (PrimeCoordinates.PrimeFieldClosure p), Tendsto (fun k =>
      (c k).eval2 s) atTop (𝓝 (c'.eval2 s)) := fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k =>
        LocalModels.ProjectiveFiltration.dist_genericFiber_le _ _ s) hDistTendstoZero)
  have hCoordEq : ∀ t : PrimeCoordinates.PrimeFieldClosure p, c'.eval2 t = z t := fun t => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((hFiberTendsto t).dist tendsto_const_nhds) (tendsto_const_div_nat_add_one 1)
      (eventually_atTop.2 ⟨q.symm t, fun k hk => (controlled_approx_of_same_point k t (hMemOfIndexLe t k hk)).1⟩))
  have hRadiusSqLe : ∀ t : PrimeCoordinates.PrimeFieldClosure p, r ^ 2 ≤ c'.localPairing t (z t) := fun t => by
    have hTendsto : Tendsto (fun k : ℕ => r ^ 2 - r / ((k : ℝ) + 1) - r * dist (c k) c') atTop (𝓝 (r ^ 2 - 0 - r * 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_div_nat_add_one r)).sub (hDistTendstoZero.const_mul r)
    rw [sub_zero, mul_zero, sub_zero] at hTendsto
    refine le_of_tendsto hTendsto (eventually_atTop.2 ⟨q.symm t, fun k hk => ?_⟩)
    have l := LocalModels.ProjectiveFiltration.local_pairing_sub_le_norm_mul_dist (c k) c' (t :
        OnePoint (PrimeCoordinates.PrimeFieldClosure p)) (z t)
    rw [hz] at l
    linarith [con k t (hMemOfIndexLe t k hk)]
  refine ⟨c', hLimitFinite, ENNReal.toReal_le_of_le_ofReal hD Dg, ∅, Finset.disjoint_empty_left F, fun t _ t' ht => ?_⟩
  rw [depth_shear_eq_teichmuller_lift lim hLim3 exists_universal_exponential Z w j hαγ hDataZ hw t t' ht]
  exact ⟨hCoordEq t, hRadiusSqLe t⟩

end Rule

end DepthWitnessOfIdentityFrame
theorem depth_witness_of_identity_frame : DepthWitnessOfIdentityFrame := by
  intro lim p _ _ W n ζ ξ κ _ _ _ _ hLim3 hR exists_universal_exponential A σ _ _ _ _ Z w α γ j F hαγ hDataZ hw
  exact DepthWitnessOfIdentityFrame.exists_analytic_tangent_curve lim hLim3 hR exists_universal_exponential Z w j F hαγ hDataZ hw

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
