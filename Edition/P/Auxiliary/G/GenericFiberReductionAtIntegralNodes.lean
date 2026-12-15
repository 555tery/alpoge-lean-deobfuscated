/- Reading edition
Computes generic fibers at distinct reduced integral nodes, transfers reduction error
bounds to rational evaluation, and establishes a cone distance estimate from Gram bounds.
-/

module

public import P.Auxiliary.G.GluedFiltrationAndEntropyBounds
public import P.AdditionalResults.N.NineModuleAggregateImport

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction

theorem gram_and_dist_of_near_multiple {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
    {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : MetricCone.norm2 h ≤ k * r) (hz : MetricCone.norm2 z = r) (pairing2 : k * r ^ 2 - e ≤ MetricCone.pairing2 h z)
        (controlled_approx_of_same_point : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ MetricCone.pairing2 u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hr : 0 ≤ r := hz ▸ MetricCone.normOf_nonneg z
  constructor
  · have hConeDist := MetricCone.inner_sub_le_norm_mul_dist z h u
    rw [MetricCone.inner_comm z h, MetricCone.inner_comm z u, hz, dist_comm] at hConeDist
    linarith [mul_le_mul_of_nonneg_left controlled_approx_of_same_point hr]
  · refine (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right controlled_approx_of_same_point pos.le
    · have norm : (MetricCone.norm2 h / k) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (MetricCone.normOf_nonneg h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod : r ^ 2 - e / k ≤ MetricCone.pairing2 h z / k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.normOf_smul, MetricCone.inner_smul_left2, hz,
          NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith

abbrev branchSpace (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem node_linear_form_eq_sub_mul {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D :
    LocalModels.Data2 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = intMatrixCast K (branchSpace N)) (s₁ s₂ : ℤ) : D.ratio_scalar_descends v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  simp [LocalModels.Data2.ratio_scalar_descends, hg, intMatrixCast, sub_eq_add_neg]

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n k : ℕ}

theorem reduce_prime_pow_int_cast (hn : 0 < n) (x : ℤ) : reduceModPrime (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [reduceModPrime, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem residue_point_injective : Function.Injective (residueProjectivePoint (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem frame_norm_eq_of_nondegenerate {ζ : PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h :
    PrimePowerCombinationLaws ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) (hRenamed : Uniform2 fun ω α => E' α ω) (a) :
    MetricCone.norm2 (ζ E a) = MetricCone.norm2 (ζ E' a) := by
  rw [← sq_eq_sq₀ (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _), ← MetricCone.inner_self,
      ← MetricCone.inner_self, h.gram E a a hE,
    h.gram E' a a hRenamed]

omit [NeZero p] in
theorem generic_fiber_eq_eval_ratio (D : LocalModels.Data2 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = intMatrixCast _ (branchSpace (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.IsAdapted (s₁, s₂)) :
    D.eval2 (s₁, s₂) = perfectFieldFiltration p (fun v => residueProjectivePoint (N v :
        ZMod p)) D.z (residueProjectivePoint ((s₁ : ZMod p) / s₂)) := by
  have h₂' : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rwa [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  have point : ((s₁, s₂) : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =
      (s₂ : AlgebraicClosure (ZMod p)) • LocalModels.point2 (residueProjectivePoint ((s₁ : ZMod p) / (s₂ : ZMod p))) := by
    simp [LocalModels.point2, residueProjectivePoint, mul_div_cancel₀ _ h₂']
  have importedIteratedJumpAckermannBound : ∀ v, ∃ c : AlgebraicClosure (ZMod p), D.g v 0 =
      c • LocalModels.chartMatrix (residueProjectivePoint (N v : ZMod p)) 0 := fun v =>
    ⟨1, by ext j; fin_cases j <;> simp [hg, LocalModels.chartMatrix, residueProjectivePoint, intMatrixCast]⟩
  have scalar := LocalModels.support_genericFiber_reindex_translate D D (.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp)
    (fun w hw => absurd ⟨w, rfl⟩ hw) (LocalModels.point2 (residueProjectivePoint ((s₁ : ZMod p) / s₂))) _ h₂'
  rw [charPGlued_eq_gluedFiber W.mass p (N := fun v => residueProjectivePoint (N v : ZMod p))
      (residue_point_injective.comp hN) fun v => ⟨_, D.int v⟩,
    gluedFiber_eq_genericFiber W.mass D _ importedIteratedJumpAckermannBound (by simp [LocalModels.point2,
        residueProjectivePoint]), ← D.supportFiltration_eval_of_adapted off, point, scalar]
  simp
end Field

theorem dist_reduced_fiber_eval_sq_le {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k)
    {N : Fin k → ℤ} (hg : ∀ v, E.mappedLift v = branchSpace (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (hReducedDistSq : ∀ E', E.IsReduction P E' → E'.IsAdapted (s₁, s₂) → dist (A.restrictValue P (E.eval2
        (intPairToRat (s₁, s₂)))) (E'.eval2 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.restrictValue P (E.eval2 (intPairToRat (s₁, s₂)))) (perfectFieldFiltration (K :=
        AlgebraicClosure (ZMod P)) P (fun v => residueProjectivePoint (N v : ZMod P))
      (fun v => A.restrictValue P (E.z v)) (residueProjectivePoint ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have up : ∀ {x : ℤ}, (x : ZMod P) ≠ 0 → (x : algClosureZMod P) ≠ 0 := fun hx e =>
    hx ((CharP.intCast_eq_zero_iff _ P _).2 ((CharP.intCast_eq_zero_iff (algClosureZMod P) P _).1 e))
  obtain ⟨E', red⟩ := E.exists_reduction_of_distinct_rows_mod P fun v w hvw dvd => hvw (hN (by
    simpa [hg, neg_add_eq_zero, eq_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 dvd))
  have importedIteratedJumpAckermannBound : ∀ v, E'.g v = intMatrixCast _ (branchSpace (N v)) := fun v => hg v ▸ red.1 v
  have off : E'.IsAdapted (s₁, s₂) :=
    ⟨fun e => up h₂ (congrArg Prod.snd e), fun v => (node_linear_form_eq_sub_mul E'
        (importedIteratedJumpAckermannBound v) s₁ s₂).trans_ne (up (h₁ v))⟩
  rw [← funext red.2.1, ← generic_fiber_eq_eval_ratio (W := A.res P) E' importedIteratedJumpAckermannBound hN h₂ off]
  exact hReducedDistSq E' red off

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction
