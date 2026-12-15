/- Reading edition
Combines growth-function iterate inequalities, algebraic size closure, Cramer-rule
solutions and multiplicativity of specialization values to prove the volume excess rank
reduction statement.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
public import P.Arithmetic.L.LocalPointEvaluationArithmetic
public import P.Vojta.L.LogDerivativeForwardStep
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open StatementData Module Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2
open ArithmeticCore.V.AbcCriteria.stages2.ForwardStep (logJacobianMatrix mapped_log_deriv_matrix_det_ne_zero log_deriv_pairing_eq_dot_product eq_of_invertible_matrix_row_sums
  log_deriv_map_eq_vec_mul)
open Fintype (card)

private theorem algOfSize_mono6 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  let ⟨H, h0, hb, hz⟩ := hx; ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem algOfSize_zero4 {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simpa [MvPolynomial.support_X, MvPolynomial.coeff_X] using Nat.one_le_two_pow

private theorem size_mono16 {X : GaussianRayAgreement} {g g' : ℕ} (h : g ≤ g') (hX : X.Size2 g) : X.Size2 g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => algOfSize_mono6 h (hX.size.1 j),
    fun l => algOfSize_mono6 h (hX.size.2.1 l), fun i => algOfSize_mono6 h (hX.size.2.2 i)⟩

private theorem coordinateHeightBound_mono3 {X : GaussianRayAgreement} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (hIndexJ : 0 ≤ J) (hX : X.CoordinateHeightBound g J) :
    X.CoordinateHeightBound g' J :=
  have e : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hIndexJ
  ⟨fun l => (hX.1 l).trans e, fun i => (hX.2 i).trans e⟩

private theorem represents_mono {X : GaussianRayAgreement} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g') (hΦ : X.RepresentsWithOpposite g Φ) :
    X.RepresentsWithOpposite g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => algOfSize_mono6 h (hΦ.1.2 x hx)⟩, hΦ.2⟩

private theorem boundedIndependentDerivations_mono {X : GaussianRayAgreement} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : g ≤ g')
    (hWitness : X.IndependentVerticalDerivations g v) : X.IndependentVerticalDerivations g' v :=
  ⟨hWitness.1, hWitness.2.1, fun a i => algOfSize_mono6 h (hWitness.2.2 a i)⟩

private def independentFieldOf2 (X : GaussianRayAgreement) (h : AlgebraicIndependent ℚ X.y) : IndependentParameterField where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := h

private theorem algOfSize_field_ops {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) {X : GaussianRayAgreement} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    {a b : X.K} (ha : AlgOfSize2 g X.y a) (hb : AlgOfSize2 g X.y b) :
    AlgOfSize2 (G g) X.y (a + b) ∧ AlgOfSize2 (G g) X.y (a * b) ∧ AlgOfSize2 (G g) X.y (-a) ∧
      AlgOfSize2 (G g) X.y a⁻¹ ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize2 (G g) X.y (m : X.K) :=
  let ⟨h1, h2, h3, h4, _, h6⟩ := hL.1 (independentFieldOf2 X hi) g a b ha hb; ⟨h1, h2, h3, h4, h6⟩

private theorem alg_of_size_zero_one {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) {X : GaussianRayAgreement} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    (hg : 1 ≤ g) : AlgOfSize2 (G g) X.y (0 : X.K) ∧ AlgOfSize2 (G g) X.y (1 : X.K) := by
  have hm := (algOfSize_field_ops hL hi (algOfSize_zero4 hg) (algOfSize_zero4 hg)).2.2.2.2
  exact ⟨by simpa using hm 0 (by simp), by simpa using hm 1 (by simpa using Nat.one_le_two_pow)⟩

private theorem alg_of_size_logDeriv {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) (hD : BoundedDerivationFacts G) {X : GaussianRayAgreement}
    {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.Size2 g) (hWitness : X.IndependentVerticalDerivations g v) {f : X.K}
    (hf : AlgOfSize2 g X.y f) (a : Fin r) : AlgOfSize2 (G^[3] g) X.y (v a f / f) := by
  have hf₁ : AlgOfSize2 (G g) X.y f := algOfSize_mono6 (hG.lowerTail g).le hf
  have hvf : AlgOfSize2 (G (G g)) X.y (v a f) :=
    algOfSize_mono6 (hG.lowerTail _).le ((hD X g (Fin r) v hX hWitness).2.1 a f hf)
  rw [div_eq_mul_inv]
  exact (algOfSize_field_ops hL hX.indep hvf (algOfSize_field_ops hL hX.indep hf₁ hf₁).2.2.2.1).2.1

private theorem alg_of_size_cramer_solution {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) {X : GaussianRayAgreement}
    (hi : AlgebraicIndependent ℚ X.y) {g r : ℕ} (hg : 1 ≤ g) (hr : 2 * r ≤ G g)
    (M N : Matrix (Fin r) (Fin r) X.K) (γ : Fin r → X.K) (hM : M.det ≠ 0)
    (hMs : ∀ a k, AlgOfSize2 g X.y (M a k)) (hNBound3 : ∀ a k, AlgOfSize2 g X.y (N a k))
    (hγ : ∀ k, AlgOfSize2 g X.y (γ k)) (k : Fin r) : AlgOfSize2 (G^[4] g) X.y ((M⁻¹ *ᵥ (N *ᵥ γ)) k) := by
  classical
  set A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) X.K := Matrix.fromBlocks M (-N) 0 1 with hADef
  set b : Fin r ⊕ Fin r → X.K := Sum.elim 0 γ with hbDef
  set x : Fin r → X.K := M⁻¹ *ᵥ (N *ᵥ γ) with hxDef
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 (by
    rwa [hADef, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one])
  have hySpec2 : A *ᵥ Sum.elim x γ = b := by
    rw [hADef, Matrix.fromBlocks_mulVec]
    funext p
    rcases p with a | l
    · have hx : M *ᵥ x = N *ᵥ γ := by
        rw [hxDef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mulVec]
      have e1 : (Sum.elim x γ ∘ Sum.inl) = x := rfl
      have e2 : (Sum.elim x γ ∘ Sum.inr) = γ := rfl
      simp only [Sum.elim_inl, e1, e2, hx, Matrix.neg_mulVec, add_neg_cancel, hbDef, Pi.zero_apply]
    · simp only [Sum.elim_inr, show (Sum.elim x γ ∘ Sum.inr) = γ from rfl, Matrix.zero_mulVec,
        Matrix.one_mulVec, zero_add, hbDef]
  have hy : Sum.elim x γ = A.det⁻¹ • Matrix.cramer A b := by
    have : Sum.elim x γ = A⁻¹ *ᵥ b := by
      rw [← hySpec2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
    rw [this, Matrix.inv_def, Matrix.smul_mulVec, Matrix.cramer_eq_adjugate_mulVec, Ring.inverse_eq_inv']
  have hxk : x k = A.det⁻¹ * (A.updateCol (Sum.inl k) b).det := by
    simpa [Matrix.cramer_apply] using congrFun hy (Sum.inl k)
  obtain ⟨h0, h1⟩ := alg_of_size_zero_one hL hi hg
  have up : ∀ {z : X.K}, AlgOfSize2 g X.y z → AlgOfSize2 (G g) X.y z := fun hz => algOfSize_mono6 (Good.lowerTail hG g).le hz
  have hAs : ∀ p q, AlgOfSize2 (G g) X.y (A p q) := by
    intro p q
    rcases p with a | l <;> rcases q with c | c
    · exact up (hMs a c)
    · exact (algOfSize_field_ops hL hi (hNBound3 a c) (hNBound3 a c)).2.2.1
    · exact h0
    · simp only [hADef, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs; exacts [h1, h0]
  have hbs : ∀ p, AlgOfSize2 (G g) X.y (b p) := fun p => by
    rcases p with a | l; exacts [h0, up (hγ l)]
  have hcard : Fintype.card (Fin r ⊕ Fin r) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hDetAux4 : AlgOfSize2 (G (G g)) X.y A.det := (hL.2.1 (independentFieldOf2 X hi) (G g) (Fin r ⊕ Fin r)).2 A hcard hAs
  have hDetAlg : AlgOfSize2 (G (G g)) X.y (A.updateCol (Sum.inl k) b).det := by
    refine (hL.2.1 (independentFieldOf2 X hi) (G g) (Fin r ⊕ Fin r)).2 _ hcard fun p q => ?_
    rw [Matrix.updateCol_apply]
    split_ifs; exacts [hbs p, hAs p q]
  have hinv : AlgOfSize2 (G (G (G g))) X.y A.det⁻¹ := (algOfSize_field_ops hL hi hDetAux4 hDetAux4).2.2.2.1
  have hDetAlgMono : AlgOfSize2 (G (G (G g))) X.y (A.updateCol (Sum.inl k) b).det := algOfSize_mono6 (Good.lowerTail hG _).le hDetAlg
  show AlgOfSize2 (G (G (G (G g)))) X.y (x k)
  rw [hxk]
  exact (algOfSize_field_ops hL hi hinv hDetAlgMono).2.1

private theorem ht_div_le (a b : ℚ) : ht (a / b) ≤ ht a + ht b := by
  simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
  rw [div_eq_mul_inv]
  refine (Height.logHeight₁_mul_le a b⁻¹).trans (le_of_eq ?_)
  rw [Height.logHeight₁_inv]

private theorem val_mulVec {K : Type} [Field K] (z : ArithmeticCore.V.RationalPoint2 K ℚ) {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (x : Fin r → K) (hM : ∀ a k, M a k ∈ z.A) (hx : ∀ k, x k ∈ z.A) (a : Fin r) :
    z.val ((M *ᵥ x) a) = ((M.map z.val) *ᵥ fun k => z.val (x k)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_sum7 z _ _ fun k _ => z.A.mul_mem (hM a k) (hx k)]
  exact Finset.sum_congr rfl fun k _ => ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.mem_and_val_mul z (hM a k) (hx k)

private theorem twoStageGrowthLift_facts {G G₁ H G' : ℕ → ℕ} (hA : TwoStageLift G G₁ H G') :
    Good G ∧ Good H ∧ (∀ b, G^[99] b ≤ G₁ b) ∧ (∀ n b, G^[n] b ≤ H^[n] b) ∧ ∀ b, H^[99] b ≤ G' b := by
  obtain ⟨⟨hG, hTransformEq4⟩, hASpec3, hH, hHLeGrowth⟩ := hA
  have hle : ∀ b, G b ≤ H b := fun b =>
    (hG.iterate_growth_le_tower (i := 1) (j := 99) (by norm_num) le_rfl).trans ((hTransformEq4 b).trans (hASpec3 b))
  refine ⟨hG, hH, hTransformEq4, fun n => ?_, hHLeGrowth⟩
  induction n with
  | zero => exact fun b => le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hle _).trans (hH.1 (ih b))

private theorem specialization_height_lower_bounds {H G' : ℕ → ℕ} (hH : Good H) (hHLeGrowth : ∀ b, H^[99] b ≤ G' b) {X : GaussianRayAgreement} {g : ℕ} {J : ℝ}
    (hX : X.StronglyAdmissible G' g J) : ((H^[99] g : ℕ) : ℝ) ≤ J ∧ 0 ≤ J ∧ 1 ≤ J := by
  obtain ⟨-, -, g', hg', hs, -⟩ := hX
  have h₁ : H^[99] g ≤ G' g' := (hH.iterate_growth_le_tower le_rfl hg').trans (hHLeGrowth g')
  have h₂ : ((H^[99] g : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h₁) hs.1
  have h₄ : (1 : ℝ) ≤ J := le_trans (by exact_mod_cast le_trans (by omega) (hH.add_le_iterate 99 g)) h₂
  exact ⟨h₂, by linarith, h₄⟩

private theorem specialization_growth_step (specialization_growth_transfer : AdmissibleSpecializationTransfer) {G G' : ℕ → ℕ} (values : PlaceResidueProperties G) (hG : Good G) {X : GaussianRayAgreement}
    {g k : ℕ} {J : ℝ} (hGG' : ∀ b ≥ g, G^[k + 4] b ≤ G' b) (hX : X.StronglyAdmissible G' g J) :
    X.Admissible4 (G^[k] g) (G (G^[k] g)) J ∧ X.StronglyAdmissible G (G^[k + 1] g) J := by
  have hD : X.StronglyAdmissible G (G^[k + 1] g) J :=
    specialization_growth_transfer G G' X g (G^[k + 1] g) (k + 1) J hG (hG.le_growth_iterate _ _) le_rfl
      (fun b hb => by simpa [show k + 1 + 3 = k + 4 by omega] using hGG' b hb) hX
  obtain ⟨-, -, hsAux7, hgen⟩ := (values X (G^[k + 1] g) J).1 hD
  have hIndexJ : 0 ≤ J := let ⟨_, _, _, _, hs, _⟩ := hX; le_trans (Nat.cast_nonneg _) hs.1
  have he : G (G^[k] g) = G^[k + 1] g := (Function.iterate_succ_apply' G k g).symm
  exact ⟨⟨size_mono16 (hG.le_growth_iterate k g) hX.1, coordinateHeightBound_mono3 (hG.le_growth_iterate k g) hIndexJ hX.2.1, he ▸ hsAux7,
    he ▸ hgen⟩, hD⟩

private theorem pow_le_iterate_one {G : ℕ → ℕ} (hG : Good G) {g r n : ℕ} (hr : r ≤ g) (hn : n ≤ g) :
    n ^ r ≤ G^[1] g :=
  (Nat.pow_le_pow_left (by omega) r).trans ((Nat.pow_le_pow_right (by omega) (by omega :
    r ≤ g + 2)).trans (hG.2 g))

private theorem iterate_twelve_bound {G : ℕ → ℕ} (hG : Good G) {g r n : ℕ} {J : ℝ} (hIndexJ : 1 ≤ J) (hr : r ≤ g)
    (hn : n ≤ g) : 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) ≤ ((G^[12] g : ℕ) : ℝ) * J := by
  have hP : n ^ r * r ≤ G^[9] g :=
    hG.up (hG.val_prod_le_add (pow_le_iterate_one hG hr hn) (hr.trans (hG.le_growth_iterate 1 g))) (by norm_num)
  have hP' : n ^ r * r * G^[9] g ≤ G^[10] g := hG.val_prod_le_add hP le_rfl
  have h2 : 2 ≤ G^[1] g := by
    have := hG.add_two_le_growth g
    simp only [Function.iterate_one]; omega
  have h2g : 2 * g ≤ G^[10] g := hG.up (hG.val_prod_le_add h2 (hG.le_growth_iterate 1 g)) (by norm_num)
  have hs : 2 * g + n ^ r * r * G^[9] g ≤ G^[11] g := hG.val_add_le h2g hP'
  have hN : 2 * (2 * g + n ^ r * r * G^[9] g) ≤ G^[12] g :=
    hG.val_prod_le_add (hG.up h2 (by norm_num)) hs
  have hNLeReal : ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) ≤ ((G^[12] g : ℕ) : ℝ) := by exact_mod_cast hN
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  have hrLe3 : (r : ℝ) ≤ g * J := by
    have : (r : ℝ) ≤ g := by exact_mod_cast hr
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J))
      ≤ 2 * (g * J + g * J + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) := by linarith
    _ = ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ ((G^[12] g : ℕ) : ℝ) * J := mul_le_mul_of_nonneg_right hNLeReal hJNonneg

private theorem three_halves_growth_le_div {G H : ℕ → ℕ} (hH : Good H) (hGH : ∀ n b, G^[n] b ≤ H^[n] b)
    {g g₁ : ℕ} {J : ℝ} (hg₁ : g₁ ≤ H (G^[12] g)) (hIndexJ : ((H^[99] g : ℕ) : ℝ) ≤ J) :
    3 / 2 * ((G (G^[10] g₁) : ℕ) : ℝ) ≤ J / (g + 1) := by
  have ha : G (G^[10] g₁) ≤ H^[24] g := by
    rw [← Function.iterate_succ_apply' G 10 g₁]
    refine (hGH 11 g₁).trans ?_
    have h1 : g₁ ≤ H^[13] g := by
      refine hg₁.trans ?_
      rw [Function.iterate_succ_apply']
      exact hH.1 (hGH 12 g)
    have h2 := (hH.1.iterate 11) h1
    rwa [← Function.iterate_add_apply] at h2
  have hg : g + 1 ≤ H^[24] g := le_trans (by omega) (hH.add_le_iterate 24 g)
  have h2 : 2 ≤ H^[25] g := le_trans (by omega) (hH.add_le_iterate 25 g)
  have hm : (g + 1) * H^[24] g ≤ H^[25] g := hH.val_prod_le_add hg le_rfl
  have hHalfBound : 2 * ((g + 1) * H^[24] g) ≤ H^[99] g := hH.up (hH.val_prod_le_add h2 hm) (by norm_num)
  have hNormProd : (2 : ℝ) * ((g + 1) * ((G (G^[10] g₁) : ℕ) : ℝ)) ≤ J := by
    have h3 : ((2 * ((g + 1) * G (G^[10] g₁)) : ℕ) : ℝ) ≤ ((H^[99] g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (g + 1) ha)).trans hHalfBound
    push_cast at h3
    linarith
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rw [le_div_iff₀ hg0]
  have hx : (0 : ℝ) ≤ ((G (G^[10] g₁) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem iterate_growth_absorbs_count {G : ℕ → ℕ} (hG : Good G) {g r n g₁ : ℕ} (hr : r ≤ g) (hn : n ≤ g)
    (hg₁ : G^[12] g ≤ g₁) : n + n ^ r * (r * r * 2) ≤ G^[8] g₁ := by
  have hPowBound8 := pow_le_iterate_one hG hr hn
  have h2 : 2 ≤ G^[1] g := by
    have := hG.add_two_le_growth g
    simp only [Function.iterate_one]; omega
  have hrSq : r * r ≤ G^[1] g := hG.val_prod_le_add (i := 0) (by simpa using hr) (by simpa using hr)
  have hSqAux5 : r * r * 2 ≤ G^[2] g := hG.val_prod_le_add hrSq h2
  have hp : n ^ r * (r * r * 2) ≤ G^[3] g := hG.val_prod_le_add (hG.up hPowBound8 (by norm_num)) hSqAux5
  have hs : n + n ^ r * (r * r * 2) ≤ G^[4] g :=
    hG.val_add_le (hG.up (i := 0) (by simpa using hn) (by norm_num)) hp
  exact (hG.up hs (by norm_num : 4 ≤ 12)).trans (hg₁.trans (hG.le_growth_iterate 8 g₁))

private theorem four_mul_add_two_le_growth {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 4 * x + 2 ≤ G x := by
  have h1 : 4 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 x))

private theorem bound_mono3 {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w <;> [exact Real.exp_le_exp.2 h; exact le_rfl]

private theorem val_matrix_mul {K : Type} [Field K] (z : ArithmeticCore.V.RationalPoint2 K ℚ) {r : ℕ} (M N : Matrix (Fin r) (Fin r) K)
    (hM : ∀ a k, M a k ∈ z.A) (hN : ∀ a k, N a k ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  ext a k
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_sum7 z _ _ fun l _ => z.A.mul_mem (hM a l) (hN l k)]
  exact Finset.sum_congr rfl fun l _ => ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.mem_and_val_mul z (hM a l) (hN l k)

private theorem alg_of_size_div_one_add {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) {X : GaussianRayAgreement}
    (hi : AlgebraicIndependent ℚ X.y) {n : ℕ} (hn : 1 ≤ n) {a b : X.K} (ha : AlgOfSize2 n X.y a)
    (hb : AlgOfSize2 n X.y b) : AlgOfSize2 (G^[2] n) X.y (a / b) ∧ AlgOfSize2 (G^[3] n) X.y (1 + a / b) := by
  have hinv : AlgOfSize2 (G n) X.y b⁻¹ := (algOfSize_field_ops hL hi hb hb).2.2.2.1
  have ha' : AlgOfSize2 (G n) X.y a := algOfSize_mono6 (hG.lowerTail n).le ha
  have hDivEq2 : AlgOfSize2 (G (G n)) X.y (a / b) := by
    rw [div_eq_mul_inv]; exact (algOfSize_field_ops hL hi ha' hinv).2.1
  exact ⟨hDivEq2, (algOfSize_field_ops hL hi (algOfSize_mono6 (hG.lowerTail _).le (alg_of_size_zero_one hL hi hn).2) hDivEq2).1⟩

theorem volume_excess_rank_reduction_holds : RankReductionStep := by
  intro specialization_growth_transfer curve secondDifference extendFamily2 G G₁ H G' hA box_estimates_of_three_lifts hValueAux3 values iterDerivsUpTo volumeBounds jacobianMatrix tagCoordMap auxiliary_structure_of_components adjoin
    X E Φ r g v Λ J hEvent hΦ hWitness hΛ hScaledEq2
  obtain ⟨hG, hH, hTransformEq4, hGH, hHLeGrowth⟩ := twoStageGrowthLift_facts hA
  obtain ⟨hJumpLe, hJNonneg, hJ1⟩ := specialization_height_lower_bounds hH hHLeGrowth hEvent
  have hGG' : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (hGH k b).trans ((hH.iterate_growth_le_tower hk le_rfl).trans (hHLeGrowth b))
  obtain ⟨hStageBound, -⟩ := specialization_growth_step (k := 8) specialization_growth_transfer values hG (fun b _ => hGG' 12 (by norm_num) b) hEvent
  have hsize : X.Size2 g := hEvent.1
  have hi : AlgebraicIndependent ℚ X.y := hsize.indep
  have hrs : r ≤ g := by
    have h1 := (iterDerivsUpTo X g (Fin r) v hsize hWitness.1).1
    have := hsize.card_le; rw [Fintype.card_fin] at h1; omega
  have hgen : ∀ x, AlgOfSize2 (G^[8] g) X.y x → x ∈ X.z.A := fun x hx =>
    hStageBound.2.2.2 x (algOfSize_mono6 (hG.lowerTail _).le hx)
  have hcAux3 := (values X (G^[8] g) J).2 hStageBound
  have hEntryBound : ∀ f : X.K, f ∈ Φ → ∀ a, AlgOfSize2 (G^[3] g) X.y (v a f / f) := fun f hf a =>
    alg_of_size_logDeriv hG box_estimates_of_three_lifts iterDerivsUpTo hsize hWitness.1 (hΦ.1.2 f hf) a
  have hMatrixIntegral : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, logJacobianMatrix v f a k ∈ X.z.A := fun f hf a k =>
    hgen _ (algOfSize_mono6 (hG.iterate_growth_le_tower (by norm_num) le_rfl) (hEntryBound _ (hf k) a))
  have hDetBounded : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → logJacobianDet v f ≠ 0 →
      ((logJacobianMatrix v f).map X.z.val).det ≠ 0 := by
    intro f hf hj
    rw [← ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_det8 X.z _ (hMatrixIntegral f hf)]
    have hs : AlgOfSize2 (G (G^[3] g)) X.y (logJacobianMatrix v f).det :=
      (box_estimates_of_three_lifts.2.1 (independentFieldOf2 X hi) (G^[3] g) (Fin r)).2 (M := (logJacobianMatrix v f : Matrix (Fin r) (Fin r) X.K))
        (by rw [Fintype.card_fin]; exact hrs.trans (hG.le_growth_iterate 3 g)) fun a k => hEntryBound _ (hf k) a
    exact (hcAux3 _ (algOfSize_mono6 (hG.iterate_growth_le_tower (i := 4) (j := 8) (by norm_num) le_rfl) hs)).1 hj
  obtain ⟨θ, hθ, hLatticeNorm⟩ := hScaledEq2
  obtain ⟨f₀, hfZeroAux, hfZeroData, hf₀, -⟩ := hLatticeNorm none
  have hfZeroMem : ∀ k, f₀ k ∈ Φ := fun k => (hfZeroData k).1
  have hMappedDetNeZero2 : ((logJacobianMatrix v f₀).map X.z.val).det ≠ 0 := hDetBounded f₀ hfZeroMem hf₀
  have hDetNeZero11 : (logJacobianMatrix v f₀).det ≠ 0 := hf₀
  obtain ⟨c₀, hcZeroSolve⟩ : ∃ c₀ : Fin r → ℚ, (logJacobianMatrix v f₀).map X.z.val *ᵥ c₀ = θ :=
    ⟨((logJacobianMatrix v f₀).map X.z.val)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hMappedDetNeZero2), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hθ (by rw [← hcZeroSolve, show c₀ = 0 from funext h, mulVec_zero])
  have hAction4 : ∀ f : Fin r → X.K, ∀ c : Fin r → ℚ, (∀ a, θ a = ∑ k, c k * X.row v (f k) a) →
      (logJacobianMatrix v f).map X.z.val *ᵥ c = θ := fun f c h => funext fun a => by
    rw [h a]; simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hcZeroHeight : ∀ k, ht (c₀ k) ≤ g * J + r + ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
    have hAlgSize4 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) → ∀ k l,
        AlgOfSize2 (G^[8] g) X.y (((logJacobianMatrix v f₀)⁻¹ * logJacobianMatrix v f) k l) := by
      intro f hf k l
      have h4 := hG.le_growth_iterate 4 g
      have h1 : 1 ≤ G^[3] g := le_trans (by omega) (hG.add_le_iterate 3 g)
      have hc := alg_of_size_zero_one box_estimates_of_three_lifts hi h1
      have hs := alg_of_size_cramer_solution hG box_estimates_of_three_lifts hi (g := G^[4] g) (le_trans (by omega) (hG.add_le_iterate 4 g))
        (le_trans (by omega : 2 * r ≤ 4 * G^[4] g + 2) (four_mul_add_two_le_growth hG _)) (logJacobianMatrix v f₀) (logJacobianMatrix v f)
        (Pi.single l 1) hDetNeZero11
        (fun a i => algOfSize_mono6 (hG.lowerTail _).le (hEntryBound _ (hfZeroMem i) a))
        (fun a i => algOfSize_mono6 (hG.lowerTail _).le (hEntryBound _ (hf i) a))
        (fun i => by
          rcases eq_or_ne i l with rfl | h
          · rw [Pi.single_eq_same]; exact hc.2
          · rw [Pi.single_eq_of_ne h]; exact hc.1) k
      rwa [mulVec_mulVec, mulVec_single_one] at hs
    have hFamilyBound11 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) →
        ((logJacobianMatrix v f₀)⁻¹ * logJacobianMatrix v f).map X.z.val =
          ((logJacobianMatrix v f₀).map X.z.val)⁻¹ * (logJacobianMatrix v f).map X.z.val := by
      intro f hf
      have hA : ∀ a l, ((logJacobianMatrix v f₀)⁻¹ * logJacobianMatrix v f) a l ∈ X.z.A := fun a l => hgen _ (hAlgSize4 f hf a l)
      have hmul : logJacobianMatrix v f₀ * ((logJacobianMatrix v f₀)⁻¹ * logJacobianMatrix v f) = logJacobianMatrix v f :=
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hDetNeZero11)
      have hMapEq12 := congrArg (fun M => Matrix.map M X.z.val) hmul
      rw [val_matrix_mul X.z _ _ (hMatrixIntegral f₀ hfZeroMem) hA] at hMapEq12
      rw [← hMapEq12, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hMappedDetNeZero2)]
    intro k
    have hComposite : ∀ w, ∃ (l : Fin r → (Fin r → Φ) × Fin r) (c : Fin r → ℚ),
        (∀ i, placeNorm w (c i) ≤ bound (g * J) w) ∧
        c₀ k = ∑ i, c i * (fun p : (Fin r → Φ) × Fin r =>
          X.z.val (((logJacobianMatrix v f₀)⁻¹ * logJacobianMatrix v fun i' => (p.1 i' : X.K)) k p.2)) (l i) := by
      intro w
      obtain ⟨f, c, hfc, hf, hContAux⟩ := hLatticeNorm w
      let F : Fin r → Φ := fun i => ⟨f i, (hfc i).1⟩
      refine ⟨fun i => (F, i), c, fun i => (hfc i).2.2.trans (bound_mono3 (by linarith) w), ?_⟩
      have hThetaNe : c₀ = ((logJacobianMatrix v f₀).map X.z.val)⁻¹ *ᵥ θ := by
        rw [← hcZeroSolve, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hMappedDetNeZero2), one_mulVec]
      have hcZeroEq : c₀ = (((logJacobianMatrix v f₀)⁻¹ * logJacobianMatrix v f).map X.z.val) *ᵥ c := by
        rw [hFamilyBound11 f (fun i => (hfc i).1), ← mulVec_mulVec, hAction4 f c hContAux, hThetaNe]
      rw [hcZeroEq]
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h := secondDifference ((Fin r → Φ) × Fin r) r (fun p : (Fin r → Φ) × Fin r =>
      X.z.val (((logJacobianMatrix v f₀)⁻¹ * logJacobianMatrix v fun i' => (p.1 i' : X.K)) k p.2)) (c₀ k) (g * J)
      (mul_nonneg (Nat.cast_nonneg _) hJNonneg) hComposite
    have hsum : ∑ p : (Fin r → Φ) × Fin r,
        ht (X.z.val (((logJacobianMatrix v f₀)⁻¹ * logJacobianMatrix v fun i => (p.1 i : X.K)) k p.2)) ≤
          ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
      calc _ ≤ ∑ _p : (Fin r → Φ) × Fin r, ((G^[9] g : ℕ) * J : ℝ) := Finset.sum_le_sum fun p _ => by
            have := (hcAux3 _ (hAlgSize4 _ (fun i => (p.1 i).2) k p.2)).2.1
            rwa [← Function.iterate_succ_apply' G 8 g] at this
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [Fintype.card_prod, Fintype.card_coe]
    linarith [h, hsum]
  let ω : {k : Fin r // k ≠ i₀} → ℚ := fun k => c₀ k / c₀ i₀
  have hOmegaHeight : ∀ k, ht (ω k) ≤ ((G^[12] g : ℕ) : ℝ) * J := fun k => by
    linarith [hcZeroHeight k, hcZeroHeight i₀, iterate_twelve_bound hG hJ1 hrs hΦ.1.1 (r := r), ht_div_le (c₀ k) (c₀ i₀)]
  have hAdmissibleMono : X.StronglyAdmissible H (G^[12] g) J :=
    specialization_growth_transfer H G' X g (G^[12] g) 12 J hH (hG.le_growth_iterate 12 g) (hGH 12 g)
      (fun b _ => (hH.iterate_growth_le_tower (by norm_num) le_rfl).trans (hHLeGrowth b)) hEvent
  have hcard : card {k : Fin r // k ≠ i₀} ≤ G^[12] g :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hrs.trans (hG.le_growth_iterate 12 g))
  obtain ⟨X', ε, g₁, ⟨a, haAux10, haSpec12⟩, hG2Alg1, hGOneLe, hSquareLt⟩ := adjoin X (G^[12] g) J _ ω hcard hOmegaHeight hAdmissibleMono
  obtain ⟨hStageLift, hStageAux3⟩ := specialization_growth_step (k := 10) specialization_growth_transfer values hG
    (fun b _ => (hG.iterate_growth_le_tower (by norm_num) le_rfl).trans (hTransformEq4 b)) hSquareLt
  have hsize' : X'.Size2 g₁ := hSquareLt.1
  have hi' : AlgebraicIndependent ℚ X'.y := hsize'.indep
  have hg₁ : 1 ≤ g₁ := le_trans (by have := hG.add_le_iterate 12 g; omega) hG2Alg1
  have hgLeG1 : g + 12 ≤ g₁ := (hG.add_le_iterate 12 g).trans hG2Alg1
  have hGenAux2 : ∀ x, AlgOfSize2 (G^[10] g₁) X'.y x → x ∈ X'.z.A := fun x hx =>
    hStageLift.2.2.2 x (algOfSize_mono6 (hG.lowerTail _).le hx)
  have hValMap2 : ∀ x ∈ X.z.A, X'.z.val (ε.j x) = X.z.val x := fun x hx => (ε.val x hx).2
  let γ : Fin r → X'.K := fun k => if h : k = i₀ then 1 else X'.w (a ⟨k, h⟩)
  have hGammaSize : ∀ k, AlgOfSize2 (G g₁) X'.y (γ k) := fun k => by
    simp only [γ]; split_ifs
    exacts [(alg_of_size_zero_one box_estimates_of_three_lifts hi' hg₁).2, algOfSize_mono6 (hG.lowerTail g₁).le (hsize'.size.2.1 _)]
  have hGammaVal3 : ∀ k, X'.z.val (γ k) * c₀ i₀ = c₀ k := fun k => by
    simp only [γ]; split_ifs with h
    · subst h; rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_one2, one_mul]
    · rw [haAux10]; exact div_mul_cancel₀ _ hi₀
  obtain ⟨r', v', hvPrime, hSpanChar, hsurj, hinv⟩ := curve X X' ε r g v hWitness.1
  have hA₀ := mapped_log_deriv_matrix_det_ne_zero ε.j v f₀ hf₀
  have hSmallDist : ∀ y : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'),
      ∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, huSpec⟩ := hsurj (y ᵥ* ((logJacobianMatrix v f₀).map ε.j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [log_deriv_map_eq_vec_mul ε.j v u _ huSpec, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ Submodule.span X'.K (Set.range v'),
      (∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = 0 ∧ u (γ k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨hVanish2, c, hc⟩ := (hSpanChar u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← log_deriv_map_eq_vec_mul ε.j v u c hc]
      exact (h k).1)
    refine haSpec12 u hVanish2 (fun x => by rw [hc x, hc0]; simp) fun t => ?_
    simpa only [γ, dite_eq_right t.2] using (h t.1).2
  have hRLe13 : r ≤ G g₁ := hrs.trans ((by omega : g ≤ g₁).trans (hG.lowerTail g₁).le)
  obtain ⟨labelIndex, cn, b, hRelation5, hComparison5, hbDerivations, hSpan, hHtShift, hKer, hSumEq4, hMemRadical, hDetAux4⟩ :=
    jacobianMatrix X' (G g₁) r r' v' (fun k => ε.j (f₀ k)) γ (size_mono16 (hG.lowerTail g₁).le hsize')
      (boundedIndependentDerivations_mono (by have := hG.lowerTail g₁; omega) hvPrime) hRLe13
      (fun i => ⟨algOfSize_mono6 ((by omega : g ≤ g₁).trans (hG.lowerTail g₁).le)
        (ε.size g _ (hΦ.1.2 _ (hfZeroMem i))), hGammaSize i⟩)
      (hinv hWitness) ⟨i₀, dite_eq_left rfl⟩ hSmallDist hsep
  let SquareMatrix3 : (Fin r → X.K) → Matrix (Fin r) (Fin r) X'.K := fun f => (logJacobianMatrix v f).map ε.j
  let hRightData : (Fin r → X.K) → Fin r → X'.K := fun f => (SquareMatrix3 f)⁻¹ *ᵥ (SquareMatrix3 f₀ *ᵥ γ)
  have hMemF2 : ∀ f, logJacobianDet v f ≠ 0 → SquareMatrix3 f *ᵥ hRightData f = SquareMatrix3 f₀ *ᵥ γ := fun f hf => by
    simp only [hRightData]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (mapped_log_deriv_matrix_det_ne_zero ε.j v f hf)), one_mulVec]
  have hMappedMatrixSize : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, AlgOfSize2 (G g₁) X'.y (SquareMatrix3 f a k) :=
    fun f hf a k => algOfSize_mono6 ((hG.iterate_growth_le_tower (by norm_num : 3 ≤ 12) le_rfl).trans
      (hG2Alg1.trans (hG.lowerTail g₁).le)) (ε.size _ _ (hEntryBound _ (hf k) a))
  have hNondegenerateFamily : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → logJacobianDet v f ≠ 0 →
      ∀ k, AlgOfSize2 (G^[5] g₁) X'.y (hRightData f k) := fun f hf hVarMem k =>
    alg_of_size_cramer_solution hG box_estimates_of_three_lifts hi' (g := G g₁) (le_trans hg₁ (hG.lowerTail g₁).le)
      (le_trans (by omega) (four_mul_add_two_le_growth hG (G g₁))) (SquareMatrix3 f) (SquareMatrix3 f₀) γ (mapped_log_deriv_matrix_det_ne_zero ε.j v f hVarMem)
      (hMappedMatrixSize f hf) (hMappedMatrixSize f₀ hfZeroMem) hGammaSize k
  let 𝒢 : Finset (Fin r → Φ) := by
    classical exact Finset.univ.filter fun F => logJacobianDet v (fun k => (F k : X.K)) ≠ 0
  let q : (Fin r → Φ) → Fin r × Fin r → X'.K := fun F kl =>
    hRightData (fun k => (F k : X.K)) kl.1 / hRightData (fun k => (F k : X.K)) kl.2
  let S' : Finset X'.K := by
    classical exact Φ.image ε.j ∪ 𝒢.biUnion fun F => Finset.univ.biUnion fun kl => {q F kl, 1 + q F kl}
  have hS' : IsAdmissible8 (G^[8] g₁) X'.y S' := by
    classical
    have hgBound6 : g ≤ G^[8] g₁ := (by omega : g ≤ g₁).trans (hG.le_growth_iterate 8 g₁)
    refine ⟨?_, fun x hx => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      refine le_trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_))
        (iterate_growth_absorbs_count hG hrs hΦ.1.1 hG2Alg1)
      refine (Finset.sum_le_card_nsmul _ _ (r * r * 2) fun F _ => ?_).trans ?_
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 2 fun kl _ => Finset.card_le_two).trans ?_
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans
          (by simp [Fintype.card_coe, Fintype.card_fin]))
    · rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
        exact algOfSize_mono6 hgBound6 (ε.size g f (hΦ.1.2 f hf))
      · obtain ⟨F, hF, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨kl, -, h⟩ := Finset.mem_biUnion.1 h
        have hs := hNondegenerateFamily (fun k => (F k : X.K)) (fun k => (F k).2) (Finset.mem_filter.1 hF).2
        obtain ⟨h1, h2⟩ := alg_of_size_div_one_add hG box_estimates_of_three_lifts hi' (n := G^[5] g₁) (hg₁.trans (hG.le_growth_iterate 5 g₁))
          (hs kl.1) (hs kl.2)
        rcases Finset.mem_insert.1 h with rfl | h
        · exact algOfSize_mono6 (hG.iterate_growth_le_tower (i := 7) (j := 8) (by norm_num) le_rfl) h1
        · rw [Finset.mem_singleton.1 h]; exact h2
  obtain ⟨Φ', hPhiPrime4, hPhiPrimeContains⟩ := extendFamily2 X' (G^[8] g₁) S' (size_mono16 (hG.le_growth_iterate 8 g₁) hsize') hS'
  have hPhiPrimeRepresents : X'.RepresentsWithOpposite (G^[10] g₁) Φ' := represents_mono ((four_mul_add_two_le_growth hG _).trans
    (hG.iterate_growth_le_tower (i := 9) (j := 10) (by norm_num) le_rfl)) hPhiPrime4
  have hMapMem11 : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => hPhiPrimeContains _ (by
    classical
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero ε.j).2 (hΦ.2.1 f hf))
  have hBetaAux : X'.IndependentVerticalDerivations (G^[10] g₁) b := boundedIndependentDerivations_mono
    (hG.iterate_growth_le_tower (i := 2) (j := 10) (by norm_num) le_rfl) hbDerivations
  have hKey2 : ∀ w, ∃ f γ' : Fin r → X'.K, (∀ x, logDerivPairing f γ' (b x) = logDerivPairing (fun k => ε.j (f₀ k)) γ (b x)) ∧
      (∀ k l, (γ' k / γ' l = 0 ∨ γ' k / γ' l ∈ Φ') ∧ (1 + γ' k / γ' l = 0 ∨ 1 + γ' k / γ' l ∈ Φ')) ∧
      ∀ k, f k ∈ Φ' ∧ X'.admissibleTermAssignment E w (f k) ∧ AlgOfSize2 (G^[10] g₁) X'.y (γ' k) ∧
        placeNorm w (c₀ i₀ * X'.z.val (γ' k)) ≤ bound (-Λ) w := by
    intro w
    obtain ⟨f, netParams, hfc, hf, hContAux⟩ := hLatticeNorm w
    have hfMem5 : ∀ k, f k ∈ Φ := fun k => (hfc k).1
    let F : Fin r → Φ := fun k => ⟨f k, hfMem5 k⟩
    have hF : F ∈ 𝒢 := by simpa only [𝒢, Finset.mem_filter, Finset.mem_univ, true_and] using hf
    have hRightIntegral : ∀ k, hRightData f k ∈ X'.z.A := fun k =>
      hGenAux2 _ (algOfSize_mono6 (hG.iterate_growth_le_tower (i := 5) (j := 10) (by norm_num) le_rfl) (hNondegenerateFamily f hfMem5 hf k))
    have hGammaBound17 : ∀ k, γ k ∈ X'.z.A := fun k =>
      hGenAux2 _ (algOfSize_mono6 (hG.iterate_growth_le_tower (i := 1) (j := 10) (by norm_num) le_rfl) (hGammaSize k))
    have hMappedMatrixIntegral : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) → ∀ a k, SquareMatrix3 f' a k ∈ X'.z.A := fun f' hf' a k =>
      (ε.val _ (hMatrixIntegral f' hf' a k)).1
    have hFamilyIntegralAux : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) →
        (SquareMatrix3 f').map X'.z.val = (logJacobianMatrix v f').map X.z.val := fun f' hf' =>
      Matrix.ext fun a k => hValMap2 _ (hMatrixIntegral f' hf' a k)
    have hsum : ∀ a, ∑ k, netParams k * (logJacobianMatrix v f).map X.z.val a k =
        ∑ k, (logJacobianMatrix v f).map X.z.val a k * (c₀ i₀ * X'.z.val (hRightData f k)) := by
      intro a
      have h1 : ∑ k, netParams k * (logJacobianMatrix v f).map X.z.val a k = θ a := (hContAux a).symm
      have h4 : X'.z.val ((SquareMatrix3 f *ᵥ hRightData f) a) = X'.z.val ((SquareMatrix3 f₀ *ᵥ γ) a) := by rw [hMemF2 f hf]
      rw [val_mulVec X'.z _ _ (hMappedMatrixIntegral f hfMem5) hRightIntegral, val_mulVec X'.z _ _ (hMappedMatrixIntegral f₀ hfZeroMem) hGammaBound17,
        hFamilyIntegralAux f₀ hfZeroMem, hFamilyIntegralAux f hfMem5] at h4
      rw [h1, ← hcZeroSolve]
      have h5 : ((logJacobianMatrix v f₀).map X.z.val *ᵥ c₀) a =
          c₀ i₀ * ((logJacobianMatrix v f₀).map X.z.val *ᵥ fun k => X'.z.val (γ k)) a := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← hGammaVal3 k]; ring
      rw [h5, ← h4]
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hCoeffBound : ∀ k, c₀ i₀ * X'.z.val (hRightData f k) = netParams k := fun k =>
      (congrFun (eq_of_invertible_matrix_row_sums _ (hDetBounded f hfMem5 hf) netParams _ hsum) k).symm
    refine ⟨fun k => ε.j (f k), hRightData f, fun x => ?_, fun k l => ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨-, c, hc⟩ := (hSpanChar (b x)).1 (hSpan ▸ Submodule.subset_span ⟨x, rfl⟩)
      rw [log_deriv_pairing_eq_dot_product ε.j v (b x) c hc f (hRightData f), log_deriv_pairing_eq_dot_product ε.j v (b x) c hc f₀ γ]
      exact congrArg (c ⬝ᵥ ·) (hMemF2 f hf)
    · classical
      have mem : ∀ y ∈ ({q F (k, l), 1 + q F (k, l)} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (hPhiPrimeContains y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨F, hF, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (Finset.mem_insert_self _ _), mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · exact hMapMem11 _ (hfMem5 k)
    · intro p hp hE
      rw [hValMap2 _ (hgen _ (algOfSize_mono6 (hG.le_growth_iterate 8 g) (hΦ.1.2 _ (hfMem5 k))))]
      exact (hfc k).2.1 p hp hE
    · exact algOfSize_mono6 (hG.iterate_growth_le_tower (i := 5) (j := 10) (by norm_num) le_rfl) (hNondegenerateFamily f hfMem5 hf k)
    · rw [hCoeffBound k]
      exact (hfc k).2.2
  have hAux5 := auxiliary_structure_of_components X' E Φ' (G^[10] g₁) r labelIndex cn (fun k => ε.j (f₀ k)) γ b (c₀ i₀) Λ J hStageLift hPhiPrimeRepresents hBetaAux
    (hRLe13.trans (hG.iterate_growth_le_tower (i := 1) (j := 10) (by norm_num) le_rfl))
    (fun i => ⟨algOfSize_mono6 ((by omega : g ≤ g₁).trans (hG.le_growth_iterate 10 g₁))
        (ε.size g _ (hΦ.1.2 _ (hfZeroMem i))),
      algOfSize_mono6 (hG.iterate_growth_le_tower (i := 1) (j := 10) (by norm_num) le_rfl) (hGammaSize i)⟩)
    hi₀ (by rw [hSpan]; exact hinv hWitness) hKer hSumEq4 hMemRadical hDetAux4 hKey2
  let e := Fintype.equivFin ((Fin labelIndex ⊕ Fin cn) ⊕ Unit)
  have hSpanEq : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = Submodule.span X'.K (Set.range b) :=
    congrArg _ (e.symm.surjective.range_comp b)
  have hDerivations3 : X'.IndependentVerticalDerivations (G^[10] g₁) fun a => b (e.symm a) :=
    ⟨fun a => hBetaAux.1 _, hBetaAux.2.1.comp _ e.symm.injective, fun a i => hBetaAux.2.2 _ i⟩
  have hgAux : G^[8] g ≤ G^[10] g₁ :=
    (hG.iterate_growth_le_tower (by norm_num : 8 ≤ 12) le_rfl).trans (hG2Alg1.trans (hG.le_growth_iterate 10 g₁))
  have hLinearGrowth := tagCoordMap X X' ε E Φ Φ' r _ (G^[8] g) (G^[10] g₁) v (fun a => b (e.symm a)) J hgAux hStageBound hStageLift
    (represents_mono (hG.le_growth_iterate 8 g) hΦ) hPhiPrimeRepresents hMapMem11 (boundedIndependentDerivations_mono (hG.le_growth_iterate 8 g) hWitness.1) hDerivations3
    (fun u => by rw [hSpanEq, hSpan]; exact hSpanChar u)
  have hvol := (volumeBounds X' E Φ' (G^[10] g₁) _ (fun a => b (e.symm a)) J hStageLift hPhiPrimeRepresents hDerivations3).2.2.2 _ b hBetaAux hSpanEq.symm
  have hconst := three_halves_growth_le_div hH hGH hGOneLe hJumpLe
  refine ⟨X', Φ', labelIndex, G^[11] g₁, fun a => b (.inl (.inl a)), hRelation5,
    (by have := hG.le_growth_iterate 11 g₁; omega), hStageAux3, represents_mono (hG.iterate_growth_le_tower (by norm_num) le_rfl) hPhiPrimeRepresents,
    ⟨⟨fun a => hBetaAux.1 _, hBetaAux.2.1.comp _ (Sum.inl_injective.comp Sum.inl_injective),
      fun a i => algOfSize_mono6 (hG.iterate_growth_le_tower (by norm_num) le_rfl) (hBetaAux.2.2 _ i)⟩,
      fun a a' => hHtShift _ (Submodule.subset_span ⟨a, rfl⟩) _ (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast hComparison5
  have key : 2 * min Λ (r * Λ) ≤ (cn + 2) * Λ := by
    rcases le_total 0 Λ with h | h
    · nlinarith [min_le_left Λ (r * Λ), Nat.cast_nonneg (α := ℝ) cn]
    · nlinarith [min_le_right Λ (r * Λ)]
  unfold GaussianRayAgreement.symmetricTowerExcess at hLinearGrowth ⊢
  rw [hvol] at hAux5
  linarith

end ArithmeticCore.V.Main7.stages2
