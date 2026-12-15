/- Reading edition
Constructs the torsion representation and combines inertia invariance with Fricke
estimates to obtain an inertia matrix of order p for p ≥ 1000 at poles of j of order below
p away from 6p.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.I.InertiaAndRamificationIndexPart3
public import P.Consequences.T.TorsionFixedElementAtSmallJPolePart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Order

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem projective_vanishing_order_mul4 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder w (x * y) = projectiveVanishingOrder w x + projectiveVanishingOrder w y := by
  unfold projectiveVanishingOrder
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem projective_vanishing_order_zpow (x : L) (k : ℤ) : projectiveVanishingOrder w (x ^ k) =
    k * projectiveVanishingOrder w x := by
  unfold projectiveVanishingOrder
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem projective_vanishing_order_inv3 (x : L) : projectiveVanishingOrder w x⁻¹ = -projectiveVanishingOrder w x := by
  simpa using projective_vanishing_order_zpow w x (-1)

private theorem vanishing_order_nonneg_iff_valuation_le_one {x : L} (hx : x ≠ 0) : 0 ≤ projectiveVanishingOrder w x ↔
    w.valuation L x ≤ 1 := by
  unfold projectiveVanishingOrder
  rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx),
    WithZero.exp_zero]

private theorem projective_vanishing_order_prod (s : Finset L) (hs : ∀ x ∈ s, x ≠ 0) :
    projectiveVanishingOrder w (∏ x ∈ s, x) = ∑ x ∈ s, projectiveVanishingOrder w x := by
  induction s using Finset.induction_on with
  | empty => simp [projectiveVanishingOrder]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      projective_vanishing_order_mul4 w (hs a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun x hx => hs x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hs x (Finset.mem_insert_of_mem hx)]

end Order
section Inertia

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]

private theorem IsInertiaAt2.valuation_apply_le_one {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt2 w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_le _ hx (hσ x hx).le

private theorem IsInertiaAt2.valuation_apply_lt_one {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt2 w σ) {x : L} (hx : w.valuation L x < 1) : w.valuation L (σ x) < 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hx (hσ x hx.le)

private theorem IsInertiaAt2.mul {w : HeightOneSpectrum (𝓞 L)} {σ τ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt2 w σ) (hτ : IsInertiaAt2 w τ) : IsInertiaAt2 w (σ * τ) := by
  intro x hx
  have h : (σ * τ) x - x = σ (τ x - x) + (σ x - x) := by
    rw [AlgEquiv.mul_apply, map_sub]
    ring
  rw [h]
  exact Valuation.map_add_lt _ (hσ.valuation_apply_lt_one (hτ x hx)) (hσ x hx)

private theorem is_inertia_at_one (w : HeightOneSpectrum (𝓞 L)) : IsInertiaAt2 w (1 : L ≃ₐ[F] L) :=
  fun x _ => by simp

private def inertiaSubgroupAt [FiniteDimensional F L] (w : HeightOneSpectrum (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | IsInertiaAt2 w σ}
  one_mem' := is_inertia_at_one w
  mul_mem' hσ hτ := IsInertiaAt2.mul hσ hτ
  inv_mem' := by
    intro σ hσ
    have hPowBound8 : ∀ n : ℕ, IsInertiaAt2 w (σ ^ n) := by
      intro n
      induction n with
      | zero => exact is_inertia_at_one w
      | succ n ih => rw [pow_succ]; exact ih.mul hσ
    have h : σ ^ (orderOf σ - 1) = σ⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ),
        pow_orderOf_eq_one]
    show IsInertiaAt2 w σ⁻¹
    rw [← h]
    exact hPowBound8 _

private theorem order_map_eq_mul_order_uniformizer {w : HeightOneSpectrum (𝓞 L)} {τ : L ≃ₐ[F] L}
    (hτ : ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (τ x) ≤ 1) {ϖ : L}
    (hϖ : projectiveVanishingOrder w ϖ = 1) {x : L} (hx : x ≠ 0) : projectiveVanishingOrder w (τ x) =
        projectiveVanishingOrder w x * projectiveVanishingOrder w (τ ϖ) := by
  have hVarpiPos : ϖ ≠ 0 := by
    rintro rfl
    simp [projectiveVanishingOrder] at hϖ
  have hkReal : ϖ ^ projectiveVanishingOrder w x ≠ 0 := zpow_ne_zero _ hVarpiPos
  set u := x * (ϖ ^ projectiveVanishingOrder w x)⁻¹ with huDef
  have hu0 : u ≠ 0 := mul_ne_zero hx (inv_ne_zero hkReal)
  have hTauU2 : τ u ≠ 0 := by simpa using hu0
  have hu : projectiveVanishingOrder w u = 0 := by
    rw [projective_vanishing_order_mul4 w hx (inv_ne_zero hkReal), projective_vanishing_order_inv3, projective_vanishing_order_zpow, hϖ]
    ring
  have hTau : projectiveVanishingOrder w (τ u) = 0 := by
    have h1 : 0 ≤ projectiveVanishingOrder w (τ u) :=
      (vanishing_order_nonneg_iff_valuation_le_one w hTauU2).2 (hτ u ((vanishing_order_nonneg_iff_valuation_le_one w hu0).1 hu.ge))
    have hu' : projectiveVanishingOrder w u⁻¹ = 0 := by rw [projective_vanishing_order_inv3, hu, neg_zero]
    have h2 : 0 ≤ projectiveVanishingOrder w (τ u⁻¹) :=
      (vanishing_order_nonneg_iff_valuation_le_one w (by simpa using hu0)).2
        (hτ _ ((vanishing_order_nonneg_iff_valuation_le_one w (inv_ne_zero hu0)).1 hu'.ge))
    rw [map_inv₀, projective_vanishing_order_inv3] at h2
    omega
  have hx' : x = u * ϖ ^ projectiveVanishingOrder w x := by
    rw [huDef, mul_assoc, inv_mul_cancel₀ hkReal, mul_one]
  conv_lhs => rw [hx']
  rw [map_mul, map_zpow₀, projective_vanishing_order_mul4 w hTauU2 (zpow_ne_zero _ (by simpa using hVarpiPos)), hTau,
    projective_vanishing_order_zpow]
  ring

private theorem order_eq_of_mem_inertia_subgroup [FiniteDimensional F L] {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ inertiaSubgroupAt w) (x : L) : projectiveVanishingOrder w (σ x) = projectiveVanishingOrder w x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨ϖ, hUniformizer2⟩ := w.valuation_exists_uniformizer L
  have hϖ : projectiveVanishingOrder w ϖ = 1 := by simp [projectiveVanishingOrder, hUniformizer2]
  have hVarpiPos : ϖ ≠ 0 := by
    rintro rfl
    simp [projectiveVanishingOrder] at hϖ
  have hσ' : IsInertiaAt2 w σ⁻¹ := (inertiaSubgroupAt w).inv_mem hσ
  have hc : projectiveVanishingOrder w (σ ϖ) * projectiveVanishingOrder w (σ⁻¹ ϖ) = 1 := by
    have h := order_map_eq_mul_order_uniformizer (τ := σ⁻¹) (fun y hy => hσ'.valuation_apply_le_one hy) hϖ
      (x := σ ϖ) (by simpa using hVarpiPos)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, hϖ] at h
    exact h.symm
  have hc0 : 0 ≤ projectiveVanishingOrder w (σ ϖ) :=
    (vanishing_order_nonneg_iff_valuation_le_one w (by simpa using hVarpiPos)).2
      ((show IsInertiaAt2 w σ from hσ).valuation_apply_le_one ((vanishing_order_nonneg_iff_valuation_le_one w hVarpiPos).1 (by omega)))
  have hc1 : projectiveVanishingOrder w (σ ϖ) = 1 := Int.eq_one_of_mul_eq_one_right hc0 hc
  rw [order_map_eq_mul_order_uniformizer (fun y hy => (show IsInertiaAt2 w σ from hσ).valuation_apply_le_one hy) hϖ hx, hc1,
    mul_one]

end Inertia
section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L] {W : WeierstrassCurve F} {p : ℕ}

private theorem RepresentsTorsionAction.unique_of_injective
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    {σ : L ≃ₐ[F] L} {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : RepresentsTorsionAction e σ M)
    (h' : RepresentsTorsionAction e σ M') : M = M' := by
  have hWitness : ∀ v, M.mulVec v = M'.mulVec v := fun v => he ((h v).symm.trans (h' v))
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (hWitness (Pi.single j 1)) i

private theorem represents_torsion_action_one (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    RepresentsTorsionAction e (1 : L ≃ₐ[F] L) 1 := by
  intro v
  rw [Matrix.one_mulVec]
  generalize e v = P
  cases P <;> rfl

private theorem RepresentsTorsionAction.mul {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point}
    {σ τ : L ≃ₐ[F] L} {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : RepresentsTorsionAction e σ M)
    (hτ : RepresentsTorsionAction e τ N) : RepresentsTorsionAction e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) :=
    AlgHom.ext fun _ => rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private theorem exists_matrix_representing_torsion_action2 [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (heBound2 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), RepresentsTorsionAction e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ v, φ (e v) ∈ e.range := by
    intro v
    refine heBound2 _ ?_
    have hWitness : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, ← map_nsmul, hWitness, map_zero, map_zero]
  choose g hg using hmem
  have hAdd2 : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    apply he
    rw [hg, map_add, map_add, map_add, hg, hg]
  let f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := he (by rw [hg, map_zero, map_zero])
      map_add' := hAdd2 }
  refine ⟨LinearMap.toMatrix' (f.toZModLinearMap p), fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg v).symm

private noncomputable def torsionActionHom [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (heBound2 : ∀ T, p • T = 0 → T ∈ e.range) : (L ≃ₐ[F] L) →* (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => (exists_matrix_representing_torsion_action2 he heBound2 σ).choose
      map_one' := (exists_matrix_representing_torsion_action2 he heBound2 1).choose_spec.unique_of_injective he
        (represents_torsion_action_one e)
      map_mul' := fun σ τ => (exists_matrix_representing_torsion_action2 he heBound2 (σ * τ)).choose_spec.unique_of_injective he
        ((exists_matrix_representing_torsion_action2 he heBound2 σ).choose_spec.mul
          (exists_matrix_representing_torsion_action2 he heBound2 τ).choose_spec) }

private theorem torsion_action_hom_spec [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (heBound2 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    RepresentsTorsionAction e σ (torsionActionHom he heBound2 σ : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  (exists_matrix_representing_torsion_action2 he heBound2 σ).choose_spec

end Torsion
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem exists_inertia_torsion_matrix_order_p
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hGAuxiliary2 : frickeGaloisAction) (hWAux4 : frickeRelations)
    (hScale : wpDifferenceUnits) (hTranslate2 : orbitPolynomialIntegral) (hHoms : matrixAgreementRigidity) (hGen4 : jSurjectiveOrbits)
    (hJsubO : jRamificationOrder) (hIndexJ : latticeJEqJ) (hExistsCoeff2 : frickeFirstCoeffDifference) (hSubset2 : puiseuxRootBound)
    (hQLower : QExpansionPolynomialInJ) (hQProp : SymmetricFunctionsPolynomialInJ) (hQBound : TwoVariableQExpansionPolynomialInJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hvSix : projectiveVanishingOrder v (6 * p : F) = 0)
    (hWitness : 0 < -projectiveVanishingOrder v (jInv2 W) ∧ -projectiveVanishingOrder v (jInv2 W) < p) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt2 w σ ∧
      RepresentsTorsionAction P.e σ M ∧ orderOf M = p := by
  obtain ⟨y, hy0, hFixY2, m, hm, hMean⟩ := exists_torsion_fixed_of_small_j_pole hW8 hWBound hGAuxiliary2 hWAux4 hScale
    hTranslate2 hHoms hGen4 hJsubO hIndexJ hExistsCoeff2 hSubset2 hQLower hQProp hQBound hΔ hp hζ P hwv hvSix hWitness
  by_contra hNonzero
  set I := inertiaSubgroupAt (F := F) w with hI
  set ρ := (torsionActionHom P.embed_injective2 P.torsionMemRange).comp I.subtype with hρ
  have hcard : ¬ p ∣ Nat.card ρ.range := by
    intro hd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨σ, hσ⟩ := g.2
    have hValEq : orderOf ((ρ σ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = p := by
      rw [orderOf_units, hσ, Subgroup.orderOf_coe, hg]
    exact hNonzero ⟨σ, _, σ.2, torsion_action_hom_spec P.embed_injective2 P.torsionMemRange (σ : L ≃ₐ[F] L),
      hValEq⟩
  have hKer : ρ.ker ≤ MulAction.stabilizer I y := by
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff]
    have h1 : (torsionActionHom P.embed_injective2 P.torsionMemRange (σ : L ≃ₐ[F] L) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := by
      rw [MonoidHom.mem_ker] at hσ
      exact congrArg Units.val hσ
    have h2 := torsion_action_hom_spec P.embed_injective2 P.torsionMemRange (σ : L ≃ₐ[F] L)
    rw [h1] at h2
    exact hFixY2 _ h2
  have hk : ¬ p ∣ (MulAction.orbit I y).ncard := by
    rw [← MulAction.index_stabilizer]
    exact fun h => hcard ((Subgroup.index_ker ρ) ▸ h.trans (Subgroup.index_dvd_of_le hKer))
  have hfin : (MulAction.orbit I y).Finite := Set.finite_range fun g : I => g • y
  set s := hfin.toFinset with hsDef2
  have hmem : ∀ x, x ∈ s ↔ ∃ g : I, (g : L ≃ₐ[F] L) y = x := by
    intro x
    rw [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
    rfl
  have hs : ∀ x ∈ s, x ≠ 0 ∧ projectiveVanishingOrder w x = projectiveVanishingOrder w y := by
    intro x hx
    obtain ⟨g, rfl⟩ := (hmem x).1 hx
    exact ⟨by simpa using hy0, order_eq_of_mem_inertia_subgroup g.2 y⟩
  have hOrderProd2 : projectiveVanishingOrder w (∏ x ∈ s, x) = s.card * projectiveVanishingOrder w y := by
    rw [projective_vanishing_order_prod w s fun x hx => (hs x hx).1, Finset.sum_congr rfl fun x hx => (hs x hx).2,
      Finset.sum_const, nsmul_eq_mul]
  have hfix : ∀ σ ∈ I, σ (∏ x ∈ s, x) = ∏ x ∈ s, x := by
    intro σ hσ
    rw [map_prod]
    refine Finset.prod_nbij' (fun x => σ x) (fun x => σ.symm x) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩ * g, rfl⟩
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩⁻¹ * g, rfl⟩
    · intro x _
      simp
    · intro x _
      simp
  have hN : 0 < relativeRamificationIndex (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have hNotDvd2 : ¬ (relativeRamificationIndex (F := F) w : ℤ) ∣ projectiveVanishingOrder w (∏ x ∈ s, x) := by
    rw [hOrderProd2]
    rintro ⟨t, ht⟩
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have h1 : (relativeRamificationIndex (F := F) w : ℤ) * (s.card * m) =
        relativeRamificationIndex (F := F) w * (p * t) := by
      linear_combination (-(s.card : ℤ)) * hMean + (p : ℤ) * ht
    have h2 := mul_left_cancel₀ (by exact_mod_cast hN.ne') h1
    rcases hpz.dvd_or_dvd ⟨t, h2⟩ with h3 | h3
    · rw [← Set.ncard_eq_toFinset_card _ hfin] at h3
      exact hk (Int.natCast_dvd_natCast.mp h3)
    · exact hm h3
  obtain ⟨σ, hσ, hScale17⟩ := inertia_of_ramification_nondivisibility hwv _ hNotDvd2
  exact hScale17 (hfix σ hσ)

end ArithmeticResults
