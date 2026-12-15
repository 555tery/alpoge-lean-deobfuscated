/- Reading edition
Combines complex uniformization, torsion product identities, Weierstrass function fibers,
modular invariance and integral expansions to construct paired torsion evaluation data.
-/

module
public import P.Consequences.T.TruncatedJPrimeBoundsFromThousand
public import P.Consequences.G.GaloisDeterminantCyclotomicCompatibilityPart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
public import P.Consequences.S.SimultaneousTorsionFieldExtensionPart2
public import P.Consequences.D.DescentOfComplexTorsionBasis
public import P.Consequences.G.GaloisActionOnNumberFieldTorsionPart2
public import P.Consequences.G.GoodApproximationValuesInFieldRangePart2
public import P.Consequences.A.ApproximationOrderBoundFromJInvariantsPart3
public import P.Consequences.G.GoodApproxEmbeddingCompatibilityPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem paired_torsion_data_of_modular_inputs (hU : CompatiblePeriodPairExists) (hKeyLe : ComplexUniformization3)
    (hTB : GeometricTorsionProductIdentity)
    (hF : WeierstrassPFiberDescription) (hPowLe8 : GaloisDetCyclotomicCompatibility) (hJEstimate5 : jIntegralExpansion)
    (hTranslate2 : orbitPolynomialIntegral) (hLocal34 : frickeInvariance) (hComp9 : frickeIntegralExpansion) (hPairs : wpDifferenceUnits)
    (hIndexJ : jSurjectiveOrbits) (hJRel : latticeJEqJ) (hTwoBound : TwoVariableQExpansionPolynomialInJ) :
        PairedTorsionEvaluationData := by
  intro K _ _ W₁ W₂ σ₀ p _ hΔ₁ hDisc hp
  obtain ⟨W, rfl, rfl⟩ : ∃ W : Fin 2 → WeierstrassCurve K, W 0 = W₁ ∧ W 1 = W₂ :=
    ⟨![W₁, W₂], rfl, rfl⟩
  have hW : ∀ i, (W i).Δ ≠ 0 := Fin.forall_fin_two.2 ⟨hΔ₁, hDisc⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨L, _, _, _, _, _, ι, rfl, ⟨ζ, hζ⟩, hCoord⟩ :=
    exists_galois_field_for_two_curves hU hKeyLe hTB K W hW σ₀ p hp3
  have hV : ∀ i, ((W i).map (ι.comp (algebraMap K L))).Δ ≠ 0 := fun i => by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 (hW i)
  choose lambdaCast hCoeffEq7 hc using fun (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) =>
    exists_torsion_basis_weierstrass hU hKeyLe V hV p
  choose e he using fun i : Fin 2 => exists_torsion_basis_of_complex_coords (W i) ι p (hCoeffEq7 _ (hV i))
    (hc _ (hV i)).2.2.1 (hc _ (hV i)).2.2.2.1 (hCoord i)
  let τ : Fin 2 → ℍ := fun i => ⟨(lambdaCast _ (hV i)).ω₁ / (lambdaCast _ (hV i)).ω₂, (hc _ (hV i)).2.1⟩
  have hCharPow : IsPrimitiveRoot ζ p := by
    have h1 : IsPrimitiveRoot (rootOfUnity p) p := by
      have h := ZMod.stdAddChar_coe (N := p) 1
      simp only [Int.cast_one, mul_one] at h
      rw [rootOfUnity, h]
      exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)
    rw [← hζ] at h1
    exact h1.of_map_of_injective ι.injective
  have hcyc : ∀ x ∈ cyclotomicIntegers p, x ∈ ι.fieldRange := by
    intro x hx
    have hle : cyclotomicIntegers p ≤ ι.fieldRange.toSubring :=
      Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨ζ, hζ⟩)
    exact hle hx
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, ζ, W,
    e, τ, rfl, rfl, hCharPow, rfl, ?_, fun i => ⟨(he i).2.1, (he i).2.2⟩, ?_, ?_, ?_⟩
  · intro hPair2
    have key : ∀ (V V' : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) (hV' : V'.Δ ≠ 0), V = V' →
        lambdaCast V hV = lambdaCast V' hV' ∧ ∀ v, (hCoeffEq7 V hV v).xRep 0 = (hCoeffEq7 V' hV' v).xRep 0 := by
      rintro V _ hV hV' rfl
      exact ⟨rfl, fun _ => rfl⟩
    have hk := key _ _ (hV 0) (hV 1) (by rw [hPair2])
    refine ⟨UpperHalfPlane.ext ?_, fun v => ι.injective ?_⟩
    · change (lambdaCast _ (hV 0)).ω₁ / (lambdaCast _ (hV 0)).ω₂ = (lambdaCast _ (hV 1)).ω₁ / (lambdaCast _ (hV 1)).ω₂
      rw [hk.1]
    · rw [(he 0).1, (he 1).1]
      exact hk.2 v
  · intro i
    refine ⟨lambdaCast _ (hV i), (hc _ (hV i)).1, rfl, fun v hWitness => ?_⟩
    rw [(he i).1 v, (hc _ (hV i)).2.2.2.2 v hWitness, WeierstrassCurve.map_b₂]
    rfl
  · intro σ i M hM
    exact torsion_action_det_eq_cyclotomic_character hPowLe8 hTB (W i) (hW i) p hp3 (e i) ⟨(he i).2.1, (he i).2.2⟩ ζ
      hCharPow σ M hM
  · intro t N A r b β n m R hL ψ hψ
    have hj : ∀ i, modularJ (τ i) = ι (algebraMap K L (jInv2 (W i))) := by
      intro i
      obtain ⟨h2, h3⟩ := (hc _ (hV i)).1
      have hd : (W i).Δ = ((W i).c₄ ^ 3 - (W i).c₆ ^ 2) / 1728 := by
        rw [eq_div_iff (by norm_num), mul_comm]
        exact (W i).c_relation
      rw [j_eq_period_formula hJRel (lambdaCast _ (hV i)) (τ i) rfl, h2, h3, WeierstrassCurve.map_c₄,
        WeierstrassCurve.map_c₆, jInv2, hd]
      simp only [RingHom.comp_apply, map_div₀, map_sub, map_pow, map_ofNat]
      ring
    have hw : ∀ i k (v : Fin 2 → ZMod p), v ≠ 0 → frickeFunction k p v (τ i) ∈ ι.fieldRange := by
      intro i k v hWitness
      obtain ⟨h0, h1, h2⟩ := fricke_functions_eq_period_formulas p (lambdaCast _ (hV i)) (τ i) rfl v
      obtain ⟨hg2, hg3⟩ := (hc _ (hV i)).1
      obtain ⟨a, ha⟩ : ∃ a : L, 12 * (lambdaCast _ (hV i)).g₂ = ι a :=
        ⟨algebraMap K L (W i).c₄, by rw [hg2, WeierstrassCurve.map_c₄, RingHom.comp_apply]; ring⟩
      obtain ⟨c, hc'⟩ : ∃ c : L, 216 * (lambdaCast _ (hV i)).g₃ = ι c :=
        ⟨algebraMap K L (W i).c₆, by rw [hg3, WeierstrassCurve.map_c₆, RingHom.comp_apply]; ring⟩
      obtain ⟨x, hx⟩ : ∃ x : L,
          (lambdaCast _ (hV i)).weierstrassP (torsionPeriodArgument p (lambdaCast _ (hV i)) v) = ι x := by
        refine ⟨(e i v).xRep 0 + algebraMap K L (W i).b₂ / 12, ?_⟩
        rw [map_add, map_div₀, map_ofNat, (he i).1 v, (hc _ (hV i)).2.2.2.2 v hWitness,
          WeierstrassCurve.map_b₂, RingHom.comp_apply]
        ring
      fin_cases k
      · change frickeFunction 0 p v (τ i) ∈ _
        rw [h0, ha, hc', hx]
        exact ⟨a * c * x / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change frickeFunction 1 p v (τ i) ∈ _
        rw [h1, ha, hc', hx]
        exact ⟨a ^ 2 * x ^ 2 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change frickeFunction 2 p v (τ i) ∈ _
        rw [h2, ha, hc', hx]
        exact ⟨c * x ^ 3 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
    have hb : ∀ i (k : Fin r), b k (τ i) ∈ ι.fieldRange := fun i k =>
      ModularExpansionData.basis_value_mem_field_range hTranslate2 hJEstimate5 hLocal34 hComp9 hPairs hIndexJ hJRel hF ι hp hcyc (τ i)
        ⟨_, (hj i).symm⟩ (hw i) hL k
    have hR : R ψ (τ 0) (τ 1) ∈ ι.fieldRange := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
      rw [eq_div_of_mul_eq hn ((mul_comm _ _).trans (hL.tensor ψ (τ 0) (τ 1) hψ))]
      refine Subfield.div_mem _ (Subfield.sum_mem _ fun k _ => Subfield.sum_mem _ fun k' _ =>
        Subfield.mul_mem _ (Subfield.mul_mem _ (hcyc _ (m ψ k k').2) (hb 0 k)) (hb 1 k')) ?_
      exact ⟨n, map_natCast ι n⟩
    obtain ⟨ρ, hρ⟩ := hR
    let θ : cyclotomicIntegers p →+* L := (ι.rangeRestrictFieldEquiv.symm : ι.fieldRange →+* L).comp
      ((cyclotomicIntegers p).subtype.codRestrict ι.fieldRange fun x => hcyc x x.2)
    have hθ : ∀ x, ι (θ x) = x := fun x => ι.rangeRestrictFieldEquiv_apply_symm_apply _
    refine ⟨ρ, hρ, fun w => ?_, fun σ => ?_⟩
    · exact ModularExpansionData.weighted_neg_j_orders_le_eval_order hTwoBound ι θ hθ hL (τ 0) (τ 1) _ _ (hj 0).symm (hj 1).symm
        ψ hψ ρ hρ w
    · exact ModularExpansionData.exists_conjugate_approximation_value hTranslate2 hJEstimate5 hIndexJ ι hcyc hL (τ 0)
        (τ 1) (fun k => ⟨hb 0 k, hb 1 k⟩)
        _ _ (hj 0).symm (hj 1).symm ψ hψ ρ hρ σ

end ArithmeticResults
