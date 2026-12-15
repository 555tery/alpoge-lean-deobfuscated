/- Reading edition
Proves an exponent identity collecting powers of a unit t into t raised to the loss
weight, and uses it to transfer polynomial bounds under graded scaling.
-/

module

public import P.AbelianHeights.A.AtlasPolynomialFamilyStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

private lemma unit_pow_loss_weight_eq {k : Type} [Field k] (𝒮 : ProductCompatibility k) (p : ℕ) (t : kˣ) :
    ((t : k) ^ 𝒮.offset6) ^ 𝒮.rank * ((t : k) ^ 𝒮.orderBound4) ^ (𝒮.dim + 𝒮.rank) *
      ((t : k) ^ 𝒮.rank2) ^ p * ((t : k) ^ 𝒮.degree6) ^ (p * 𝒮.dim) =
      (t : k) ^ 𝒮.lossWeight p := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht, ProductCompatibility.lossWeight]
  congr 1
  push_cast
  ring

theorem weighted_scaling_reduction : WeightedScalingReduction := by
  intro hS hE hU p _ k _ _ _ 𝒮 𝒜 P hP t z l f
  have hk : Function.Injective (algebraMap k 𝒜.Gen) := (algebraMap k 𝒜.Gen).injective
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap hk p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.dualNumberDatum.injective p
  obtain ⟨δ₀, hDeltaMem2, hDeltaLe8, hδ₀, hfr, hPolyBound4⟩ := hP.1
  refine map_injective (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) 𝒜.inj_map ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, map_mul, map_C]
  refine hU p k 𝒮 𝒜.Gen 𝒜.gen _ l f _ _ hP.1 (𝒜.hJacobianUnit f) fun δ ϖ hδ hϖ => ?_
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  obtain ⟨δ', hDeltaPos, hVal2, hForms⟩ := hS p _ _ _ _ _ _ _ _ 𝒜.gen.dualNumberDatum 𝒜.dualNumberGrading
    (𝒜.pick4 t).toMorphism2 (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
    (algebraMap k 𝒜.Gen z) δ ϖ (fun d v hWitness => by rw [(𝒜.pick4 t).onFun_degree d v hWitness, hunit]) hϖ
  have hRealization := hE p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒜.gen.dualNumberDatum 𝒜.gen.dualNumberDatum (𝒜.pick4 t).toMorphism2
    𝒜.gen.dualFormData 𝒜.gen.dualFormData _ _ _ _ (𝒜.gen.polynomialJacobianCoords f) δ₀ (hDeltaMem2 f) (hDeltaLe8 f) δ' ϖ l.1 l.2
    𝒜.gen.dual_form_orthonormal (𝒜.pick4 t).compatible hδ₀ (hfr f) hDeltaPos hForms
  have key : (eval fun i => δ (algebraMap 𝒮.Base 𝒜.gen.Red2 (𝒮.frame f i))).comp
      ((map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)).comp
        (eval₂Hom (C.comp ((𝒜.pick4 t).act3 : 𝒮.Red →+* 𝒮.Red))
          fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p))) =
      (eval₂Hom (𝒜.pick4 t).onBase2
        fun i => δ' (algebraMap 𝒮.Base 𝒜.gen.Red2 (𝒮.frame f i))).comp
        (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) := by
    refine ringHom_ext (fun a => ?_) fun i => ?_
    · simp [(𝒜.pick4 t).coord_act]
    · simp [hVal2 _ (𝒜.grading f i), 𝒜.gen.hBaseCoord, Algebra.smul_def]
  have h1 := RingHom.congr_fun key (P l f)
  simp only [RingHom.comp_apply, coe_eval₂Hom] at h1
  rw [h1, show map _ (P l f) = _ from hPolyBound4 l f, hRealization, (𝒜.pick4 t).det_eq2,
    𝒜.gen.hBaseCoord, (𝒜.pick4 t).coord_act,
    (𝒜.pick4 t).act_grade _ _ (𝒮.jacobian_mem_grade f), map_smul,
    Algebra.smul_def, ← unit_pow_loss_weight_eq]
  simp only [RingHom.coe_coe, AlgHom.commutes, map_mul, map_pow]
  ring

end ArithmeticCore.AbelianHeights2.SlotRelation
