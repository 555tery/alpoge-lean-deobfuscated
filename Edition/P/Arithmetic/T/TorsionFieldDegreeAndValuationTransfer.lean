/- Reading edition
Uses the Cartan normalizer hypothesis to exclude p-divisibility of the torsion field
degree and relates ramification, torsion descent, and normalized products under base
change.
-/

module
public import P.Arithmetic.T.TorsionFieldAndDivisibilityStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

namespace TorsionFieldValuationTransfer

open ArithmeticResults StatementData IsDedekindDomain NumberField WeierstrassCurve Matrix
open scoped Classical

section ValuationPowerRelation

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem projective_vanishing_order_one : projectiveVanishingOrder v (1 : K) = 0 := by
  simp [projectiveVanishingOrder]

theorem projective_vanishing_order_mul7 {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : projectiveVanishingOrder v (a * b) = projectiveVanishingOrder v a + projectiveVanishingOrder v b := by
  rw [projectiveVanishingOrder, projectiveVanishingOrder, projectiveVanishingOrder, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha)
    ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem projective_vanishing_order_prod2 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    projectiveVanishingOrder v (∏ i ∈ s, f i) = ∑ i ∈ s, projectiveVanishingOrder v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [projective_vanishing_order_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      projective_vanishing_order_mul7 v (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem order_pow_zero_of_valuation_eq_one {x : K} (hx : v.valuation K x = 1) (n : ℕ) :
    projectiveVanishingOrder v (x ^ n) = 0 := by
  simp [projectiveVanishingOrder, map_pow, hx]

end ValuationPowerRelation

theorem exists_order_extension_factor_dvd_finrank {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [IsGalois F K] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (w' : HeightOneSpectrum (𝓞 K)) (e : ℕ), e ∣ Module.finrank F K ∧
      ∀ x : F, projectiveVanishingOrder w' (algebraMap F K x) = e * projectiveVanishingOrder w x := by
  obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 K)))
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P
  let w' : HeightOneSpectrum (𝓞 K) := ⟨P, hPp, hP0⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hPl
  refine ⟨w', w.asIdeal.ramificationIdx' w'.asIdeal, ?_, fun x => ?_⟩
  · let : MulSemiringAction Gal(K/F) (𝓞 K) := IsIntegralClosure.MulSemiringAction (𝓞 F) F K (𝓞 K)
    have := IsGaloisGroup.of_isFractionRing Gal(K/F) (𝓞 F) (𝓞 K) F K
    have hMapEq12 : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) w.asIdeal ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
      exact w.ne_bot
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' _ _ hMapEq12,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal Gal(K/F),
      ← IsGalois.card_aut_eq_finrank,
      ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn w.asIdeal (𝓞 K) Gal(K/F)]
    exact (dvd_mul_right _ _).mul_left _
  · rw [projectiveVanishingOrder, projectiveVanishingOrder, ← HeightOneSpectrum.valuation_liesOver K w w' x, WithZero.log_pow]
    simp

section Action

variable {F : Type} [Field F]

theorem galois_action_mul (W : WeierstrassCurve F) (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : GeometricPoints W) : galoisAction W (σ * τ) T = galoisAction W σ (galoisAction W τ T) := by
  simp only [galoisAction]
  rw [Affine.Point.map_map]
  rfl

theorem galois_action_one (W : WeierstrassCurve F) (T : GeometricPoints W) : galoisAction W 1 T = T := by
  cases T <;> rfl

theorem p_smul_torsion_map_eq_zero {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by ext i; simp
  rw [this, map_zero]

theorem fixes_torsion_of_pow_fixes (hNormAux : NormalizerUnipotentTrivial) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : HasCartanNormalizerImage W p) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ T : GeometricPoints W, p • T = 0 → galoisAction W (σ ^ p) T = T) :
    ∀ T : GeometricPoints W, p • T = 0 → galoisAction W σ T = T := by
  obtain ⟨e, J, ⟨hinj, hsurj⟩, hIndexJ, hact⟩ := hN
  have hex : ∀ a, ∃ b, e b = galoisAction W σ (e a) := fun a => by
    obtain ⟨b, hb⟩ := hsurj (galoisAction W σ (e a))
      (by rw [← map_nsmul, p_smul_torsion_map_eq_zero, map_zero])
    exact ⟨b, hb⟩
  choose φ hφ using hex
  have hAdd2 : ∀ a b, φ (a + b) = φ a + φ b := fun a b =>
    hinj (by rw [hφ, map_add, map_add, map_add, hφ, hφ])
  let inducedMap3 := (AddMonoidHom.mk' φ hAdd2).toZModLinearMap p
  let g : Matrix (Fin 2) (Fin 2) (ZMod p) := (LinearMap.toMatrix' inducedMap3)ᵀ
  have hg : ∀ a, a ᵥ* g = φ a := fun a => by
    simp only [g, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have thetaLevel : ∀ M N : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ a, a ᵥ* M = a ᵥ* N) → M = N := by
    intro M N h
    have : Mᵀ = Nᵀ := Matrix.toLin'.injective (LinearMap.ext fun a => by
      simp only [Matrix.toLin'_apply, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, h])
    simpa using congrArg Matrix.transpose this
  obtain ⟨s, hs⟩ := hact σ
  have hcomm : g * J = J * g ∨ g * J = -(J * g) := by
    have key : ∀ a, a ᵥ* (J * g) = (s : ℤ) • (a ᵥ* (g * J)) := fun a => by
      apply hinj
      rw [← Matrix.vecMul_vecMul, hg, hφ, hs a (φ a) (hφ a).symm, ← Matrix.vecMul_vecMul, hg,
        map_zsmul]
    rcases Int.units_eq_one_or s with rfl | rfl
    · left; exact (thetaLevel _ _ fun a => by simpa using key a).symm
    · right
      have : J * g = -(g * J) := thetaLevel _ _ fun a => by simpa [Matrix.vecMul_neg] using key a
      rw [this, neg_neg]
  have hIterate : ∀ k a, e (φ^[k] a) = galoisAction W (σ ^ k) (e a) ∧ a ᵥ* g ^ k = φ^[k] a := by
    intro k
    induction k with
    | zero => intro a; simp [galois_action_one]
    | succ k ih =>
      intro a
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hφ, (ih a).1, ← galois_action_mul, ← pow_succ']
      · rw [pow_succ, ← Matrix.vecMul_vecMul, (ih a).2, hg, Function.iterate_succ_apply']
  have hgp : g ^ p = 1 := thetaLevel _ _ fun a => by
    rw [(hIterate p a).2, Matrix.vecMul_one]
    exact hinj (by rw [(hIterate p a).1, hσ _ (p_smul_torsion_map_eq_zero e a)])
  have hg1 := hNormAux p hp2 J g hIndexJ hcomm hgp
  intro T hT
  obtain ⟨a, rfl⟩ := hsurj T hT
  rw [← hφ, ← hg, hg1, Matrix.vecMul_one]

theorem prime_not_dvd_torsion_field_degree (hNormAux : NormalizerUnipotentTrivial) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : HasCartanNormalizerImage W p) (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L]
    (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ ∈ L.fixingSubgroup ↔ ∀ T : GeometricPoints W, p • T = 0 → galoisAction W σ T = T) :
    ¬ p ∣ Module.finrank F L := by
  intro hdvd
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card p hdvd
  let σ := τ.liftNormal (AlgebraicClosure F)
  have hSigmaEq2 : ∀ x : L, σ (x : AlgebraicClosure F) = ((τ x : L) : AlgebraicClosure F) :=
    fun x => AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) x
  have hPowBound8 : ∀ k (x : L), (σ ^ k) (x : AlgebraicClosure F) = ((τ ^ k) x : AlgebraicClosure F) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, AlgEquiv.mul_apply, hSigmaEq2, ih, pow_succ, AlgEquiv.mul_apply]
  have hSigmaMem : σ ^ p ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [hPowBound8 p ⟨x, hx⟩, ← hτ, pow_orderOf_eq_one]
    rfl
  have hσ : σ ∈ L.fixingSubgroup := (hfix σ).2 (fixes_torsion_of_pow_fixes hNormAux hp2 hN σ ((hfix _).1 hSigmaMem))
  have hτ1 : τ = 1 := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [← hSigmaEq2]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x x.2
  rw [hτ1, orderOf_one] at hτ
  exact (Fact.out : p.Prime).one_lt.ne hτ

end Action

section Transfer

variable {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M]
  [IsScalarTower F K M] (W : WeierstrassCurve F)

theorem map_base_change_tower : (W.baseChange K).map (algebraMap K M) = W.baseChange M :=
  WeierstrassCurve.map_baseChange W (IsScalarTower.toAlgHom F K M)

theorem x_rep_zero_map (Q : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) Q).xRep 0 =
      algebraMap K M (Q.xRep 0) := by
  cases Q with
  | zero => exact (map_one (algebraMap K M)).symm
  | some x y h => simp [Affine.Point.map_some]

theorem algebra_map_normalized_torsion_product (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    algebraMap K M (normalizedTorsionProduct (W.baseChange K) p P) =
      normalizedTorsionProduct (W.baseChange M) p
        (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) P) := by
  have hb₂ : (W.baseChange M).b₂ = algebraMap K M (W.baseChange K).b₂ := by
    rw [← map_base_change_tower (K := K), map_b₂]
  have hB4 : (W.baseChange M).b₄ = algebraMap K M (W.baseChange K).b₄ := by
    rw [← map_base_change_tower (K := K), map_b₄]
  have hB6_2 : (W.baseChange M).b₆ = algebraMap K M (W.baseChange K).b₆ := by
    rw [← map_base_change_tower (K := K), map_b₆]
  have hΔ : (W.baseChange M).Δ = algebraMap K M (W.baseChange K).Δ := by
    rw [← map_base_change_tower (K := K), map_Δ]
  simp only [normalizedTorsionProduct, importedTwoCubic, map_div₀, map_pow, map_prod, map_add, map_mul, map_ofNat,
    ← map_nsmul, x_rep_zero_map, hb₂, hB4, hB6_2, hΔ]

end Transfer

theorem exists_torsion_lift_of_fixed {F : Type} [Field F] [CharZero F] {W : WeierstrassCurve F} {p : ℕ}
    (L : IntermediateField F (AlgebraicClosure F))
    (hfix : ∀ σ ∈ L.fixingSubgroup, ∀ T : GeometricPoints W, p • T = 0 → galoisAction W σ T = T)
    (T : GeometricPoints W) (hT : p • T = 0) : ∃ P : (W.baseChange L).toAffine.Point,
      Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F)) P = T := by
  cases T with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hmem : ∀ z, (∀ σ ∈ L.fixingSubgroup, σ z = z) → z ∈ L := fun z hz => by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      exact hz
    have hxy : ∀ σ ∈ L.fixingSubgroup, σ x = x ∧ σ y = y := fun σ hσ => by
      have := hfix σ hσ _ hT
      simp only [galoisAction, Affine.Point.map_some, Affine.Point.some.injEq] at this
      exact this
    let x' : L := ⟨x, hmem x fun σ hσ => (hxy σ hσ).1⟩
    let y' : L := ⟨y, hmem y fun σ hσ => (hxy σ hσ).2⟩
    have hns : (W.baseChange L).toAffine.Nonsingular x' y' :=
      (W.toAffine.baseChange_nonsingular (IsScalarTower.toAlgHom F L (AlgebraicClosure F)).injective
        x' y').mp h
    exact ⟨.some x' y' hns, rfl⟩

end TorsionFieldValuationTransfer

open ArithmeticResults StatementData IsDedekindDomain NumberField WeierstrassCurve TorsionFieldValuationTransfer
open scoped Classical

theorem torsion_valuation_transfer_of_inputs : TorsionFieldValuationTransfer := by
  intro hProdAux hTB hTransform hNormAux F _ _ W p hΔ hp hp20 hN w hwp hj
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨e, he, hProdBound⟩ := hTB F W p hΔ hp3
  obtain ⟨L, _, _, hfix⟩ := hTransform F W p hΔ hp3
  have : NumberField L := NumberField.of_module_finite F L
  have hNotDvd2 := prime_not_dvd_torsion_field_degree hNormAux (by omega) hN L hfix
  obtain ⟨w', E, hE, hValEq⟩ := exists_order_extension_factor_dvd_finrank (K := L) w
  have hENonneg : E ≠ 0 := by
    rintro rfl
    exact Module.finrank_pos.ne' (zero_dvd_iff.1 hE)
  have hEAuxBound : ¬ p ∣ E := fun h => hNotDvd2 (h.trans hE)
  choose P hP using fun v : Fin 2 → ZMod p =>
    exists_torsion_lift_of_fixed L (fun σ hσ => (hfix σ).1 hσ) (e v) (p_smul_torsion_map_eq_zero e v)
  have hDeltaMapNe : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hjSpec : jInv2 (W.baseChange L) = algebraMap F L (jInv2 W) := by
    simp only [jInv2, WeierstrassCurve.baseChange, map_c₄, map_Δ, map_div₀, map_pow]
  have hPointOrder3 : ∀ v, v ≠ 0 → addOrderOf (P v) = p := by
    intro v hWitness
    rw [← addOrderOf_injective _ (Affine.Point.map_injective
      (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F))) (P v), hP v]
    refine addOrderOf_eq_prime (p_smul_torsion_map_eq_zero e v) fun h0 => hWitness (he.1 ?_)
    rw [h0, map_zero]
  set S := Finset.univ.erase (0 : Fin 2 → ZMod p) with hS4
  have hr0 : ∀ v ∈ S, normalizedTorsionProduct (W.baseChange L) p (P v) ≠ 0 := fun v hWitness =>
    (hProdAux L (W.baseChange L) p (P v) hDeltaMapNe hp hp3
      (by convert hPointOrder3 v (Finset.ne_of_mem_erase hWitness))).1
  have hRhoProd : algebraMap F L ((p : F) ^ (12 * (p - 1))) *
      ∏ v ∈ S, normalizedTorsionProduct (W.baseChange L) p (P v) = 1 := by
    apply (algebraMap L (AlgebraicClosure F)).injective
    rw [map_mul, map_prod, map_one, ← IsScalarTower.algebraMap_apply, map_pow, map_natCast, ← hProdBound]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [algebra_map_normalized_torsion_product W p (P v), ← hP v]
    congr!
  have hsum : ∑ v ∈ S, projectiveVanishingOrder w' (normalizedTorsionProduct (W.baseChange L) p (P v)) = 0 := by
    have h := congrArg (projectiveVanishingOrder w') hRhoProd
    rw [projective_vanishing_order_mul7 _ ((map_ne_zero _).2 (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
      (Finset.prod_ne_zero_iff.2 hr0), projective_vanishing_order_prod2 _ _ _ hr0, hValEq,
      order_pow_zero_of_valuation_eq_one w hwp, mul_zero, zero_add, projective_vanishing_order_one] at h
    exact h
  have hValuationAux13 : projectiveVanishingOrder w' (jInv2 (W.baseChange L)) = E * projectiveVanishingOrder w (jInv2 W) := by rw [hjSpec, hValEq]
  have hneg : E * projectiveVanishingOrder w (jInv2 W) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast Nat.pos_of_ne_zero hENonneg) hj
  by_contra hConsequence2
  have imported_bound_spec : ∀ v ∈ S, projectiveVanishingOrder w' (normalizedTorsionProduct (W.baseChange L) p (P v)) ≤
      ((p : ℤ) - 1) * (E * projectiveVanishingOrder w (jInv2 W)) := by
    intro v hWitness
    have hloc := ((hProdAux L (W.baseChange L) p (P v) hDeltaMapNe hp hp3
      (by convert hPointOrder3 v (Finset.ne_of_mem_erase hWitness))).2 w').2 (by rw [hValuationAux13]; exact hneg)
    rw [hValuationAux13] at hloc
    rcases hloc with h | h
    · exact h
    · exfalso
      apply hConsequence2
      have hdvd : (p : ℤ) ∣ ((p : ℤ) - 1) * ((E : ℤ) * projectiveVanishingOrder w (jInv2 W)) :=
        ⟨-projectiveVanishingOrder w' (normalizedTorsionProduct (W.baseChange L) p (P v)), by linarith⟩
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpr.dvd_or_dvd hdvd with h1 | h1
      · have h2 : (p : ℤ) ∣ 1 := by simpa using dvd_sub (dvd_refl (p : ℤ)) h1
        have := Int.eq_one_of_dvd_one (by positivity) h2
        omega
      · rcases hpr.dvd_or_dvd h1 with h2 | h2
        · exact absurd (Int.natCast_dvd_natCast.mp h2) hEAuxBound
        · exact h2
  have hle := Finset.sum_le_sum imported_bound_spec
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hS : (0 : ℤ) < S.card := by
    have : Pi.single 0 1 ∈ S := by simp [hS4]
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast hp20
    linarith
  nlinarith [mul_neg_of_pos_of_neg hp1 hneg]

end ArithmeticCore.ExtendedVars.RationalPlaces
