/- Reading edition
Identifies the torsion action of a compatible lattice map and shows that Galois transport
intertwines its reduction with an integer multiple of a conjugate generator.
-/

module
public import P.Consequences.G.GaloisTransportOfFrickeTorsionFrames
public import P.Consequences.P.PrimitiveIsogenyMatrices
public import P.Consequences.S.ScaledLatticeTorsionParametrization
public import P.Consequences.C.ConjugationOfLatticeMultiplierMaps
public import P.Consequences.C.ComplexEmbeddingsAreConjugate
public import P.Consequences.L.LatticeScalarWeierstrassHomomorphism
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private lemma weierstrass_point_eq_of_sub_mem_lattice {W' : WeierstrassCurve ℂ} {Λ : PeriodPair}
    (hΛ : IsCompatiblePeriodPair W' Λ) {u w : ℂ} (h : u - w ∈ Λ.lattice) :
    weierstrassPoint W' Λ u = weierstrassPoint W' Λ w := by
  have e := weierstrass_point_add weierstrassP_surjective_and_fibers hΛ (u - w) w
  rwa [sub_add_cancel, (weierstrassPoint_eq_zero_iff weierstrassP_surjective_and_fibers hΛ _).2 h, zero_add] at e

private lemma compatible_map_on_torsion {τ₁ τ₂ : ℍ} {X : Matrix (Fin 2) (Fin 2) ℤ}
    (hX : IsMobiusTransform X τ₁ τ₂) {W₁ W₂ : WeierstrassCurve ℂ} {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ γ : ℂ}
    (hBetaPowLeLambda : IsCompatiblePeriodPair W₂ Λ₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hLatticeTwo : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (periodPairOf τ₂).lattice, z = c₂ * ω)
    (hγ : γ = c₂ * detAutomorphyQuotient X τ₁ / c₁) {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrassPoint W₁ Λ₁ z) = weierstrassPoint W₂ Λ₂ (γ * z))
    {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}
    (he₁ : ∀ v, e₁ v = weierstrassPoint W₁ Λ₁ (c₁ * torsionPoint p v τ₁))
    (he₂ : ∀ v, e₂ v = weierstrassPoint W₂ Λ₂ (c₂ * torsionPoint p v τ₂)) (v : Fin 2 → ZMod p) :
    Ψ (e₁ v) = e₂ (X.map ((↑) : ℤ → ZMod p) *ᵥ v) := by
  rw [he₁, hΨ, he₂]
  refine weierstrass_point_eq_of_sub_mem_lattice hBetaPowLeLambda ((hLatticeTwo _).2 ⟨_, det_quotient_torsion_congr hX p v, ?_⟩)
  rw [hγ]
  field_simp

omit [NumberField F] in
theorem galois_transport_compatible_matrix (f : Frame W p L) (hΔ : W.Δ ≠ 0) (hj : jInv2 W ≠ 0)
    (hj' : jInv2 W ≠ 1728) (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    {X X' : Matrix (Fin 2) (Fin 2) ℤ} (hX : IsMobiusTransform X (f.τ a) (f.τ b))
    (hgen : ∀ Z, IsMobiusTransform Z (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) → ∃ k : ℤ, Z = k • X') :
    ∃ k : ℤ, f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (k : ZMod p) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
  have hF := weierstrassP_surjective_and_fibers
  obtain ⟨τ, hτ⟩ := complex_embeddings_conjugate f.ι (f.ι.comp (s : L →+* L))
  have hτ' : ∀ x, τ (f.ι x) = f.ι (s x) := hτ
  have hMapEq12 : ∀ c : F →+* L, (W.map (f.ι.comp c)).map (τ : ℂ →+* ℂ) =
      W.map (f.ι.comp ((s : L →+* L).comp c)) := by
    intro c
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    simp [hτ']
  obtain ⟨sourceLattice, hAgreement2, hLambdaAux2, hca, hCompatibleA⟩ := exists_compatible_scaled_period_pair f hΔ a
  obtain ⟨hDimLe2, finalCost, hBInv, hcb, hCompatibleB⟩ := exists_compatible_scaled_period_pair f hΔ b
  obtain ⟨sourceLatticeComp, ca', hPeriodA, hCEq6, hCompatibleAComp⟩ := exists_compatible_scaled_period_pair f hΔ ((s : L →+* L).comp a)
  obtain ⟨targetLatticeComp, add_self_add_one_bound, hPeriodB, hRepresentation, hCompatibleBComp⟩ :=
      exists_compatible_scaled_period_pair f hΔ ((s : L →+* L).comp b)
  obtain ⟨hFactorEq2, -, heProp⟩ := exists_scaled_torsion_parametrization (f.τ a) p hLambdaAux2 hca hCompatibleA
  obtain ⟨hIdentity5, -, heAux2⟩ := exists_scaled_torsion_parametrization (f.τ b) p hBInv hcb hCompatibleB
  obtain ⟨ea', -, hSmulA⟩ := exists_scaled_torsion_parametrization (f.τ ((s : L →+* L).comp a)) p hPeriodA hCEq6 hCompatibleAComp
  obtain ⟨eb', hbb', hSmulB⟩ := exists_scaled_torsion_parametrization (f.τ ((s :
      L →+* L).comp b)) p hPeriodB hRepresentation hCompatibleBComp
  obtain ⟨scalarFactor, hEpsMul2, hSBound3⟩ := frame_torsion_map_eq_signed_action f hj hj' hp s a τ hτ'
      hLambdaAux2 hca hCompatibleA hPeriodA hCEq6
    hCompatibleAComp (hMapEq12 a)
  obtain ⟨linearMap2, hEpsSq, hSAux2⟩ := frame_torsion_map_eq_signed_action f hj hj' hp s b τ hτ' hBInv hcb
      hCompatibleB hPeriodB hRepresentation
    hCompatibleBComp (hMapEq12 b)
  have hμ : ∀ ω ∈ (periodPairOf (f.τ a)).lattice, detAutomorphyQuotient X (f.τ a) * ω ∈
      (periodPairOf (f.τ b)).lattice := det_quotient_mem_multipliers hX
  have hBeta : finalCost * detAutomorphyQuotient X (f.τ a) / hAgreement2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hcb (det_automorphy_quotient_ne_zero hX)) hca
  have hβ : ∀ ω ∈ sourceLattice.lattice, finalCost * detAutomorphyQuotient X (f.τ a) / hAgreement2 * ω ∈ hDimLe2.lattice := by
    intro ω hω
    obtain ⟨pt2, hOmegaAux8, rfl⟩ := (hCompatibleA ω).1 hω
    refine (hCompatibleB _).2 ⟨_, hμ pt2 hOmegaAux8, ?_⟩
    field_simp
  obtain ⟨Ψ, hΨ⟩ := exists_weierstrass_point_hom_of_mul hF hLambdaAux2 hBInv hβ
  obtain ⟨hTauBeta, hcomm⟩ :=
    conjugate_multiplier_and_point_map hF τ (hMapEq12 a) (hMapEq12 b) hLambdaAux2 hBInv hPeriodA hPeriodB hBeta hβ
  obtain ⟨auxMap, hTransform2⟩ := exists_weierstrass_point_hom_of_mul hF hPeriodA hPeriodB hTauBeta
  have hMuPrimeNe : ca' * τ (finalCost * detAutomorphyQuotient X (f.τ a) / hAgreement2) / add_self_add_one_bound ≠ 0 :=
    div_ne_zero (mul_ne_zero hCEq6 ((map_ne_zero τ).2 hBeta)) hRepresentation
  have hμ' : ca' * τ (finalCost * detAutomorphyQuotient X (f.τ a) / hAgreement2) / add_self_add_one_bound ∈
      multiplierSubgroup (periodPairOf (f.τ ((s : L →+* L).comp a))) (periodPairOf (f.τ ((s : L →+* L).comp b))) := by
    change ∀ ω ∈ (periodPairOf (f.τ ((s : L →+* L).comp a))).lattice, _ * ω ∈
      (periodPairOf (f.τ ((s : L →+* L).comp b))).lattice
    intro pt2 hOmegaAux8
    obtain ⟨ω₁, hω₁, h1⟩ := (hCompatibleBComp _).1 (hTauBeta _ ((hCompatibleAComp _).2 ⟨pt2, hOmegaAux8, rfl⟩))
    convert hω₁ using 1
    rw [div_mul_eq_mul_div, div_eq_iff hRepresentation]
    linear_combination h1
  obtain ⟨Z, hDataZ, hZSpec14⟩ := exists_matrix_of_multiplier hμ' hMuPrimeNe
  obtain ⟨k, rfl⟩ := hgen Z hDataZ
  have hTorsionRep := compatible_map_on_torsion hX hBInv hca hcb hCompatibleB rfl hΨ heProp heAux2
  have hγ : τ (finalCost * detAutomorphyQuotient X (f.τ a) / hAgreement2) =
      add_self_add_one_bound * detAutomorphyQuotient (k • X') (f.τ ((s : L →+* L).comp a)) / ca' := by
    rw [hZSpec14]
    field_simp
  have hTorsionComp := compatible_map_on_torsion hDataZ hPeriodB hCEq6 hRepresentation hCompatibleBComp hγ hTransform2 hSmulA hSmulB
  have key : ∀ v, eb' ((linearMap2 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) =
      eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((scalarFactor • f.S s a) *ᵥ v)) := by
    intro v
    calc eb' ((linearMap2 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v))
        = mapAffinePointTo (τ : ℂ →+* ℂ) (hMapEq12 b) (hIdentity5 (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) := by
          rw [hSmulB, heAux2, hSAux2]
      _ = mapAffinePointTo (τ : ℂ →+* ℂ) (hMapEq12 b) (Ψ (hFactorEq2 v)) := by rw [hTorsionRep]
      _ = auxMap (mapAffinePointTo (τ : ℂ →+* ℂ) (hMapEq12 a) (hFactorEq2 v)) := hcomm Ψ auxMap hΨ hTransform2 _
      _ = auxMap (ea' ((scalarFactor • f.S s a) *ᵥ v)) := by rw [hSmulA, heProp, hSBound3]
      _ = eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((scalarFactor • f.S s a) *ᵥ v)) := hTorsionComp _
  have hMapEq2 : (linearMap2 • f.S s b) * X.map ((↑) : ℤ → ZMod p) =
      (k • X').map ((↑) : ℤ → ZMod p) * (scalarFactor • f.S s a) := by
    ext i j
    have h := hbb'.1 (key (Pi.single j 1))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h i
  have hMapSmul : (k • X').map ((↑) : ℤ → ZMod p) = (k : ZMod p) • X'.map ((↑) : ℤ → ZMod p) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have hSignSq2 : linearMap2 * linearMap2 = 1 := by rcases hEpsSq with rfl | rfl <;> simp
  have hMatrixRelation : f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (linearMap2 * scalarFactor * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
    calc f.S s b * X.map ((↑) : ℤ → ZMod p)
        = (linearMap2 * linearMap2) • (f.S s b * X.map ((↑) : ℤ → ZMod p)) := by rw [hSignSq2, one_smul]
      _ = linearMap2 • ((linearMap2 • f.S s b) * X.map ((↑) : ℤ → ZMod p)) := by rw [smul_mul_assoc, smul_smul]
      _ = linearMap2 • ((k • X').map ((↑) : ℤ → ZMod p) * (scalarFactor • f.S s a)) := by rw [hMapEq2]
      _ = (linearMap2 * scalarFactor * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
          rw [hMapSmul, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, (k₀ : ZMod p) = linearMap2 * scalarFactor * k := by
    rcases hEpsMul2 with rfl | rfl <;> rcases hEpsSq with rfl | rfl
    exacts [⟨k, by ring⟩, ⟨-k, by push_cast; ring⟩, ⟨-k, by push_cast; ring⟩, ⟨k, by ring⟩]
  exact ⟨k₀, by rw [hk₀]; exact hMatrixRelation⟩

end ArithmeticResults.DegreeTheory
