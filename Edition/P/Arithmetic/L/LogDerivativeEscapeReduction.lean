/- Reading edition
Combines pole and place hypotheses with preservation of divisorial valuations under
algebraic restriction to derive the logarithmic derivative escape criterion.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.D.DerivationRestrictionToSubfields
public import P.Arithmetic.V.ValuationExtensionAndBasisCardinality
public import P.Arithmetic.D.DiscreteValuationForLogDerivativeEscape

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open MvPolynomial ArithmeticCore.EffectiveDerivationBounds.PolynomialBounds11 DivisorialValuationReduction

theorem derive_log_derivative_escape : DivisorialValuationReduction := by
  intro pole place comap K M ι _ _ _ _ _ _ n τ R D H ρ hτ hTauAux16 hKM hMReal hRData hDAux8 hEntropyBound2 hHNonneg hDProp hMulRho hρ
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := hTauAux16
  obtain ⟨g, hg⟩ := hRData
  set u : Finset M := t.image (algebraMap K M) ∪ g ∪ Finset.univ.biUnion (fun j => g.image (D j)) ∪ {ρ}
  set K₁ := IntermediateField.adjoin ℚ (u : Set M)
  have hu : ∀ y ∈ u, y ∈ K₁ := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have hsK : ∀ j, ∀ x ∈ (g : Set M), x ∈ K₁ ∧ D j x ∈ K₁ := by
    intro j x hx
    refine ⟨hu x (by simp [u, Finset.mem_coe.mp hx]), hu _ ?_⟩
    simp only [u, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    exact Or.inl (Or.inr ⟨j, Finset.mem_univ _, x, hx, rfl⟩)
  have hgAux : ∀ x ∈ (g : Set M), x ∈ R := fun x hx => hg ▸ Algebra.subset_adjoin hx
  have hRSub : R ≤ K₁.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le fun x hx => hu x (by simp [u, Finset.mem_coe.mp hx])
  have hRhoMem9 : ρ ∈ K₁ := hu ρ (by simp [u])
  have hKIncl : ∀ x : K, algebraMap K M x ∈ K₁ := by
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ (t : Set K) := ht ▸ IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hu _ (by simp [u, Finset.mem_coe.mp hx])
    | algebraMap q => rw [← IsScalarTower.algebraMap_apply]; exact K₁.algebraMap_mem q
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  set F := IntermediateField.adjoin ℚ (g : Set M)
  have hRF : R ≤ F.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _)
  have hstab : ∀ j, ∀ y ∈ K₁, D j y ∈ K₁ := fun j y hy =>
    derivation_mem_of_integral (D j) F K₁ (adjoin_closed_under_derivation (D j) K₁ g (hsK j)) hy
      (IsAlgebraic.tower_top_of_subalgebra_le hRF (hMReal y)).isIntegral
  set R₁ : Subalgebra ℚ K₁ := R.comap K₁.val with hR₁
  let d := fun j => restrictDerivation2 (D j) K₁ (hstab j)
  let φ₀ : R₁ →+* R :=
    { toFun := fun r => ⟨((r : K₁) : M), r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ₀ :=
    ⟨fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun r : R => (r : M)) hab)),
      fun r => ⟨⟨⟨r, hRSub r.2⟩, r.2⟩, rfl⟩⟩
  let φ := RingEquiv.ofBijective φ₀ hφ
  have hcomp : (algebraMap R M).comp (φ : R₁ →+* R) = (K₁.val : K₁ →+* M).comp (algebraMap R₁ K₁) :=
    RingHom.ext fun _ => rfl
  have hinj : Function.Injective (K₁.val : K₁ →+* M) := Subtype.val_injective
  have hint : ∀ y : K₁, IsIntegral R (y : M) → IsIntegral R₁ y := fun y hy =>
    isIntegral_of_ringEquiv_comp φ (K₁.val : K₁ →+* M) hinj hcomp hy
  have hTopFG : (⊤ : IntermediateField ℚ K₁).FG := by
    refine IntermediateField.fg_def.mpr ⟨Subtype.val ⁻¹' (u : Set M),
      u.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
    apply IntermediateField.map_injective K₁.val
    rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
      Set.image_preimage_eq_of_subset (fun y hy => ⟨⟨y, hu y hy⟩, rfl⟩), ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have hRFG : R₁.FG := by
    refine Subalgebra.fg_of_fg_map R₁ K₁.val Subtype.val_injective ?_
    rw [hR₁, Subalgebra.map_comap_eq, inf_eq_left.mpr fun r hr => ⟨⟨r, hRSub hr⟩, rfl⟩]
    exact ⟨g, hg⟩
  have hAlgebraic6 : ∀ y : K₁, IsAlgebraic R₁ y := fun y =>
    (isAlgebraic_ringHom_iff_of_comp_eq φ (K₁.val : K₁ →+* M) hinj hcomp).mp (hMReal y)
  have hHMem3 : H ∈ K₁ := hRSub hEntropyBound2
  have hRho6 : ¬ IsIntegral R₁ (⟨ρ, hRhoMem9⟩ : K₁) := fun h =>
    hρ (by simpa using IsIntegral.map_of_comp_eq (φ : R₁ →+* R) (K₁.val : K₁ →+* M) hcomp h)
  obtain ⟨s, T, v, hT, hvAux3, hvRho, hlog, z, hz, hEvalAux⟩ := exists_place_pole_bounded_derivations pole place R₁ d ⟨H, hHMem3⟩ ⟨ρ, hRhoMem9⟩ hTopFG
    hAlgebraic6 hRFG (fun j r hr => hint _ (by simpa [d] using hDAux8 j _ hr)) hEntropyBound2 (fun e => hHNonneg (congrArg Subtype.val e))
    (fun j => hint _ (by simpa [d] using hDProp j)) (hint _ (by simpa using hMulRho)) hRho6
  have : Algebra.IsAlgebraic K M := hKM
  have : Algebra.IsAlgebraic K₁ M := ⟨fun y => IsAlgebraic.tower_top_of_subalgebra_le hRSub (hMReal y)⟩
  obtain rfl := basis_size_eq_of_common_algebraic_ext (M := M) hτ hT
  obtain ⟨O, hO⟩ := exists_valuation_subring_comap_eq (K₁.val : K₁ →+* M) v.valuationSubring
  have hmem : ∀ y : K₁, (y : M) ∈ O ↔ v y ≤ 1 := fun y => by
    rw [← Valuation.mem_valuationSubring_iff, ← hO, ValuationSubring.mem_comap]
    rfl
  have hRhoMembership : ρ ∉ O := fun h => absurd ((hmem ⟨ρ, hRhoMem9⟩).mp h) (not_le.mpr hvRho)
  have hDivEq2 : V.SchemeSetting2.IsDivisorial2 ℚ (s + 1) O := by
    refine ⟨fun a => (hmem (algebraMap ℚ K₁ a)).mpr (hvAux3 _ (R₁.algebraMap_mem a)),
      fun h => hRhoMembership (h ▸ ValuationSubring.mem_top _), fun i => (z i : M), fun i => (hmem (z i)).mpr (hz i),
      fun P hP => ?_⟩
    have hP1 := hEvalAux P hP
    have hy0 : aeval z P ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
    have hVal2 : aeval (fun i => (z i : M)) P = ((aeval z P : K₁) : M) := (comp_aeval_apply (f := z) K₁.val P).symm
    erw [hVal2]
    refine valuation_eq_one_of_inv_le_one O.valuation (fun h => hy0 (Subtype.val_injective h))
      ((O.valuation_le_one_iff _).mpr ((hmem _).mpr hP1.le)) ((O.valuation_le_one_iff _).mpr ?_)
    rw [← IntermediateField.coe_inv, hmem, map_inv₀, hP1, inv_one]
  refine ⟨O, comap K M (s + 1) O hKM hDivEq2, fun r hr => (hmem ⟨r, hRSub hr⟩).mpr (hvAux3 _ hr), hRhoMembership, fun j x => ?_⟩
  exact (hmem (d j ⟨_, hKIncl x⟩ / ⟨_, hKIncl x⟩)).mpr (hlog j _)

end ArithmeticCore.Complete2.IdealSheafHeightBounds
