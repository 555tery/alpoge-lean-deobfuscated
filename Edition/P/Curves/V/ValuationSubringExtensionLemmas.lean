/- Reading edition
Basic valuation subring facts. Units are the elements whose inverse is integral, residue
fields of algebraically closed fields stay algebraically closed, and algebraic elements
have normalized integral polynomials. These feed a valuation extension result.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace ValuationExtensionExists
open IntermediateField Polynomial

theorem inv_mem_of_isUnit {L : Type} [Field L] (W : ValuationSubring L) (y : W) (h : IsUnit y) :
    (y : L)⁻¹ ∈ W := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  have : (y : L) * z = 1 := by simpa using congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right this]; exact z.2

theorem isUnit_of_inv_mem {L : Type} [Field L] (W : ValuationSubring L) (y : W)
    (h0 : (y : L) ≠ 0) (h : (y : L)⁻¹ ∈ W) : IsUnit y :=
  IsUnit.of_mul_eq_one (a := y) ⟨_, h⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h0]))

theorem isAlgClosed_of_surjective_residue {k E : Type} [Field k] [IsAlgClosed k] [Field E]
    (A : ValuationSubring k) (τ : A →+* E) (hτ : Function.Surjective τ) : IsAlgClosed E := by
  refine IsAlgClosed.of_exists_root _ fun p hMon hirr => ?_
  obtain ⟨q, hq, hDegEq22, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => hτ _) hMon
  have hp1 : p.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by rw [hMon.natDegree_eq_zero.1 h]; exact isUnit_one)
  have hd : (q.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
    exact Polynomial.degree_ne_of_natDegree_ne (hDegEq22 ▸ hp1)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  have hx0 : Polynomial.eval₂ A.subtype x q = 0 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hx; exact hx
  have hint : IsIntegral A x := ⟨q, hqm, hx0⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨τ y, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom]
  have : Polynomial.eval y q = 0 := by
    apply Subtype.val_injective
    have := Polynomial.eval₂_hom A.subtype y (p := q)
    simp only [ValuationSubring.coe_subtype] at this
    rw [← this]; simpa using hx0
  rw [this, map_zero]

theorem exists_normalized_integral_poly {F k : Type} [Field F] [Field k] [Algebra F k] (B : ValuationSubring k)
    (a : k) (ha : IsAlgebraic F a) : ∃ p : F[X], (∀ i, algebraMap F k (p.coeff i) ∈ B) ∧
      (∃ i, B.valuation (algebraMap F k (p.coeff i)) = 1) ∧ aeval a p = 0 := by
  obtain ⟨p, hp0, hpa⟩ := ha
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => B.valuation (algebraMap F k (p.coeff j))) (Polynomial.nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  have hWitness : B.valuation (algebraMap F k (p.coeff i)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  refine ⟨Polynomial.C (p.coeff i)⁻¹ * p, fun j => ?_, ⟨i, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_C_mul, ← B.valuation_le_one_iff, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hj : j ∈ p.support
    · exact (inv_mul_le_one₀ (zero_lt_iff.2 hWitness)).2 (hmax j hj)
    · rw [Polynomial.notMem_support_iff.1 hj]; simp
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc]; simp
  · simp [hpa]

theorem exists_dominating_valuation_subring {K L : Type} [Field K] [Field L] [Algebra K L] (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, (∀ f ∈ V, algebraMap K L f ∈ W) ∧
      ∀ f ∈ V, (algebraMap K L f)⁻¹ ∈ W → f⁻¹ ∈ V := by
  obtain ⟨W, hle, hloc⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.map (algebraMap K L) V.toLocalSubring)
  refine ⟨W, fun f hf => hle ⟨f, hf, rfl⟩, fun f hf hinv => ?_⟩
  by_cases h0 : f = 0
  · simp [h0]
  let y : (LocalSubring.map (algebraMap K L) V.toLocalSubring).toSubring :=
    ⟨algebraMap K L f, ⟨f, hf, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle y) :=
    IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by simp [y, h0]))
  have hy : IsUnit y := isUnit_of_map_unit _ _ hu
  obtain ⟨z, hz⟩ := hy.exists_right_inv
  obtain ⟨g, hg, hzSpec3⟩ := z.2
  have hfg : algebraMap K L (f * g) = 1 := by
    rw [map_mul, hzSpec3]; simpa [y] using congrArg Subtype.val hz
  have : f * g = 1 := (algebraMap K L).injective (by rw [hfg, map_one])
  rw [inv_eq_of_mul_eq_one_right this]; exact hg

end ValuationExtensionExists

theorem valuation_extension_of_inputs : ReductionBoundsOfGenusInvariance := by
  intro hE hFG hEF hELe6 hDL _
  intro F K k L _ _ _ _ _ _ _ _ _ _ _ _ _ g w hadj hgen hReductionBound
  obtain ⟨V, κ, hNonneg2, _, _, _, hRhoPositive, φ, hV, hRhoPos, hcon, hGen10, hφ, hDegEq22⟩ := hReductionBound
  have hfin : Finite κ := by
    let D : MilnorWood2.Field.FrobeniusPointReduction F K g :=
      { w := w, O := (V.comap (algebraMap F K)).toSubring, V := V, κ := κ, L := hNonneg2, ρ := hRhoPositive,
        φ := φ, mem := fun a => ⟨hV a, hV a⟩, surjective_to_field := hRhoPos, constants := hcon,
        genus2 := ⟨hgen, hGen10⟩, regular := ⟨hφ, hDegEq22⟩ }
    exact (hE.regular F K g D).1
  have : PerfectField κ := PerfectField.ofFinite
  have hFunctionField : IsFunctionField2 F K := (((hFG F K).1 g).1 hgen).1
  have hFunctionFieldBase : IsFunctionField2 κ hNonneg2 := (((hFG κ hNonneg2).1 g).1 hGen10).1
  have hPhiEq5 : φ.1 ∉ (algebraMap F K).range := by
    rintro ⟨a, ha⟩
    apply hφ
    have : hRhoPositive φ ∈ ((algebraMap κ hNonneg2).range : Set hNonneg2) := by
      rw [← hcon]; exact ⟨φ, ⟨a, ha⟩, rfl⟩
    exact this
  have hPhiNonvanish := hgen.2 φ.1 hPhiEq5
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic F k := IsAlgClosure.isAlgebraic
  obtain ⟨hTrace6, hxDegree⟩ := (hEF F K k L hFunctionField inferInstance hadj).2.2 φ.1 hPhiNonvanish.1
  obtain ⟨W, hWV, hWNondeg⟩ := ValuationExtensionExists.exists_dominating_valuation_subring (L := L) V
  let ι : V →+* W := (algebraMap K L).restrict V W hWV
  have hZeroCriterion : ∀ y : W, IsLocalRing.residue W y = 0 ↔ ¬ IsUnit y := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hScale3 : ∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1 := by
    intro a
    rw [IsScalarTower.algebraMap_apply F K L]
    refine ⟨fun h => ?_, fun h => hWV _ ((hV a).2 h)⟩
    by_contra hw
    have hNormBound4 : algebraMap F K a ∉ V := fun h' => hw ((hV a).1 h')
    have hinv : (algebraMap F K a)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left hNormBound4
    exact hNormBound4 (by simpa using hWNondeg _ hinv (by simpa using h))
  have hKer : RingHom.ker hRhoPositive ≤ RingHom.ker ((IsLocalRing.residue W).comp ι) := by
    intro v hWitness
    rw [RingHom.mem_ker] at hWitness ⊢
    rw [RingHom.comp_apply, hZeroCriterion]
    intro hu
    have h0 : (v : K) ≠ 0 := by
      intro h0
      have : ι v = 0 := Subtype.ext (by simp [ι, h0])
      exact not_isUnit_zero (this ▸ hu)
    have hvu : IsUnit v := ValuationExtensionExists.isUnit_of_inv_mem V v h0
      (hWNondeg v v.2 (ValuationExtensionExists.inv_mem_of_isUnit W (ι v) hu))
    exact (hvu.map hRhoPositive).ne_zero hWitness
  let ψ : hNonneg2 →+* IsLocalRing.ResidueField W := hRhoPositive.liftOfSurjective hRhoPos ⟨_, hKer⟩
  have hψ : ∀ v, ψ (hRhoPositive v) = IsLocalRing.residue W (ι v) := fun v =>
    RingHom.liftOfSurjective_comp_apply hRhoPositive hRhoPos ⟨_, hKer⟩ v
  letI : Algebra hNonneg2 (IsLocalRing.ResidueField W) := ψ.toAlgebra
  letI : Algebra κ (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap κ hNonneg2)).toAlgebra
  have : IsScalarTower κ hNonneg2 (IsLocalRing.ResidueField W) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let HasThetaTransport := W.comap (algebraMap k L)
  let r : HasThetaTransport →+* W := (algebraMap k L).restrict HasThetaTransport W fun _ h => h
  let θ : HasThetaTransport →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp r
  have hConstantsInRange : ∀ c : κ, algebraMap κ (IsLocalRing.ResidueField W) c ∈ θ.range := by
    intro c
    have hc : algebraMap κ hNonneg2 c ∈ hRhoPositive '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [hcon]; exact ⟨c, rfl⟩
    obtain ⟨v, ⟨a, ha⟩, hWitness⟩ := hc
    have hka : algebraMap k L (algebraMap F k a) = algebraMap K L v := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K L, ha]
    refine ⟨⟨algebraMap F k a, ?_⟩, ?_⟩
    · show algebraMap k L (algebraMap F k a) ∈ W
      rw [hka]; exact hWV _ v.2
    · show IsLocalRing.residue W _ = ψ (algebraMap κ hNonneg2 c)
      rw [← hWitness, hψ]; congr 1; exact Subtype.ext hka
  have hInv18 : ∀ x ∈ θ.range, x⁻¹ ∈ θ.range := by
    rintro _ ⟨a, rfl⟩
    by_cases h : θ a = 0
    · rw [h, inv_zero]; exact zero_mem _
    have hu : IsUnit (r a) := by
      by_contra hn; exact h ((hZeroCriterion _).2 hn)
    have hinv := ValuationExtensionExists.inv_mem_of_isUnit W _ hu
    have ha0 : (a : k) ≠ 0 := fun h0 => h (by rw [show a = 0 from Subtype.ext h0, map_zero])
    refine ⟨⟨(a : k)⁻¹, ?_⟩, ?_⟩
    · show algebraMap k L (a : k)⁻¹ ∈ W
      rw [map_inv₀]; exact hinv
    · apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      convert map_one θ
      exact Subtype.ext (inv_mul_cancel₀ ha0)
  let residueSubalgebra : Subalgebra κ (IsLocalRing.ResidueField W) :=
    { θ.range.toSubsemiring with algebraMap_mem' := hConstantsInRange }
  let residueField2 : IntermediateField κ (IsLocalRing.ResidueField W) := residueSubalgebra.toIntermediateField hInv18
  let τ : HasThetaTransport →+* residueField2 := θ.codRestrict residueField2 fun a => ⟨a, rfl⟩
  have hτ : Function.Surjective τ := by
    rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
  have : IsAlgClosed residueField2 := ValuationExtensionExists.isAlgClosed_of_surjective_residue HasThetaTransport τ hτ
  let O := V.comap (algebraMap F K)
  let jScaled : O →+* V := (algebraMap F K).restrict O V fun _ h => h
  have hSigma : ∀ o : O, hRhoPositive (jScaled o) ∈ (algebraMap κ hNonneg2).range := fun o => by
    have : hRhoPositive (jScaled o) ∈ ((algebraMap κ hNonneg2).range : Set hNonneg2) := by
      rw [← hcon]; exact ⟨jScaled o, ⟨o, rfl⟩, rfl⟩
    exact this
  let castEquiv : κ ≃+* (algebraMap κ hNonneg2).range := RingEquiv.ofBijective (algebraMap κ hNonneg2).rangeRestrict
    ⟨fun x y h => (algebraMap κ hNonneg2).injective (congrArg Subtype.val h),
      (algebraMap κ hNonneg2).rangeRestrict_surjective⟩
  let σ : O →+* κ := castEquiv.symm.toRingHom.comp ((hRhoPositive.comp jScaled).codRestrict _ hSigma)
  have hσ : ∀ o, algebraMap κ hNonneg2 (σ o) = hRhoPositive (jScaled o) := fun o =>
    congrArg Subtype.val (castEquiv.apply_symm_apply ⟨hRhoPositive (jScaled o), hSigma o⟩)
  have hγ : ∀ x ∈ O, algebraMap F L x ∈ W := fun x hx => by
    rw [IsScalarTower.algebraMap_apply F K L]; exact hWV _ hx
  let γ : O →+* W := (algebraMap F L).restrict O W hγ
  have hEntryEq2 : (algebraMap κ (IsLocalRing.ResidueField W)).comp σ =
      (IsLocalRing.residue W).comp γ := by
    ext o
    show ψ (algebraMap κ hNonneg2 (σ o)) = _
    rw [hσ, hψ]
    exact congrArg (IsLocalRing.residue W)
      (Subtype.ext (IsScalarTower.algebraMap_apply F K L _).symm)
  have halg : ∀ a : HasThetaTransport, IsAlgebraic κ (θ a) := by
    intro a
    have ha : IsAlgebraic F (algebraMap k L a) :=
      (Algebra.IsAlgebraic.isAlgebraic (a : k)).algHom (IsScalarTower.toAlgHom F k L)
    obtain ⟨p, hpW, ⟨i, hi⟩, hp⟩ := ValuationExtensionExists.exists_normalized_integral_poly W _ ha
    have hPlace6 : ∀ j, p.coeff j ∈ O := fun j => (hV _).2 ((hScale3 _).1 (hpW j))
    obtain ⟨P, hP⟩ := (Polynomial.mem_lifts (f := O.subtype) p).1
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨p.coeff j, hPlace6 j⟩, rfl⟩)
    have hPc : ∀ j, ((P.coeff j : O) : F) = p.coeff j := fun j => by
      rw [← hP, Polynomial.coeff_map]; rfl
    have hVal2 : W.subtype (Polynomial.eval₂ γ (r a) P) = 0 := by
      rw [Polynomial.hom_eval₂]
      have hsub : W.subtype.comp γ = (algebraMap F L).comp O.subtype := rfl
      rw [hsub, ← Polynomial.eval₂_map, hP]
      show Polynomial.eval₂ (algebraMap F L) (algebraMap k L a) p = 0
      rw [← Polynomial.aeval_def]; exact hp
    refine ⟨P.map σ, fun h0 => ?_, ?_⟩
    · have hc : σ (P.coeff i) = 0 := by rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero]
      have hu : IsUnit (γ (P.coeff i)) := by
        rw [ValuationSubring.valuation_eq_one_iff]
        show W.valuation (algebraMap F L (P.coeff i : F)) = 1
        rw [hPc]; exact hi
      have := congrArg (algebraMap κ (IsLocalRing.ResidueField W)) hc
      rw [map_zero, ← RingHom.comp_apply, hEntryEq2, RingHom.comp_apply, hZeroCriterion] at this
      exact this hu
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hEntryEq2]
      show Polynomial.eval₂ ((IsLocalRing.residue W).comp γ) (IsLocalRing.residue W (r a)) P = 0
      rw [← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ γ (r a) P = 0 := by
        apply Subtype.val_injective
        show W.subtype _ = 0
        exact hVal2
      rw [h0, map_zero]
  have hResidueAlgebraic : Algebra.IsAlgebraic κ residueField2 := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hτ x
    rw [IntermediateField.isAlgebraic_iff]
    exact halg a
  let K' : IntermediateField residueField2 (IsLocalRing.ResidueField W) :=
    IntermediateField.adjoin residueField2 (Set.range ψ)
  have hPsiMem7 : ∀ z, ψ z ∈ K' := fun z => IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩
  letI : Algebra hNonneg2 K' := (ψ.codRestrict K' hPsiMem7).toAlgebra
  have : IsScalarTower κ hNonneg2 K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ residueField2 K' := inferInstance
  have hAdjoinTop15 : IntermediateField.adjoin residueField2 (Set.range (algebraMap hNonneg2 K')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hSqrtNonneg2 : Transcendental κ (hRhoPositive φ) := (hGen10.2 (hRhoPositive φ) hφ).1
  obtain ⟨hExtensionTrans, hExtensionDegree⟩ := (hEF κ hNonneg2 residueField2 K' hFunctionFieldBase hResidueAlgebraic hAdjoinTop15).2.2 (hRhoPositive φ) hSqrtNonneg2
  have hTransAux : Transcendental residueField2 (ψ (hRhoPositive φ)) :=
    (transcendental_algebraMap_iff (R := residueField2) (S := K') (A := IsLocalRing.ResidueField W)
      Subtype.val_injective).2 hExtensionTrans
  have hxy : IsLocalRing.residue W (ι φ) = ψ (hRhoPositive φ) := (hψ φ).symm
  have hsub : IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap k L).range} ⊆
      (algebraMap residueField2 (IsLocalRing.ResidueField W)).range := by
    rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
    refine ⟨τ ⟨a, show algebraMap k L a ∈ W from ha ▸ f.2⟩, ?_⟩
    show θ _ = _
    exact congrArg (IsLocalRing.residue W) (Subtype.ext ha)
  have hFiniteOverAdjoin : FiniteDimensional (IntermediateField.adjoin k {(ι φ).1}) L := by
    have : 0 < Module.finrank (IntermediateField.adjoin k {(ι φ).1}) L := by
      have := hPhiNonvanish.2.1
      show 0 < Module.finrank (IntermediateField.adjoin k {algebraMap K L φ.1}) L
      rw [hxDegree]; exact Module.finrank_pos
    exact Module.finite_of_finrank_pos this
  obtain ⟨hDBounded, hDegreeAux12⟩ := (hDL k L residueField2 (IsLocalRing.ResidueField W) W (IsLocalRing.residue W)
    (ι φ) IsLocalRing.residue_surjective hsub (hxy ▸ hTransAux)).2 hFiniteOverAdjoin
  rw [hxy] at hDBounded hDegreeAux12
  let y' : K' := algebraMap hNonneg2 K' (hRhoPositive φ)
  have hLeK3 : IntermediateField.adjoin residueField2 {ψ (hRhoPositive φ)} ≤ K' :=
    IntermediateField.adjoin_simple_le_iff.2 (hPsiMem7 _)
  have hrel : (IntermediateField.adjoin residueField2 {ψ (hRhoPositive φ)}).relfinrank K' =
      Module.finrank (IntermediateField.adjoin residueField2 {y'}) K' := by
    have h1 := IntermediateField.relfinrank_map_map (IntermediateField.adjoin residueField2 {y'}) ⊤ K'.val
    rw [← IntermediateField.relfinrank_top_right, ← h1]
    congr 1
    · exact (IntermediateField.lift_adjoin_simple residueField2 K' y').symm
    · exact (IntermediateField.lift_top residueField2 K').symm
  have hmul := IntermediateField.relfinrank_mul_finrank_top hLeK3
  rw [hrel, hExtensionDegree, hDegEq22] at hmul
  have hN : 0 < Module.finrank (IntermediateField.adjoin F {φ.1}) K := by
    have := hPhiNonvanish.2.1; exact Module.finrank_pos
  have hpos : 0 < Module.finrank (IntermediateField.adjoin residueField2 {ψ (hRhoPositive φ)})
      (IsLocalRing.ResidueField W) := Module.finrank_pos
  have hMapLe : Module.finrank (IntermediateField.adjoin residueField2 {ψ (hRhoPositive φ)})
      (IsLocalRing.ResidueField W) ≤ Module.finrank (IntermediateField.adjoin F {φ.1}) K :=
    hDegreeAux12.trans_eq hxDegree
  have hm : Module.finrank K' (IsLocalRing.ResidueField W) = 1 := by
    rcases Nat.lt_trichotomy (Module.finrank K' (IsLocalRing.ResidueField W)) 1 with h | h | h
    · have h0 : Module.finrank K' (IsLocalRing.ResidueField W) = 0 := by omega
      rw [h0, mul_zero] at hmul; omega
    · exact h
    · nlinarith
  have hKPrimeTop : K' = ⊤ := top_le_iff.1 (IntermediateField.relfinrank_eq_one_iff.1
    (by rw [IntermediateField.relfinrank_top_right]; exact hm))
  rw [hm, mul_one] at hmul
  have hResidueGenus : HasRiemannRochGenus residueField2 (IsLocalRing.ResidueField W) g :=
    hELe6 κ hNonneg2 residueField2 (IsLocalRing.ResidueField W) hFunctionFieldBase hResidueAlgebraic hKPrimeTop g hGen10
  have hAdjBound : IntermediateField.adjoin residueField2
      (IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap K L).range}) = ⊤ := by
    rw [eq_top_iff, ← hKPrimeTop]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := hRhoPos z
    exact IntermediateField.subset_adjoin _ _ ⟨ι v, ⟨v.1, rfl⟩, (hψ v).symm⟩
  refine ⟨residueField2, IsLocalRing.ResidueField W, inferInstance, inferInstance, inferInstance,
    inferInstance, W, IsLocalRing.residue W, τ, ι φ, IsLocalRing.residue_surjective, hτ,
    fun a => rfl, hScale3, hResidueGenus, ⟨φ.1, rfl⟩, hxy ▸ hTransAux, ?_, hAdjBound⟩
  rw [hxy, ← hmul]
  exact hxDegree.symm

end ArithmeticCore.SmoothCurveData
