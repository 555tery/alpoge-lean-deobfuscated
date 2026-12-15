/- Reading edition
Normalizes projective coordinates and appends a parameter to obtain either a height bound
or a complex point transferring homogeneous relations and failing the search condition.
-/

import P.Arithmetic.P.ProjectiveHeightReductionCriteria
import P.Arithmetic.C.CountableFieldEmbeddings
import P.Arithmetic.W.WeightedHomogeneousSpecialization
import P.Arithmetic.I.ImportedHeightTransferBasics

noncomputable section

namespace ArithmeticCore.ProjectiveHeights2

open MvPolynomial NumberField Module V.SchemeSetting2 V.Vojta HeightTransfer2 Hyperbolic2 Brody2

namespace LogarithmicHyperbolicReduction

variable {M : ℕ} (b : Fin (M + 1))

def liftIndex3 : Option (Fin (M + 1)) → Fin (M + 2) :=
  fun o => o.elim (Fin.last (M + 1)) fun i => (Equiv.swap 0 b i).castSucc

def lift {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) : Fin (M + 2) → R :=
  Fin.snoc (α := fun _ => R) (fun j => y (Equiv.swap 0 b j) / y b) θ

variable {b}

theorem lift_last {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) : lift b y θ (Fin.last (M + 1)) = θ := by
  simp [lift]

theorem lift_comp_box_coord {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) :
    lift b y θ ∘ liftIndex3 b = fun o => o.elim θ ((y b)⁻¹ • y) := by
  funext o
  cases o <;> simp [lift, liftIndex3, div_eq_inv_mul]

theorem lift_zero_eq_one {R : Type} [Field R] {y : Fin (M + 1) → R} (θ : R) (hb : y b ≠ 0) : lift b y θ 0 = 1 := by
  change lift b y θ (Fin.castSucc 0) = 1
  simp [lift, hb]

theorem log_height_le_lift {F : Type} [Field F] [NumberField F] {y : Fin (M + 1) → F} (θ : F)
    (hb : y b ≠ 0) : Height.logHeight y ≤ Height.logHeight (lift b y θ) := by
  rw [← Height.logHeight_smul_eq_logHeight y (inv_ne_zero hb)]
  have : (y b)⁻¹ • y = lift b y θ ∘ fun i => (Equiv.swap 0 b i).castSucc :=
    funext fun i => by simp [lift, div_eq_inv_mul]
  rw [this]
  exact Height.logHeight_comp_le _ _

theorem map_aeval_int17 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (f : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval f P) = aeval (fun i => φ (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

end LogarithmicHyperbolicReduction

theorem exists_int_polynomial_clear_denominators3 {σ : Type} (Q : MvPolynomial σ ℚ) :
    ∃ (P : MvPolynomial σ ℤ) (c : ℤ), c ≠ 0 ∧ map (algebraMap ℤ ℚ) P = Q * C (algebraMap ℤ ℚ c) := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := σ) (R := ℤ) (S := ℚ)
  obtain ⟨⟨P, s⟩, hP⟩ := IsLocalization.surj (Submonoid.map (C (σ := σ)) (nonZeroDivisors ℤ)) Q
  obtain ⟨c, hc, hcs⟩ := Submonoid.mem_map.mp s.2
  refine ⟨P, c, mem_nonZeroDivisors_iff_ne_zero.mp hc, ?_⟩
  rw [MvPolynomial.algebraMap_def] at hP
  rw [← hP, ← hcs, map_C]

theorem exists_rat_polynomial_over_adjoin {M : ℕ} {α : ℂ} (hα : IsIntegral ℚ α)
    (f : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {α})) :
    ∃ Q : MvPolynomial (Option (Fin (M + 1))) ℚ,
      aeval (fun o : Option (Fin (M + 1)) => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ α)) X) Q = f := by
  let Φ : MvPolynomial (Option (Fin (M + 1))) ℚ →ₐ[ℚ] MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {α}) :=
    aeval fun o => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ α)) X
  suffices f ∈ Φ.range from (AlgHom.mem_range Φ).mp this
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨p, -, hp⟩ := (IntermediateField.adjoin.powerBasis hα).exists_eq_aeval c
    rw [IntermediateField.adjoin.powerBasis_gen] at hp
    refine ⟨Polynomial.aeval (X none) p, ?_⟩
    have hX : Φ (X none) = algebraMap _ _ (IntermediateField.AdjoinSimple.gen ℚ α) := by simp [Φ, algebraMap_eq]
    show Φ (Polynomial.aeval (X none) p) = C c
    rw [← Polynomial.aeval_algHom_apply Φ, hX, Polynomial.aeval_algebraMap_apply, algebraMap_eq, hp]
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp => exact Subalgebra.mul_mem _ hp ⟨X (some i), by simp [Φ]⟩

open LogarithmicHyperbolicReduction in
theorem height_bound_or_complex_witness (hEstimates : SearchHeights2.GeneralCaseTransfer) {G : ℕ → ℕ} (hPBound2 : finiteFamilyBounds G) {g M : ℕ}
    {E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)} (hMg : M ≤ g) (hE : ∀ P ∈ E, ∃ a, IsForm2 g a P)
    {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) {θ : F} (hθ : Exceptional2 g ![θ])
    {y : Fin (M + 1) → F} (hy : y ∈ zerosAt2 θ E) :
    Height.logHeight y ≤ G (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k) (η : Fin (M + 1) → ℂ) (b : Fin (M + 1)),
        σ θ ∈ k ∧ η b = 1 ∧ η ∈ zerosAt2 (σ θ) E ∧
        (∀ a (f : MvPolynomial (Fin (M + 1)) k), f.IsHomogeneous a → aeval η f = 0 → aeval (σ ∘ y) f = 0) ∧
        ¬ SearchHeights2.ImportedGeneralCase (IntermediateField.adjoin k (Set.range η)) := by
  obtain ⟨hy0, hP3⟩ := hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
  rcases hPBound2 (g + 1) (M + 1) (by omega) F (lift b y θ) (lift_zero_eq_one θ hb) with hle | ⟨V, -, -, homogeneous_eq_span_variable_pow, hClosed4, hgen⟩
  · left
    refine ((log_height_le_lift θ hb).trans hle).trans_eq ?_
    rw [Nat.add_right_comm]
  right
  have hVanish27 : ∀ P ∈ E, aeval V.x (rename (liftIndex3 b) P) = 0 := by
    intro P hP
    obtain ⟨a, ha⟩ := hE P hP
    refine hClosed4 _ (bounded_mono141 (Nat.le_succ g) (bounded_rename34 ha.2 _)) ?_
    rw [aeval_rename, lift_comp_box_coord]
    change value2 θ ((y b)⁻¹ • y) P = 0
    rw [eval_homogeneous_lift ha.1, hP3 P hP, mul_zero]
  obtain ⟨H, hHNonneg, hErrorBound, hHRelation⟩ := hθ
  have hHeightBound2 : aeval (fun _ : Fin 1 => V.x (Fin.last (M + 1))) H = 0 := by
    have h1 := hClosed4 (rename (fun _ => Fin.last (M + 1)) H) (bounded_mono141 (Nat.le_succ g) (bounded_rename34 hErrorBound _)) (by
      rw [aeval_rename]
      refine (congrArg (fun f => aeval f H) (funext fun i => ?_)).trans hHRelation
      fin_cases i
      simp [lift_last])
    rwa [aeval_rename] at h1
  have hAlg11 : IsAlgebraic ℤ (V.x (Fin.last (M + 1))) := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Fin 1 => V.x (Fin.last (M + 1)) :=
      algebraicIndependent_unique_type_iff.mpr h
    exact hHNonneg (algebraicIndependent_iff_injective_aeval.mp hind (hHeightBound2.trans (map_zero _).symm))
  have hInt8 : IsIntegral ℚ (V.x (Fin.last (M + 1))) :=
    isAlgebraic_iff_isIntegral.mp (hAlg11.extendScalars (algebraMap ℤ ℚ).injective_int)
  obtain ⟨c, hc, hcAux⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (minpoly ℚ (V.x (Fin.last (M + 1))))
  have hqt := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ)
    (minpoly ℚ (V.x (Fin.last (M + 1)))) (minpoly.aeval ℚ (V.x (Fin.last (M + 1))))
  have hThetaBound3 : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (minpoly ℚ (V.x (Fin.last (M + 1))))) = 0 := by
    have h1 := homogeneous_eq_span_variable_pow (Polynomial.aeval (X (Fin.last (M + 1)) : MvPolynomial (Fin (M + 2)) ℤ)
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (V.x (Fin.last (M + 1))))))
      (by rw [← Polynomial.aeval_algHom_apply, aeval_X]; exact hqt)
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, lift_last] at h1
  have hw : Polynomial.aeval (σ θ) (minpoly ℚ (V.x (Fin.last (M + 1)))) = 0 := by
    have h2 := Polynomial.aeval_algHom_apply σ.toIntAlgHom θ
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (V.x (Fin.last (M + 1)))))
    rw [hThetaBound3, map_zero] at h2
    change Polynomial.aeval (σ θ) _ = 0 at h2
    rw [← Polynomial.aeval_map_algebraMap ℚ, hcAux, map_zsmul] at h2
    exact (smul_eq_zero.mp h2).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  obtain ⟨φ, hφ⟩ := exists_embedding_mapping_to_root V.basis hInt8 hw
  let η : Fin (M + 1) → ℂ := fun i => φ (V.x (liftIndex3 b (some i)))
  have hCoeffEq32 : η b = 1 := by simp [η, liftIndex3, V.one]
  have hPhiEval7 : ∀ P, φ (aeval V.x (rename (liftIndex3 b) P)) = value2 (σ θ) η P := by
    intro P
    rw [aeval_rename, map_aeval_int17, value2]
    refine congrArg (fun f => aeval f P) (funext fun o => ?_)
    cases o
    · exact hφ
    · rfl
  have hint : IsIntegral ℚ (σ θ) := (Algebra.IsIntegral.isIntegral θ).map σ.toRatAlgHom
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {σ θ}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {σ θ}) := ⟨⟩
  refine ⟨IntermediateField.adjoin ℚ {σ θ}, inferInstance, η, b, IntermediateField.mem_adjoin_simple_self ℚ (σ θ),
    hCoeffEq32, ⟨fun h0 => one_ne_zero (hCoeffEq32.symm.trans (congrFun h0 b)), fun P hP => ?_⟩, ?_, ?_⟩
  · rw [← hPhiEval7, hVanish27 P hP, map_zero]
  ·
    intro a f hf hEtaSpec6
    obtain ⟨Qq, hQq⟩ := exists_rat_polynomial_over_adjoin hint f
    obtain ⟨Q, c, hc, hQ⟩ := exists_int_polynomial_clear_denominators3 Qq
    have hVal2 : ∀ x : Fin (M + 1) → ℂ, value2 (σ θ) x Q = aeval x f * c := by
      intro x
      rw [show value2 (σ θ) x Q = value2 (algebraMap _ ℂ (IntermediateField.AdjoinSimple.gen ℚ (σ θ))) x Q from rfl,
        ← aeval_specialize_parameter (IntermediateField.AdjoinSimple.gen ℚ (σ θ)) Q x, specializeNone,
        ← MvPolynomial.aeval_map_algebraMap ℚ
          (fun o : Option (Fin (M + 1)) => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ (σ θ))) X) Q,
        hQ, map_mul, hQq, map_mul]
      simp
    have h1 : aeval V.x (rename (liftIndex3 b) Q) = 0 := by
      rw [← map_eq_zero φ, hPhiEval7, hVal2, hEtaSpec6, zero_mul]
    have h2 := homogeneous_eq_span_variable_pow _ h1
    rw [aeval_rename, lift_comp_box_coord] at h2
    have h3 := congrArg σ h2
    rw [map_aeval_int17, map_zero] at h3
    have h4 : value2 (σ θ) (σ (y b)⁻¹ • (σ ∘ y)) Q = 0 := by
      rw [value2]
      refine (congrArg (fun f => aeval f Q) (funext fun o => ?_)).trans h3
      cases o <;> simp
    have e : σ (y b)⁻¹ • (⇑σ ∘ y) = fun i => σ (y b)⁻¹ ^ (1 : Fin (M + 1) → ℕ) i * (σ ∘ y) i :=
      funext fun i => by simp
    rw [hVal2, e, aeval_weighted_scale hf] at h4
    rcases mul_eq_zero.mp h4 with h | h
    · exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ((map_ne_zero σ).mpr (inv_ne_zero hb)))
    · exact absurd h (Int.cast_ne_zero.mpr hc)
  · intro hRepr2
    have hrange : Set.range (fun j => φ (V.x j)) = insert (σ θ) (Set.range η) := by
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        induction j using Fin.lastCases with
        | last => exact Or.inl hφ
        | cast i =>
          refine Or.inr ⟨Equiv.swap 0 b i, ?_⟩
          simp [η, liftIndex3]
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨_, hφ⟩
        · exact ⟨_, rfl⟩
    have hL : (IntermediateField.adjoin (IntermediateField.adjoin ℚ {σ θ}) (Set.range η)).restrictScalars ℚ =
        φ.toRatAlgHom.fieldRange := by
      rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union, ← hrange,
        show Set.range (fun j => φ (V.x j)) = φ.toRatAlgHom '' Set.range V.x from Set.range_comp _ _,
        ← IntermediateField.adjoin_map, V.top]
      apply SetLike.coe_injective
      rw [IntermediateField.coe_map, AlgHom.coe_fieldRange]
      simp
    let e : V.K ≃+* (IntermediateField.adjoin (IntermediateField.adjoin ℚ {σ θ}) (Set.range η)).restrictScalars ℚ :=
      ((AlgHom.equivFieldRange φ.toRatAlgHom).trans (IntermediateField.equivOfEq hL.symm)).toRingEquiv
    exact hgen (hEstimates.2 _ _ e.symm hRepr2)

end ArithmeticCore.ProjectiveHeights2
