/- Reading edition
Builds block diagonal period matrices and products of lattice sections, decomposes lattice
quotients into factors and derives conditional bounds for rational and fixed geometric
torsion.
-/

import P.ExplicitBounds.T.ThetaLatticeTranslationsAndAnalyticity
import P.AdditionalResults.T.ThetaSystemsAndHeightInduction

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I →
    Matrix (Fin g) (Fin g) ℂ}

def blockPeriodMatrix (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ :=
  (blockDiagonal Ω).submatrix ε ε

def blockComponent {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
private theorem dotProduct_eq_sum_blocks3 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

private theorem blockDiagonal_mulVec_block {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R)
    (x : Fin h →
    R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k =>
      x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
private theorem exists_vector_with_given_blocks {R : Type} (x : I → (Fin g → R) × (Fin g → R)) :
    ∃ a, ∀ i, blockComponent ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [blockComponent]⟩

omit [Fintype I] [DecidableEq I] in
private theorem mem_integral_lattice_iff_blocks (a : RationalCoordinatePair (Fin h)) :
    a ∈ integerLattice2 (Fin h) ↔ ∀ i, blockComponent ε i a ∈ integerLattice2 (Fin g) := by
  simp only [integerLattice2, blockComponent, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ,
    forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem block_period_matrix_is_siegel (hPeriod12 : ∀ i, IsPeriodMatrix (Ω i)) :
    IsPeriodMatrix (blockPeriodMatrix ε Ω) := by
  have hs : (blockPeriodMatrix ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (hPeriod12 i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by
    simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (blockPeriodMatrix ε Ω).map Complex.im = (blockDiagonal fun i =>
    (Ω i).map Complex.im).submatrix ε ε := by
    rw [blockPeriodMatrix, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, dotProduct_eq_sum_blocks3 ε]
  simp only [blockDiagonal_mulVec_block]
  refine Finset.sum_pos' (fun i _ => (hPeriod12 i).2.posSemidef.dotProduct_mulVec_nonneg fun k =>
    x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (hPeriod12 _).2.dotProduct_mulVec_pos (x := fun k =>
      x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem rat_symp_eq_sum_blocks (a b : RationalCoordinatePair (Fin h)) :
    rationalSymplecticPairing a b = ∑ i, rationalSymplecticPairing (blockComponent ε i a) (blockComponent ε i b) := by
  simp only [rationalSymplecticPairing, dotProduct_eq_sum_blocks3 ε a.1, dotProduct_eq_sum_blocks3 ε a.2,
    Finset.sum_sub_distrib, blockComponent]

omit [DecidableEq I] in
private theorem symp_eq_sum_blocks (a b : RealCoordinatePair (Fin h)) :
    symplecticPairing3 a b = ∑ i, symplecticPairing3 (blockComponent ε i a) (blockComponent ε i b) := by
  simp only [symplecticPairing3, dotProduct_eq_sum_blocks3 ε a.1, dotProduct_eq_sum_blocks3 ε a.2,
    Finset.sum_sub_distrib, blockComponent]

omit [DecidableEq I] in
private theorem phase_sum_eq_prod (t : I → ℂ) : expPiI (∑ i, t i) = ∏ i, expPiI (t i) := by
  simp only [expPiI, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem exists_quotient_block_equiv :
    ∃ Q : RationalCoordinatePair (Fin h) ⧸ integerLattice2 (Fin h) ≃+ (I →
    RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g)),
    ∀ (a : RationalCoordinatePair (Fin h)) i, Q a i = (blockComponent ε i a : RationalCoordinatePair (Fin g)) := by
  let φ : RationalCoordinatePair (Fin h) →+ (I → RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (blockComponent ε i a : RationalCoordinatePair (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := exists_vector_with_given_blocks ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : integerLattice2 (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [mem_integral_lattice_iff_blocks ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem periodicThetaForm_prod_blockComponents {F : I → RealCoordinatePair (Fin g) → ℂ} (hF : ∀ i,
    IsPeriodicThetaForm (Ω i) (integerLattice2 _) q (F i)) :
    IsPeriodicThetaForm (blockPeriodMatrix ε Ω) (integerLattice2 _) q fun x => ∏ i, F i (blockComponent ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : RealCoordinatePair (Fin h)) (i : I) :
      (fun k => periodMap (blockPeriodMatrix ε Ω) a (ε.symm (k, i))) = periodMap (Ω i)
        (blockComponent ε i a) :=
    congrArg (· + complexifyVector (blockComponent ε i a).2) (blockDiagonal_mulVec_block ε Ω
      (complexifyVector a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, dotProduct_eq_sum_blocks3 ε (complexifyVector a.1), Finset.mul_sum, phase_sum_eq_prod,
      Finset.prod_mul_distrib]
    rfl
  · simp only [twisted_translate, symp_eq_sum_blocks ε, Complex.ofReal_sum, Finset.mul_sum,
      phase_sum_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((mem_integral_lattice_iff_blocks ε l).1 hl i))
      (blockComponent ε i a)

omit [DecidableEq I] in
theorem prod_block_functions_ne_zero {F : I → RealCoordinatePair (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : RealCoordinatePair (Fin h) => ∏ i, F i (blockComponent ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := exists_vector_with_given_blocks ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

def IsUniformTorsionBound (g d t : ℕ) : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K), Module.finrank ℚ K ≤ d →
  dimension6 A ≤ g → {P : Points4 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : GeometricPoints2 A | IsOfFinAddOrder P ∧ ∀ s : absoluteFixingGroup2 K, s • P = P}.encard ≤ t

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem encard_le_of_smul_mapsTo (X : GaloisThetaSystem g k Γ) (c₀ : c ≠ 0)
    {S T : Set (RationalCoordinatePair (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have stageSpace : ∀ y : RationalCoordinatePair (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : BoundedCoordinatePair (Fin g) (c * k),
    y = (k • boundedToRationalPair b : RationalCoordinatePair (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ :=
      mem_lattice_iff_int_pair.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) :=
      ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (mem_lattice_iff_int_pair.2 ⟨(fun i => l.1 i / (c * k : ℕ),
      fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (RationalCoordinatePair (Fin g) ⧸ X.lattice) × BoundedCoordinatePair (Fin g) (c * k)) :
    RationalCoordinatePair (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • boundedToRationalPair x.2 : RationalCoordinatePair (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy =>
    ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := stageSpace (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y,
        rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

def dimensionReductionStep (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1),
    x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem snd_le_iterate_snd (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) :
    x.2 ≤ ((dimensionReductionStep c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (dimensionReductionStep c B G x))

private theorem computable_iterated_class_bound {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((dimensionReductionStep c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := BasicComputability.computable_fst .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) :=
    hc.comp (BasicComputability.computable_nat_add4 .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) :=
    hB.comp (BasicComputability.computable_nat_add4 .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 :=
    BasicComputability.computable_nat_pow4 (BasicComputability.computable_nat_mul4 a k) .fst
  BasicComputability.computable_snd (BasicComputability.computable_variable_iterate2 (h := dimensionReductionStep c B)
    ((BasicComputability.computable_nat_mul4 (BasicComputability.computable_nat_mul4 k k) a).pair
      (BasicComputability.computable_nat_mul4 (BasicComputability.computable_snd .snd)
      (BasicComputability.computable_nat_add4 (BasicComputability.computable_nat_add4 b
      (BasicComputability.computable_nat_mul4 p p)) (.const 1)))) .succ (.const _))

theorem encard_le_iterate_step (restrict : ReducesDimension) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : GaloisThetaSystem g k ⊤), g + k ≤ t → X.fixedPoints2.encard ≤ B t ∨
      ∃ p, X.IsAdmissibleProjector p (c t) ∧ ∀ y ∈ X.fixedPoints2, ∃ a, c t • y = (p a : RationalCoordinatePair (Fin g)))
    (G j a : ℕ) (X : GaloisThetaSystem g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.fixedPoints2.encard ≤ ((dimensionReductionStep c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (snd_le_iterate_snd c B G j
        (dimensionReductionStep c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (dimensionReductionStep c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((encard_le_of_smul_mapsTo X (c₀ (G + k)) (T := {y ∈ X.fixedPoints2 | ∃ a,
      y = (p a : RationalCoordinatePair (Fin g))})
      fun y hy => ⟨fun σ => by
        rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.fixedPoints2.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

theorem encard_rationalTorsion_le_fixedTorsion {K : AlgebraicIntermediateField2} (A : AbelianVariety5 K) :
    {P : Points4 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : GeometricPoints2 A | IsOfFinAddOrder P ∧ ∀ s : absoluteFixingGroup2 K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := Points4.mapPoints A (algebraMap K AlgebraicClosureRat) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s =>
      Points4.ext ?_⟩) fun P _ Q _ e => Points4.ext ?_
  · change specMap4 (s.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) ≫ specMap4 (algebraMap K AlgebraicClosureRat) ≫ P.toSchemeHom =
      specMap4 (algebraMap K AlgebraicClosureRat) ≫ P.toSchemeHom
    rw [← Category.assoc, specMap4, specMap4, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      fixing_aut_comp_algebra_map]
  · have : Flat (specMap4 (algebraMap K AlgebraicClosureRat)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (specMap4 (algebraMap K AlgebraicClosureRat)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (specMap4 (algebraMap K AlgebraicClosureRat))
    exact (cancel_epi (specMap4 (algebraMap K AlgebraicClosureRat))).1 (congrArg Points4.toSchemeHom e)

theorem exists_uniform_torsion_bound (start : HasComputableTorsionCover) (induced : FullGroupFixedClassReduction) (zero : HasComputableSeparationBound)
    (restrict : ReducesDimension) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : GaloisThetaSystem g k ⊤), g + k ≤ t → X.VanishingOnFixedImpliesZero2 (r t) → X.fixedPoints2.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d,
      IsUniformTorsionBound g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : GaloisThetaSystem g 1 ⊤), g ≤ G → X.fixedPoints2.encard ≤ T G := by
    refine ⟨_, fun hc => computable_iterated_class_bound (c := fun t => (H (t + r t)).factorial)
      (BasicComputability.computable_factorial2 (hH.comp (BasicComputability.computable_nat_add4 .id hc.1)))
        hc.2, fun G g X hg => ?_⟩
    refine le_trans (by
      simp) (encard_le_iterate_step restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by
      omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (BasicComputability.computable_nat_mul4 (BasicComputability.computable_nat_mul4 (.const 8) .fst)
      (hD.comp (BasicComputability.computable_nat_add4 .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(encard_rationalTorsion_le_fixedTorsion A).trans k, k⟩

end Reduction24

end
