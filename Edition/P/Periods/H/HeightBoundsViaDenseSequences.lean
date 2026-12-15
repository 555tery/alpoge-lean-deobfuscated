/- Reading edition
Constructs small-height polynomial equations for points that are dense in a parametrized
family and establishes iterated degree bounds. Combines these estimates with a height gap
to bound the product r·η explicitly.
-/

import P.ExplicitBounds.C.ComplexFieldAutomorphismExtensions
import P.Periods.C.ConjugateThetaSectionsAndTraces
import P.AdditionalResults.T.TorsionDensityAndMatrixDescent
import P.Periods.G.GaloisRepresentationOnThetaSections
import P.Periods.E.ExplicitArithmeticAndThetaBoundFunctions
import P.Periods.H.HeightBoundsForThetaRelations

namespace Reduction24

open MvPolynomial Height BoxCounting IteratedDegreeBounds

section
variable {A M ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] {p : A → ι → ℂ} {t : M →
    A} {x : M → ι → ℚ}
  {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem commonNonvanishing_comp (common : HasSimultaneousNonvanishing p) {κ : Type} (φ : κ → ι) :
    HasSimultaneousNonvanishing fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
theorem exists_small_height_equation [Finite ι] [Nonempty σ] (common : HasSimultaneousNonvanishing p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a,
      eval (p a ∘ φ) Q = 0)
    (hMatches : ∀ m, RepresentsPoint3 (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a,
      eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → ℚ, (∀ a, eval (p a) (map (algebraMap ℚ ℂ) (equation2 f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map (algebraMap ℚ ℂ) (pderiv b (equation2 f b v))) ≠ 0) ∧
        (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D * ((Fintype.card σ + 1) ^ D + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, hQZero2, hQ, hWitness⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ :=
    exists_relation_pderiv_none_ne_zero (commonNonvanishing_comp common φ) (Classical.arbitrary σ) free _ Q hQZero2
    hQ hWitness
  obtain ⟨v, v1, v2, v3, hInitialBound4⟩ :=
    exists_small_height_relation (algebraMap ℚ ℂ) (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (hMatches m).imp fun c hc =>
      ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [equation2, φ] using dense (equation2 f b ρ) (genericPoly_isHomogeneous b ρ)
        (fun m => by simpa [equation2, φ] using hρ m) a) hR hw hs
  have e : map (algebraMap ℚ ℂ) (equation2 f b v) = rename φ (∑ m, C (algebraMap ℚ ℂ (v m)) * ∏ j,
    X (m j)) := by
    simp only [equation2, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using hInitialBound4⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, eval_pderiv_rename_elim hb]
    exact v2

theorem iteratedDegreeBounds_of_dense (common : HasSimultaneousNonvanishing p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (hMatches : ∀ m, RepresentsPoint3 (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι ℚ} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map (algebraMap ℚ ℂ) (E b)) ≠ 0) (r : ℕ) :
    IteratedDegreeBounds.HasDenseRange r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ ℚ) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
      (∀ u ∈ (· ∘ f) '' {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0}, eval u Q = 0) →
        Q = 0 := by
    intro Q j hj hQ hz
    by_contra hQZero2
    let s : Finset ι := Finset.univ.filter (· ∉ Set.range f)
    have hG : (rename f Q * ∏ b ∈ s, E b).IsHomogeneous (j + ∑ _b ∈ s, D) :=
      hQ.rename_isHomogeneous.mul (IsHomogeneous.prod _ _ _ fun b _ => hE b)
    have hle : j + ∑ _b ∈ s, D ≤ k + Fintype.card ι * D := by
      rw [Finset.sum_const, smul_eq_mul]
      exact add_le_add hj (Nat.mul_le_mul_right D (Finset.card_le_univ s))
    have h1 := dense _ hle _ (hG.map (algebraMap ℚ ℂ)) fun m =>
      ((hMatches m).eval_eq_zero hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map (algebraMap ℚ ℂ) (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => hQZero2 ?_⟩
          refine map_injective _ (algebraMap ℚ ℂ).injective ((free _ j (hQ.map _) fun a =>
            ?_).trans (map_zero _).symm)
          rw [← eval_rename, ← map_rename]
          exact hq a
        · exact ⟨⟨D, (hE b).map _⟩, h0 b (Finset.mem_filter.1 b.2).2⟩
    have h2 := h1 a
    rw [map_mul, map_mul, map_prod, map_prod] at h2
    exact mul_ne_zero (ha none) (Finset.prod_ne_zero_iff.2 fun b hb => ha (some ⟨b, hb⟩)) h2
  by_contra! hNonzero
  choose! w hw using fun H hH => (h H hH).2
  refine Finset.prod_ne_zero_iff.2 (fun H hH => (h H hH).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine IsBlockHomogeneous.eval_eq_zero_of_homogeneous_transfer (T := Set.univ) (fun Q j hj hQ hz u _ => by
    rw [key Q j hj hQ hz, map_zero])
    ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd _ _).trans hS) (fun u hu =>
      ?_)
    (fun j l => y (j, l)) fun _ => trivial
  choose y' hy' hu using hu
  obtain ⟨H, hH, hz⟩ := hNonzero y' hy'
  rw [map_prod]
  refine Finset.prod_eq_zero hH ?_
  simpa only [← hu, Function.comp_apply] using hz

end

theorem height_gap_mul_le {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : HeightFunctions.EliminationBound e C) {A M ι : Type}
    [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : HasSimultaneousNonvanishing p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, rowMinor (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M →
        A} {x : M → ι → ℚ}
    (hMatches : ∀ m, RepresentsPoint3 (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ j ≤ iteratedDegreeCutoff e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m,
        logHeight (x m) ≤ μ)
    (importedHeightGapProof : ∀ m π, RepresentsPoint3 (algebraMap ℚ ℂ) π (rowMinor (T (t m))) →
      η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ dimensionGrowthFactor n * (μ + 1) + (∑ m ∈ Finset.range (iteratedDegreeCutoff e n r), C m 1 : ℕ) := by
  classical
  obtain ⟨f, free⟩ := exists_algebraically_independent_selection T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ rho4 derivBound4 hSwapFixThree hFourBound2 using exists_small_height_equation common free dependent hMatches
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have hPowBound8 : (g + 2) ^ D ≤ (n + 2) ^ n :=
    (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) hD)
  have hDataZ : Fintype.card (ι × (Fin D → Option (Option (Fin g)))) ≤ n * (n + 2) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul hι hPowBound8
  have hMapRelation := Nat.mul_le_mul_left r hι
  have key := height_bound_of_dense_points (n := n * (n + 2) ^ n + r * n + r + n + 1) (r := r) (R := Lemmas2 D f)
    (z := fun s : _ × _ => ρ s.1 s.2) (η := η) h inj (by omega) (by
      omega) (fun b _ => universalPoly_small (by omega) b) μ₀
    (fun y hy => ?_) (iteratedDegreeBounds_of_dense (D := D - 1) common free hMatches
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (genericPoly_isHomogeneous b (ρ b)).pderiv) derivBound4 r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + 1) := by
      refine ((BoxCounting.log_height_uncurry_le_sum2 ρ hSwapFixThree).trans (Finset.sum_le_sum fun b _ =>
        hFourBound2 b)).trans ?_
      have h1 : ((Fintype.card (Option (Fin g)) : ℝ) + 1) ^ D ≤ (n + 2) ^ n := by
        rw [Fintype.card_option, Fintype.card_fin]
        exact_mod_cast hPowBound8
      have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
      have h3 : (Fintype.card ι : ℝ) ≤ n := Nat.cast_le.2 hι
      have h4 : (0 : ℝ) ≤ (n + 2) ^ n := by positivity
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      nlinarith [mul_nonneg h4 μ₀, mul_le_mul_of_nonneg_right h2 μ₀, n.cast_nonneg (α := ℝ)]
    have h5 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 hDataZ) 1) hz (logHeight_nonneg _)
      (by positivity)
    rw [Rat.numberField_discr, Module.finrank_self, Int.cast_one, abs_one, Real.log_one, add_zero,
      mul_one] at key
    rw [iteratedDegreeCutoff, dimensionGrowthFactor]
    push_cast at key h5 ⊢
    linarith
  · obtain ⟨m, rfl, hs⟩ := hy
    simp only [specialize_universalPoly]
    have h1 (b) (hb : b ∉ Set.range f) :
        eval (x m) (equation2 f b (ρ b)) = 0 ∧ eval (x m) (pderiv b (equation2 f b (ρ b))) ≠ 0 :=
      ⟨((hMatches m).eval_eq_zero (genericPoly_isHomogeneous b (ρ b))).1 (rho4 b _), hs b hb⟩
    refine ⟨nondegenerate_of_simple_roots h1, low m, fun v hWitness => ?_⟩
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add_one]
    refine importedHeightGapProof m _ ?_
    obtain ⟨κ, hκ, hp⟩ := hMatches m
    have h2 := minors_eq_det_smul_tangentMinors (algebraMap ℚ ℂ) hκ h1 hWitness (T (t m)) fun b _ j => by
      rw [← hp, ← map_genericPoly]
      exact kernel D _ ((genericPoly_isHomogeneous b (ρ b)).map _) (rho4 b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end Reduction24

section

open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Module

variable {g k N q q' r : ℕ} {ι : Type} {X : GaloisThetaSystem g k ⊤} {ψ : ι → RealCoordinatePair (Fin g) →
    ℂ} {E : RealCoordinatePair (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem GaloisThetaSystem.encard_torsion_le {Γ : Subgroup (RingAut ℂ)} (X : GaloisThetaSystem g k Γ) {n : ℕ}
    (n₀ : n ≠ 0) :
    {y : RationalCoordinatePair (Fin g) ⧸ X.lattice | n • y = 0}.encard ≤ ((n * k) ^ (2 * g) : ℕ) := by
  have m₀ : n * k ≠ 0 := mul_ne_zero n₀ X.ne_zero
  refine (Set.encard_le_encard (t := (fun b : BoundedCoordinatePair (Fin g) (n * k) =>
    ((k • boundedToRationalPair b : RationalCoordinatePair (Fin g)) : _ ⧸ X.lattice)) ''
    Set.univ) fun y hy => ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have e : k • (k : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 X.ne_zero)]
    obtain ⟨b, hb⟩ := exists_bounded_lattice_representative (c := (k : ℚ)⁻¹ • a) m₀ (by
      rw [mul_smul, e]
      exact X.le ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy))
    refine ⟨b, trivial, (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm⟩
    simpa only [smul_sub, e] using X.exponent _ hb
  · simp [two_mul, pow_add]

private theorem galois_of_rational_fixed_points {L Q : Type} [Field L] [CharZero L] [Group Q] [Finite Q]
    [MulSemiringAction Q L]
    (h : ∀ x : L, (∀ s : Q, s • x = x) → ∃ y : ℚ, y = x) :
    Module.Finite ℚ L ∧ IsGalois ℚ L ∧ finrank ℚ L ≤ Nat.card Q := by
  have := Fintype.ofFinite Q
  let e : ℚ ≃+* FixedPoints.subfield Q L :=
    .ofBijective (algebraMap _ _) ⟨RingHom.injective _, fun x => by
    obtain ⟨y, hy⟩ := h x x.2
    exact ⟨y, Subtype.ext (by simpa using hy)⟩⟩
  have c : (algebraMap ℚ L).comp e.symm = (RingEquiv.refl L : L →+* L).comp (algebraMap _ L) :=
    RingHom.ext fun x => by
      obtain ⟨y, rfl⟩ := e.surjective x
      simp
  refine ⟨Module.Finite.of_equiv_equiv e.symm (.refl L) c,
    IsGalois.of_equiv_equiv (f := e.symm) (g := .refl L) c, ?_⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv e.symm (.refl L) c, Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_le_card Q L

theorem exists_galois_field_of_normal_subgroup (H : Subgroup (RingAut ℂ)) [H.Normal] (h : H.index ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (i : L →+* ℂ),
      finrank ℚ L ≤ H.index ∧
      (∀ z, (∀ σ ∈ H, σ z = z) → z ∈ i.range) ∧ ∀ s : L ≃ₐ[ℚ] L, ∃ σ : RingAut ℂ, ∀ x,
        σ (i x) = i (s x) := by
  have : Finite (RingAut ℂ ⧸ H) := Nat.finite_of_card_ne_zero h
  let : MulSemiringAction (RingAut ℂ ⧸ H) (FixedPoints.subfield H ℂ) :=
    inferInstanceAs (MulSemiringAction (RingAut ℂ ⧸ H) (FixedPoints.subring ℂ H))
  obtain ⟨f, G, d⟩ :=
    galois_of_rational_fixed_points (L := FixedPoints.subfield H ℂ) (Q := RingAut ℂ ⧸ H) fun x hx => by
    obtain ⟨n, hn⟩ := pow_mem_subfield_of_fixed_by_auts 1 (algebraMap ℚ ℂ).fieldRange (x := x) fun σ _ =>
      congrArg Subtype.val (hx (σ : RingAut ℂ))
    rw [one_pow, pow_one] at hn
    exact hn.imp fun y hy => Subtype.ext (by simpa using hy)
  have : Countable (FixedPoints.subfield H ℂ) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  refine ⟨FixedPoints.subfield H ℂ, inferInstance, {}, G, Subfield.subtype _, d,
    fun z hz => ⟨⟨z, fun σ => hz σ σ.2⟩, rfl⟩, fun s => ?_⟩
  exact exists_complex_aut_of_countable_field _ ((Subfield.subtype _).comp s.toRingEquiv.toRingHom)

private theorem GaloisThetaSystem.exists_normal_subgroup_fixing_torsion (X : GaloisThetaSystem g k ⊤) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ (H : Subgroup (RingAut ℂ)) (_ : H.Normal), H.index ≠ 0 ∧
      H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action ⟨σ, trivial⟩ y = y := by
  let T := {y : RationalCoordinatePair (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.encard_torsion_le n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.encard_torsion_le n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction (RingAut ℂ) T :=
    { smul σ y := ⟨X.action ⟨σ, trivial⟩ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action ⟨σ, trivial⟩ ⟨τ, trivial⟩) y.1) }
  refine ⟨(MulAction.toPermHom (RingAut ℂ) T).ker, inferInstance, ?_, ?_, fun σ h y hy =>
    congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

private theorem GaloisThetaSystem.exists_scalar_of_fixed {Γ : Subgroup (RingAut ℂ)} {X : GaloisThetaSystem g k Γ} {σ : Γ}
    {a : RationalCoordinatePair (Fin g)}
    (q : ℕ) (ha : X.action σ a = a) : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F', IsPeriodicThetaForm X.Ω X.lattice q F' →
      GaloisCompatible σ.1 (X.action σ) F F' → σ.1 (F (rationalToRealPair a)) = c * F' (rationalToRealPair a) := by
  obtain ⟨n, n₀, hn⟩ : ∃ n ≠ 0, n • a ∈ integerLattice2 (Fin g) := by
    have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : ∃ z : ℤ, m • x = z := by
      obtain ⟨c, rfl⟩ := h
      exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
    refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by
      positivity, mem_lattice_iff_integral_coords.2 ⟨fun i => key _ _ ?_, fun i => key _ _ ?_⟩⟩
    · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
    · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _
  have m₀ : k * n ≠ 0 := mul_ne_zero X.ne_zero n₀
  have m₁ : 2 * (k * n) ≠ 0 := mul_ne_zero two_ne_zero m₀
  obtain ⟨a', h⟩ := exists_galois_label_image (X := X) σ m₁ a
  have h₁ := MapsDivided.of_dvd3 m₁ (one_dvd _) h
  rw [MapsDivided, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a' = a + l :=
    ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(expPiI ((q : ℝ) * symplecticPairing3 (rationalToRealPair l) (rationalToRealPair a)))⁻¹,
    inv_ne_zero (exp_pi_i_ne_zero _), fun F F' h' c => ?_⟩
  have e : rationalToRealPair (a + l) = rationalToRealPair a + rationalToRealPair l := by ext <;> simp [rationalToRealPair]
  rw [galois_apply_eval h' c m₀ (mul_smul k n a ▸ X.exponent _ hn) h, e,
    ← congrFun (h'.2 l hl) (rationalToRealPair a), twisted_translate,
    inv_mul_cancel_left₀ (exp_pi_i_ne_zero _)]

theorem GaloisThetaSystem.exists_bounded_finite_data (X : GaloisThetaSystem g k ⊤) (N₀ : N ≠ 0) (hN : Even N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (i : L →+* ℂ),
      finrank ℚ L ≤ fixedClassDegreeFactorial g k N ∧ Nonempty (X.GaloisFormFamily N i) := by
  obtain ⟨H, _, H₀, H₁, fix⟩ := X.exists_normal_subgroup_fixing_torsion (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by
    have := X.ne_zero; positivity)
  obtain ⟨L, _, _, G, i, d, mem, ext⟩ := exists_galois_field_of_normal_subgroup H H₀
  obtain ⟨ρ, hρ, -⟩ := X.exists_galois_rep_on_sections N₀ hN
  obtain ⟨σ, σ₁, hσ⟩ : ∃ σ : (L ≃ₐ[ℚ] L) → (⊤ : Subgroup (RingAut ℂ)), σ 1 = 1 ∧ ∀ s x,
    (σ s).1 (i x) = i (s x) := by
    classical
    choose σ hσ using ext
    refine ⟨fun s => if s = 1 then 1 else ⟨σ s, trivial⟩, by simp, fun s x => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [h ▸ rfl, hσ s x]
  have dual (b : BoundedCoordinatePair (Fin g) N) : IsIntegralDualVector X.lattice N (boundedToRationalPair b) :=
    fun l hl => by
    obtain ⟨z, hz⟩ := symplectic_pairing_integral2 (nsmul_bounded_pair_mem_lattice N₀ b) (X.le hl)
    exact ⟨z, by
      rw [← hz, rationalSymplecticPairing, rationalSymplecticPairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
        smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩
  let x (b : BoundedCoordinatePair (Fin g) N) : latticeSectionSpace X.Ω X.lattice (N ^ 2) :=
    ⟨_, scaled_theta_is_lattice_section hN (dual b)⟩
  refine ⟨L, _, _, G, i, d.trans H₁, ⟨⟨fun s b => (ρ (σ s) (x b)).1, fun s b => (ρ (σ s) (x b)).2,
    fun b a => ?_,
    fun a ha => ?_⟩⟩⟩
  · have e : rationalToRealPair (boundedToRationalPair b) = boundedToRealPair b := by
      ext <;> simp [rationalToRealPair, boundedToRationalPair, boundedToRealPair]
    rw [σ₁, map_one]
    simp [x, coordinate10, twisted_translate, thetaCoordinate2, thetaJetMatrix, jets_none_eq_theta_char X.isPeriodMatrix.1, e]
  have scale : ∀ τ ∈ H, ∃ c : ℂ, ∀ b, τ ((x b).1 (rationalToRealPair a)) = c * (x b).1 (rationalToRealPair a) :=
    fun τ hτ => by
    obtain ⟨e, -, he⟩ := exists_eigenvalue_of_fixing_torsion N₀ hN (fix τ hτ)
    obtain ⟨c, -, hc⟩ := exists_scalar_of_fixed (N ^ 2) (ha ⟨τ, trivial⟩)
    refine ⟨c * e, fun b => ?_⟩
    exact (hc _ _ (Submodule.smul_mem _ e (x b).2) (he _ (dual b))).trans (mul_assoc _ _ _).symm
  obtain ⟨κ, kappa, hκ⟩ :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b, ∀ τ ∈ H,
    τ ((x b).1 (rationalToRealPair a) / κ) = (x b).1 (rationalToRealPair a) / κ := by
    by_cases z : ∀ b, (x b).1 (rationalToRealPair a) = 0
    · exact ⟨1, one_ne_zero, fun b τ _ => by rw [z, zero_div, map_zero]⟩
    obtain ⟨b₀, h₀⟩ := not_forall.1 z
    refine ⟨_, h₀, fun b τ hτ => ?_⟩
    obtain ⟨c, hc⟩ := scale τ hτ
    rw [map_div₀, hc, hc, mul_div_mul_left _ _ (left_ne_zero_of_mul (hc b₀ ▸ (map_ne_zero τ).2 h₀))]
  choose p hp using fun b => mem _ (hκ b)
  refine ⟨p, fun s => ?_⟩
  obtain ⟨c, c₀, hc⟩ := exists_scalar_of_fixed (N ^ 2) (ha (σ s))
  refine ⟨(σ s).1 κ / c, div_ne_zero ((map_ne_zero _).2 kappa) c₀, funext fun b => ?_⟩
  have k₀ := (map_ne_zero (σ s).1).2 kappa
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
  rw [← hσ, hp, map_div₀, hc _ _ (ρ (σ s) (x b)).2 (hρ _ _)]
  field_simp

end Reduction24

end
