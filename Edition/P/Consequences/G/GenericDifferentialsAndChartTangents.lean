/- Reading edition
Transfers polynomial vanishing to extension field points and shows that a differential
annihilating generic derivations also annihilates normalized tangent vectors under the
stated subgroup hypothesis.
-/

module
public import P.Consequences.S.SpecialisedDerivationFormula
public import P.Consequences.C.ChartVanishingAndTangentDerivatives
public import P.Consequences.D.DerivationRelationsOnTangentVectors
public import P.Consequences.D.DualNumberDirectionalDerivatives

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.GenericRelationsOnTangentsReduction
open MvPolynomial importedLogForms DerivePolynomialDerivativeExpansion ArithmeticCore.Specialization16

private theorem exists_independent_coeff_expansion {E L σ : Type} [Field E] [Field L] [Algebra E L] (Q : MvPolynomial σ L) :
    ∃ (h : ℕ) (l : Fin h → L) (polys6 : Fin h → MvPolynomial σ E), LinearIndependent E l ∧
      ∀ (A : Type) [CommRing A] [Algebra E A] (f : L →+* A), (∀ a : E, f (algebraMap E L a) = algebraMap E A a) →
        ∀ z : σ → A, eval₂ f z Q = ∑ u, f (l u) * aeval z (polys6 u) := by
  classical
  let V : Submodule E L := Submodule.span E (Set.range fun α : Q.support => Q.coeff α)
  haveI : Module.Finite E V := FiniteDimensional.span_of_finite E (Set.finite_range _)
  let hBoundA := Module.finBasis E V
  let l : Fin (Module.finrank E V) → L := fun u => (hBoundA u : L)
  have hl : LinearIndependent E l := hBoundA.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hmem : ∀ α ∈ Q.support, Q.coeff α ∈ V := fun α hα => Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
  let c : (σ →₀ ℕ) → Fin (Module.finrank E V) → E := fun α u =>
    if h : α ∈ Q.support then hBoundA.repr ⟨Q.coeff α, hmem α h⟩ u else 0
  have hCoeffBound : ∀ α ∈ Q.support, Q.coeff α = ∑ u, c α u • l u := by
    intro α hα
    have := congrArg Subtype.val (hBoundA.sum_repr ⟨Q.coeff α, hmem α hα⟩)
    rw [Submodule.coe_sum] at this
    simpa only [c, dif_pos hα, Submodule.coe_smul] using this.symm
  refine ⟨_, l, fun u => ∑ α ∈ Q.support, monomial α (c α u), hl, fun A _ _ f hf z => ?_⟩
  conv_lhs => rw [Q.as_sum]
  simp only [eval₂_sum, eval₂_monomial, map_sum, aeval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hCoeffBound α hα, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Algebra.smul_def, map_mul, hf]
  ring

private theorem aeval_eq_zero_of_mem_span {k L σ ι : Type} [CommRing k] [CommRing L] [Algebra k L]
    {ρ : ι → MvPolynomial σ k} {x : σ → L} (h : ∀ i, aeval x (ρ i) = 0) {p : MvPolynomial σ k}
    (hp : p ∈ Ideal.span (Set.range ρ)) : aeval x p = 0 := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L) :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact RingHom.mem_ker.1 (hle hp)

private theorem aeval_aeval_sumElim_C {R A B n m : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (u : n → B) (z : m → A) (P : MvPolynomial (n ⊕ m) R) :
    aeval u (aeval (Sum.elim X fun s => C (z s)) P : MvPolynomial n A) =
      aeval (Sum.elim u fun s => algebraMap A B (z s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R A B]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem directional_derivative_mul_var {A L n : Type} [CommRing A] [CommRing L] [Algebra A L] [Fintype n] [DecidableEq n]
    (p : MvPolynomial n A) (i : n) (u v : n → L) :
    ∑ l, aeval u (pderiv l (p * X i)) * v l = aeval u p * v i + u i * ∑ l, aeval u (pderiv l p) * v l := by
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp [Pi.single_apply, mul_comm]
  · exact Finset.sum_congr rfl fun l _ => by ring

private theorem eval_eq_zero_of_base_chart_vanishing (S : ProductCompatibility) {L K₀ M : Type} [Field L] [Algebra S.E L] [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] [Field M] [Algebra S.E M]
    (i : L →ₐ[S.E] M) (i' : K₀ →ₐ[S.E] M) {o₁ : Fin (S.r + 1)} {W : S.G.RationalPoint2 K₀} {w : Fin (S.r + 1) → K₀}
    (hW : W.Has2 w) (hwo : w o₁ = 1) (G : MvPolynomial (Fin (S.r + 1)) L)
    (hG : ∀ (P : S.G.RationalPoint2 S.E) (z : Fin (S.r + 1) → S.E), P.Has2 z → z o₁ = 1 →
      eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z s)) G = 0) :
    eval₂ (i : L →+* M) (fun s => i' (w s)) G = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨h, l, polys6, hl, hExp⟩ := exists_independent_coeff_expansion (E := S.E) G
  rw [hExp M (i : L →+* M) (fun a => i.commutes a)]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hQ : ∀ (P : S.G.RationalPoint2 S.E) (z : Fin (S.r + 1) → S.E), P.Has2 z → z o₁ = 1 → aeval z (polys6 u) = 0 := by
    intro P z hP hz
    have h1 := hExp L (RingHom.id L) (fun _ => rfl) (fun s => algebraMap S.E L (z s))
    rw [hG P z hP hz] at h1
    have h2 : ∑ u, aeval z (polys6 u) • l u = 0 := by
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hz := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (Algebra.ofId S.E L) z (polys6 u)
      simp only [Algebra.ofId_apply] at hz
      rw [Algebra.smul_def, hz, RingHom.id_apply, mul_comm]
    exact (Fintype.linearIndependent_iff.1 hl) _ h2 u
  obtain ⟨q, hq, hqBound2⟩ := exists_homogeneous_chart_extension (polys6 u) o₁ _ le_rfl
  have hWitness : ∀ p ∈ (Set.univ : Set (S.G.RationalPoint2 S.E)), aeval p.1.rep (X o₁ * q) = 0 := by
    intro p _
    by_cases h0 : p.1.rep o₁ = 0
    · simp [h0]
    · have hz : p.Has2 ((p.1.rep o₁)⁻¹ • p.1.rep) := (RationalPoint2.has_rep p).smul (inv_ne_zero h0)
      have hzEq : ((p.1.rep o₁)⁻¹ • p.1.rep) o₁ = 1 := by simp [h0]
      have h1 := hQ p _ hz hzEq
      rw [← hqBound2 S.E _ hzEq] at h1
      have h2 : p.1.rep = p.1.rep o₁ • ((p.1.rep o₁)⁻¹ • p.1.rep) := by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      rw [map_mul, h2, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq, h1, mul_zero, mul_zero]
  have hWNeZero : aeval W.1.rep (X o₁ * q) = 0 :=
    (ProductCompatibility.locus_vanishing_iff_specialises S W W).2 (fun _ _ _ h => h) _ _ ((isHomogeneous_X _ _).mul hq)
      fun p _ => hWitness p (Set.mem_univ p)
  obtain ⟨a, ha, hwa⟩ := (RationalPoint2.has_rep W).exists_finite_approx_smul hW
  have hw0 : aeval w (X o₁ * q) = 0 := by
    rw [hwa, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 ((isHomogeneous_X _ _).mul hq), hWNeZero, mul_zero]
  rw [map_mul, aeval_X, hwo, one_mul, hqBound2 K₀ w hwo] at hw0
  rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 i' w, hw0, map_zero, mul_zero]

theorem tangent_vanishing_of_generic_deriv (S : ProductCompatibility) (hC : ClosedSubgroupFiniteIndexModel) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.IsGenericPoint2 o ζ) {ι : Type}
    {ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k} (hExpansion : S.DefinesVanishingIdeal ρ₁) {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅)
    (c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hc : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0)
    {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {x y : Fin (S.r + 1) → L} (hxy : IsTangentData ρ₁ x y) (hxb : x b = 1) (hyb : y b = 0) :
    ∑ l, aeval x (c l) * y l = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hRhoX : ∀ i, aeval x (S.ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (hExpansion (S.ρ i) e he).1 (fun P => (RationalPoint2.has_rep P).satisfies_equations S.homogeneous i) b
    have := aeval_eq_zero_of_mem_span (fun j => (hxy.2 j).1) hN
    rwa [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul] at this
  have hx : S.ω.InChart2 b x := ⟨hb, hxb, hRhoX⟩
  obtain ⟨poly_X2, hxP⟩ : ∃ P : S.G.RationalPoint2 L, P.Has2 x :=
    RationalPoint2.exists_point_of_equations S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  have hZetaBaseNeZero : ζ b ≠ 0 := by
    intro hZetaBaseNeZero
    have h0 := hgen.2.2 L poly_X2 (X b) 1 (isHomogeneous_X _ b) (by simp [hZetaBaseNeZero])
    obtain ⟨u, -, hxu⟩ := (RationalPoint2.has_rep poly_X2).exists_finite_approx_smul hxP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact one_ne_zero this
  obtain ⟨K₀, _, _, _, _, Z, -, hDataZ⟩ := ProductCompatibility.exists_generic_point_full_closure hC S hgen
  obtain ⟨o₁, e, he, hMulNeZero⟩ : ∃ o₁ e, S.ω.InChart2 o₁ e ∧ (0 : S.G.RationalPoint2 S.E).Has2 e :=
    RationalPoint2.exists_normalized_rep S.homogeneous _
  have hZPos : Z.Specialises2 S.E (0 : S.G.RationalPoint2 S.E) := by
    have : (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations Z := by rw [hDataZ]; trivial
    exact this
  have hZAux14 : Z.1.rep o₁ ≠ 0 := hZPos.ne_zero_of_ne_zero (RationalPoint2.has_rep Z) hMulNeZero (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, hwDef⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have hZAux8 : Z.Has2 w := hwDef ▸ (RationalPoint2.has_rep Z).smul (inv_ne_zero hZAux14)
  have hwo : w o₁ = 1 := by simp [hwDef, hZAux14]
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (RationalPoint2.specialises_iff_normalized_aeval hZAux8 hMulNeZero hwo he.2.1).1 hZPos
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) poly_X2).Has2 fun m => i₁ (x m) :=
    S.G.map_has_coords S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).Has2 fun m => i₀ (w m) :=
    S.G.map_has_coords S.homogeneous _ hZAux8
  generalize hLiftEq : S.G.map S.homogeneous (i₁.restrictScalars S.k) poly_X2 = IsExpBounded at hX
  generalize hCast2 : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = blockSubmodule at hW
  have hNondegB2 : S.specialisations (IsExpBounded - blockSubmodule) = Set.univ := by
    obtain ⟨ex, hex⟩ := DifferenceEquationsReduction.exists_base_specialization S poly_X2
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.Specialises2 S.E (ex - p) := by
      have : ex - p ∈ S.specialisations Z := by rw [hDataZ]; trivial
      exact this
    have := importedLogForms.importedGroupLaw.specialises_sub_map S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [hLiftEq, hCast2, sub_sub_cancel] at this
    exact this
  let algClosure := AlgebraicClosure K
  let localizationLift2 : S.E →ₐ[S.k] algClosure := IsAlgClosed.lift
  letI : Algebra S.E algClosure := localizationLift2.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E algClosure := IsScalarTower.of_algebraMap_eq fun c => (localizationLift2.commutes c).symm
  have hPolyEval5 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K algClosure (ζ m)) q = algebraMap K algClosure (aeval ζ q) := fun q =>
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom S.k K algClosure) ζ q
  have hChart9 : S.ω.InChart2 o fun m => algebraMap K algClosure (ζ m) :=
    ⟨hgen.1.1, show algebraMap K algClosure (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [hPolyEval5, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, hFirst2⟩ : ∃ P : S.G.RationalPoint2 algClosure, P.Has2 fun m => algebraMap K algClosure (ζ m) :=
    RationalPoint2.exists_point_of_equations S.homogeneous hChart9.2.2 ⟨o, hChart9.1, by simp [hgen.1.2.1]⟩
  have hDiffSpecialises2 : (IsExpBounded - blockSubmodule).Specialises2 S.E Z₁ := DifferenceEquationsReduction.specialises_of_witt_subst_family_eq_univ S hNondegB2 algClosure Z₁
  have hFrobLe : (IsExpBounded - blockSubmodule).1.rep o ≠ 0 :=
    hDiffSpecialises2.ne_zero_of_ne_zero (RationalPoint2.has_rep _) hFirst2 (by simp [hgen.1.2.1])
  obtain ⟨v, hvDef⟩ : ∃ v, v = ((IsExpBounded - blockSubmodule).1.rep o)⁻¹ • (IsExpBounded - blockSubmodule).1.rep := ⟨_, rfl⟩
  have hEigen2 : (IsExpBounded - blockSubmodule).Has2 v := hvDef ▸ (RationalPoint2.has_rep _).smul (inv_ne_zero hFrobLe)
  have hvo : v o = 1 := by simp [hvDef, hFrobLe]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (RationalPoint2.specialises_iff_normalized_aeval hEigen2 hFirst2 hvo hChart9.2.1).1 hDiffSpecialises2 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, hPolyEval5] at h
    exact (map_eq_zero_iff _ (algebraMap K algClosure).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval v q = 0 := by
    intro q hq
    obtain ⟨q', hq', hRealization⟩ := exists_homogeneous_chart_extension q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [hRealization K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (IsExpBounded - blockSubmodule) q' _ hq' h0
    rw [← hRealization M v hvo, hvDef, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := exists_algHom_of_same_relations ζ hgen.2.1 v h1 h2
  have hvb : v b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 hZetaBaseNeZero
  have hvc : ∀ m, v m / v b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have hZeroHas : (0 : S.G.RationalPoint2 L).Has2 fun m => algebraMap S.E L (e m) := by
    have := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) hMulNeZero
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L poly_X2 (0 : S.G.RationalPoint2 L) x _ hxP hZeroHas
  have hu : poly_X2.Has2 fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L poly_X2 (0 : S.G.RationalPoint2 L) x _ hxP hZeroHas j l₀ hjl
    have h' : (poly_X2 - 0).Has2 _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨u₀, hAux4, huSpec⟩ := hxP.exists_finite_approx_smul hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (y t) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  have hFun : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, map_aeval_of_map_algebra_map φ hφ, hFun]
  have hIndexJ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (J m) = ∑ t, φ (C (y t)) *
          aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (pderiv (Sum.inl t) (S.G.law j m)) := by
    intro A _ _ φ hφ m
    simp only [J, map_sum, map_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_aeval_of_map_algebra_map φ hφ, hFun]
  let N := Finset.univ.sup fun l => (c l).totalDegree
  choose ch hch using fun l => exists_homogeneous_chart_extension (c l) b N
    (Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l))
  let Q : MvPolynomial (Fin (S.r + 1)) L := ∑ l, aeval Λ (ch l) * (J l * Λ b - Λ l * J b)
  let evalHom8 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let inducedMap3 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have hEvalConst : ∀ c : S.k, evalHom8 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [evalHom8, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have hInjective5 : ∀ c : S.k, inducedMap3 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [inducedMap3]
  have hSL : ∀ P : MvPolynomial (Fin (S.r + 1)) L, evalHom8 P = 0 → inducedMap3 P = 0 := fun P hP =>
    eval_eq_zero_of_specialises3 i₁ i₀ hi w e hwe P hP
  have heAux : (Sum.elim (fun t => inducedMap3 (C (x t))) fun s => inducedMap3 (X s)) =
      Sum.elim x fun m => algebraMap S.E L (e m) := by
    funext s
    cases s <;> simp [inducedMap3]
  have hLambdaCoords : ∀ m, inducedMap3 (Λ m) = u₀ * x m := by
    intro m
    rw [hΛ L inducedMap3 hInjective5, heAux]
    have := congrFun huSpec m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hcb : inducedMap3 (Λ b) = u₀ := by rw [hLambdaCoords, hx.2.1, mul_one]
  have hLambdaEval : ∀ m, evalHom8 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M evalHom8 hEvalConst]
    have hElim3 : (Sum.elim (fun t => evalHom8 (C (x t))) fun s => evalHom8 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [evalHom8]
    rw [hElim3]
  have hMb : evalHom8 (Λ b) ≠ 0 := fun h0 => hAux4 (hcb ▸ hSL _ h0)
  have hLambdaNeZero : evalHom8 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := hSL _ h0
    rw [hΛ L inducedMap3 hInjective5, heAux] at this
    exact this
  have hDiffHas : (IsExpBounded - blockSubmodule).Has2 fun m => evalHom8 (Λ m) := by
    have h := S.G.sound M IsExpBounded blockSubmodule _ _ hX hW j l₀ (by rw [← hLambdaEval]; exact hLambdaNeZero)
    have e' : (fun m => evalHom8 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext hLambdaEval
    rw [e']
    exact h
  obtain ⟨u₁, hu₁, hQuotient⟩ := hEigen2.exists_finite_approx_smul hDiffHas
  have hPlace : ∀ m, evalHom8 (Λ m) / evalHom8 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hvc, congrFun hQuotient m, congrFun hQuotient b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hu₁]
  set U : Fin (S.r + 1) → M := fun m => κ (ζ m / ζ b) with hUDef2
  have hUNondeg : U b = 1 := by
    show κ (ζ b / ζ b) = 1
    rw [div_self hZetaBaseNeZero, map_one]
  have hEvalLambda : ∀ m, evalHom8 (Λ m) = evalHom8 (Λ b) * U m := fun m => by
    rw [show U m = κ (ζ m / ζ b) from rfl, ← hPlace m, mul_div_cancel₀ _ hMb]
  set coordY : Fin (S.r + 1) → M := fun m => evalHom8 (J m) - U m * evalHom8 (J b) with hCoordYDef
  have hCoordYBase : coordY b = 0 := by simp [hCoordYDef, hUNondeg]
  have hξ : IntermediateField.adjoin S.k (Set.range fun m => ζ m / ζ b) = ⊤ := by
    apply top_le_iff.1
    rw [← hgen.2.1]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, rfl⟩
    have e1 : ζ m = (ζ m / ζ b) / (ζ o / ζ b) := by rw [hgen.1.2.1]; field_simp
    rw [e1]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have hY : ∀ f : MvPolynomial (Fin (S.r + 1)) S.k, aeval (fun m => ζ m / ζ b) f = 0 →
      ∑ l, aeval U (pderiv l f) * coordY l = 0 := by
    intro f hf
    obtain ⟨exists_point_coord, hfh, hfe⟩ := exists_homogeneous_chart_extension f b f.totalDegree le_rfl
    have hZetaEq5 : ζ = ζ b • fun m => ζ m / ζ b := funext fun m => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ hZetaBaseNeZero]
    have hZetaEval : aeval ζ exists_point_coord = 0 := by
      rw [hZetaEq5, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hfh, hfe K (fun m => ζ m / ζ b) (div_self hZetaBaseNeZero), hf,
        mul_zero]
    have hPointCoords : ∀ (F : Type) [Field F] [Algebra S.k F] (P : S.G.RationalPoint2 F) (z : Fin (S.r + 1) → F), P.Has2 z →
        aeval z exists_point_coord = 0 := by
      intro F _ _ P z hz
      have h0 := hgen.2.2 F P exists_point_coord _ hfh hZetaEval
      obtain ⟨a, -, hza⟩ := (RationalPoint2.has_rep P).exists_finite_approx_smul hz
      rw [hza, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hfh, h0, mul_zero]
    have hcc : constantCoeff exists_point_coord = 0 := by
      have h0 : aeval ((0 : K) • ζ) exists_point_coord = 0 := by
        rw [SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hfh, hZetaEval, mul_zero]
      rw [zero_smul, aeval_zero] at h0
      exact (map_eq_zero_iff _ (algebraMap S.k K).injective).1 h0
    have hfNeZero2 : ∀ (F : Type) [Field F] [Algebra S.k F], aeval (0 : Fin (S.r + 1) → F) exists_point_coord = 0 := fun F _ _ => by
      rw [aeval_zero, hcc, map_zero]
    let G : MvPolynomial (Fin (S.r + 1)) L := ∑ m, aeval Λ (pderiv m exists_point_coord) * J m
    have hNormalizedPoint : ∀ (P' : S.G.RationalPoint2 S.E) (z' : Fin (S.r + 1) → S.E), P'.Has2 z' → z' o₁ = 1 →
        eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z' s)) G = 0 := by
      intro P' z' hP' _
      let evalAtLift : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (z' s)
      have hCompEq10 : ∀ c : S.k, evalAtLift (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [evalAtLift]
      have hEvalSum3 : (Sum.elim (fun t => evalAtLift (C (x t))) fun s => evalAtLift (X s)) =
          Sum.elim x fun s => algebraMap S.E L (z' s) := by
        funext s
        cases s <;> simp [evalAtLift]
      let coordPolys2 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun m =>
        aeval (Sum.elim X fun s => C (z' s)) (S.G.law j m)
      have hFAux4 : ∀ (P : S.G.RationalPoint2 S.E) (z : Fin (S.r + 1) → S.E), P.Has2 z → z b = 1 → aeval z (aeval coordPolys2 exists_point_coord) = 0 := by
        intro P z hP _
        have hc' := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 ((aeval z).restrictScalars S.k) coordPolys2 exists_point_coord
        simp only [AlgHom.restrictScalars_apply] at hc'
        rw [← hc']
        have hAProp : ∀ m, aeval z (coordPolys2 m) = aeval (Sum.elim z z') (S.G.law j m) := fun m => by
          simp only [coordPolys2, aeval_aeval_sumElim_C z z', Algebra.algebraMap_self_apply]
        simp only [hAProp]
        by_cases hNonzero : ∃ m, aeval (Sum.elim z z') (S.G.law j m) ≠ 0
        · obtain ⟨m, hm⟩ := hNonzero
          exact hPointCoords S.E (P - P') _ (S.G.sound S.E P P' z z' hP hP' j m hm)
        · push_neg at hNonzero
          rw [show (fun m => aeval (Sum.elim z z') (S.G.law j m)) = 0 from funext hNonzero]
          exact hfNeZero2 S.E
      have hD := tangent_deriv_eq_zero_of_chart_vanish S hExpansion hxy hxb hyb _ hFAux4
      rw [pderiv_aeval_chain_rule3 exists_point_coord coordPolys2 x y] at hD
      refine Eq.trans ?_ hD
      show evalAtLift G = _
      simp only [G, map_sum, map_mul, map_aeval_of_map_algebra_map evalAtLift hCompEq10, hΛ L evalAtLift hCompEq10, hIndexJ L evalAtLift hCompEq10, hEvalSum3]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      · simp only [coordPolys2, aeval_aeval_sumElim_C]
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [coordPolys2, pderiv_aeval_sumElim_C, aeval_aeval_sumElim_C]
        rw [mul_comm]
        simp [evalAtLift]
    have hGM : evalHom8 G = 0 := eval_eq_zero_of_base_chart_vanishing S i₁ i₀ hZAux8 hwo G hNormalizedPoint
    simp only [G, map_sum, map_mul, map_aeval_of_map_algebra_map evalHom8 hEvalConst] at hGM
    have hpd : ∀ m, aeval (fun i => evalHom8 (Λ i)) (pderiv m exists_point_coord) =
        evalHom8 (Λ b) ^ (f.totalDegree - 1) * aeval U (pderiv m exists_point_coord) := fun m => by
      rw [show (fun i => evalHom8 (Λ i)) = evalHom8 (Λ b) • U from funext fun i => by rw [hEvalLambda]; rfl,
        SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 (hfh.pderiv (i := m))]
    simp only [hpd, mul_assoc] at hGM
    rw [← Finset.mul_sum] at hGM
    have hG' : ∑ m, aeval U (pderiv m exists_point_coord) * evalHom8 (J m) = 0 :=
      (mul_eq_zero.1 hGM).resolve_left (pow_ne_zero _ hMb)
    have hfU : aeval U f = 0 := by
      rw [hUDef2, SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 κ (fun m => ζ m / ζ b) f, hf, map_zero]
    have hENondeg : ∑ m, U m * aeval U (pderiv m exists_point_coord) = 0 := by
      have := congrArg (aeval U) hfh.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul] at this
      rw [this, hfe M U hUNondeg, hfU, smul_zero]
    rw [directional_deriv_eq_on_chart f exists_point_coord b (fun A _ _ z hz => (hfe A z hz).symm) U coordY hUNondeg hCoordYBase]
    simp only [hCoordYDef, mul_sub, Finset.sum_sub_distrib]
    rw [hG']
    have e3 : ∑ m, aeval U (pderiv m exists_point_coord) * (U m * evalHom8 (J b)) = evalHom8 (J b) * ∑ m, U m * aeval U (pderiv m exists_point_coord) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e3, hENondeg, mul_zero, sub_zero]
  have hImage : evalHom8 Q = 0 := by
    have hGenEq4 := tangent_relation_of_derivation hξ κ c hc coordY hY
    simp only [Q, map_sum, map_mul, map_sub, map_aeval_of_map_algebra_map evalHom8 hEvalConst]
    have e1 : ∀ l, aeval (fun m => evalHom8 (Λ m)) (ch l) = evalHom8 (Λ b) ^ N * aeval U (c l) := fun l => by
      rw [show (fun m => evalHom8 (Λ m)) = evalHom8 (Λ b) • U from funext fun m => by rw [hEvalLambda]; rfl,
        SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 (hch l).1, (hch l).2 M U hUNondeg]
    simp only [e1]
    rw [show (∑ l, evalHom8 (Λ b) ^ N * aeval U (c l) * (evalHom8 (J l) * evalHom8 (Λ b) - evalHom8 (Λ l) * evalHom8 (J b))) =
        evalHom8 (Λ b) ^ (N + 1) * ∑ l, aeval U (c l) * coordY l by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hEvalLambda l]
      simp only [hCoordYDef]
      ring, hGenEq4, mul_zero]
  have hMin2 : ∀ m, inducedMap3 (J m) - x m * inducedMap3 (J b) = u₀ * y m := by
    intro m
    let A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
      aeval (Sum.elim X fun s => C (e s)) (S.G.law j l)
    have hWitness : ∀ (P : S.G.RationalPoint2 S.E) (z : Fin (S.r + 1) → S.E), P.Has2 z → z b = 1 →
        aeval z (A m * X b - A b * X m) = 0 := by
      intro P z hP _
      have hAProp : ∀ l, aeval z (A l) = aeval (Sum.elim z e) (S.G.law j l) := fun l => by
        simp only [A, aeval_aeval_sumElim_C z e, Algebra.algebraMap_self_apply]
      simp only [map_sub, map_mul, aeval_X, hAProp]
      by_cases hNonzero : ∃ l, aeval (Sum.elim z e) (S.G.law j l) ≠ 0
      · obtain ⟨l, hl⟩ := hNonzero
        have h := S.G.sound S.E P (0 : S.G.RationalPoint2 S.E) z e hP hMulNeZero j l hl
        have h' : (P - 0).Has2 _ := h
        rw [sub_zero] at h'
        obtain ⟨a, -, hza⟩ := hP.exists_finite_approx_smul h'
        have hFirstMoment := congrFun hza m
        have hzb := congrFun hza b
        simp only [Pi.smul_apply, smul_eq_mul] at hFirstMoment hzb
        rw [hFirstMoment, hzb]
        ring
      · push_neg at hNonzero
        rw [hNonzero m, hNonzero b]
        ring
    have hD := tangent_deriv_eq_zero_of_chart_vanish S hExpansion hxy hxb hyb _ hWitness
    have hDA : ∀ l, ∑ t, aeval x (pderiv t (A l)) * y t = inducedMap3 (J l) := by
      intro l
      rw [hIndexJ L inducedMap3 hInjective5, heAux]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [A, pderiv_aeval_sumElim_C, aeval_aeval_sumElim_C]
      rw [mul_comm]
      simp [inducedMap3]
    have hAx : ∀ l, aeval x (A l) = u₀ * x l := fun l => by
      have hl := congrFun huSpec l
      simp only [Pi.smul_apply, smul_eq_mul] at hl
      simp only [A, aeval_aeval_sumElim_C]
      exact hl
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, directional_derivative_mul_var, hDA, hAx, hxb, hyb] at hD
    linear_combination hD
  have hQEq := hSL Q hImage
  simp only [Q, map_sum, map_mul, map_sub, map_aeval_of_map_algebra_map inducedMap3 hInjective5, hLambdaCoords] at hQEq
  have e2 : ∀ l, aeval (fun t => u₀ * x t) (ch l) = u₀ ^ N * aeval x (c l) := fun l => by
    rw [show (fun t => u₀ * x t) = u₀ • x from rfl, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 (hch l).1,
      (hch l).2 L x hxb]
  simp only [e2, hxb, mul_one] at hQEq
  rw [show (∑ l, u₀ ^ N * aeval x (c l) * (inducedMap3 (J l) * u₀ - u₀ * x l * inducedMap3 (J b))) =
      u₀ ^ (N + 2) * ∑ l, aeval x (c l) * y l by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hMin2 l
    linear_combination (u₀ ^ (N + 1) * aeval x (c l)) * this] at hQEq
  exact (mul_eq_zero.1 hQEq).resolve_left (pow_ne_zero _ hAux4)

end ArithmeticResults.LogCotangent2.GenericRelationsOnTangentsReduction
