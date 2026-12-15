/- Reading edition
Extends the derivation expansion from a generic point to every point in the chart obtained
by specialisation, expressing D(xₗ) as a sum of log-form values times polynomial
evaluations.
-/

module
public import P.Consequences.C.ChartDerivationExpansion
public import P.Consequences.D.DerivativeExpansionHelpers
public import P.Consequences.G.GenericPointWithFullClosure
public import P.Consequences.G.GenericSumCompositumConstruction
public import P.Consequences.D.DerivationExtensionAndCompatibleSteps

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DerivePolynomialDerivativeExpansion
open MvPolynomial importedLogForms

variable (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K}

theorem derivation_coord_eq_sum_of_specialisation (hgen : S.ω.IsGenericPoint2 o ζ) (Φ : S.ω.GenericFrame o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hZetaBaseNeZero : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.RationalPoint2 K₀}
    (hDataZ : S.specialisations Z = Set.univ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (x : Fin (S.r + 1) → L) (hx : S.ω.InChart2 b x) (D : Derivation S.E L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.value2 a b x D * aeval x (d a l) := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let N := Finset.univ.sup fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree
  choose homog hHomogSpec2 using fun a m => exists_homogeneous_chart_extension (d a m) b N
    (Finset.le_sup (f := fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree) (Finset.mem_univ (a, m)))
  obtain ⟨poly_X2, hxP⟩ : ∃ P : S.G.RationalPoint2 L, P.Has2 x :=
    RationalPoint2.exists_point_of_equations S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨o₁, e, he, hMulNeZero⟩ : ∃ o₁ e, S.ω.InChart2 o₁ e ∧ (0 : S.G.RationalPoint2 S.E).Has2 e :=
    RationalPoint2.exists_normalized_rep S.homogeneous _
  have hZPos : Z.Specialises2 S.E (0 : S.G.RationalPoint2 S.E) := by
    have : (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations Z := by rw [hDataZ]; trivial
    exact this
  have hZAux14 : Z.1.rep o₁ ≠ 0 := hZPos.ne_zero_of_ne_zero (RationalPoint2.has_rep Z) hMulNeZero (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, hwDef⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have hZAux8 : Z.Has2 w := hwDef ▸ (RationalPoint2.has_rep Z).smul (inv_ne_zero hZAux14)
  have hwo : w o₁ = 1 := by simp [hwDef, hZAux14]
  have hwc : S.ω.InChart2 o₁ w := ⟨he.1, hwo, fun i => hZAux8.satisfies_equations S.homogeneous i⟩
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (RationalPoint2.specialises_iff_normalized_aeval hZAux8 hMulNeZero hwo he.2.1).1 hZPos
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  obtain ⟨auxHeight2, hNonneg5, hIndexSpec5⟩ := UsesStepsOfStabilizerClosure.exists_common_derivation_extension i₀ i₁ hi 0 D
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
  obtain ⟨y, hyDef2⟩ : ∃ y, y = ((IsExpBounded - blockSubmodule).1.rep o)⁻¹ • (IsExpBounded - blockSubmodule).1.rep := ⟨_, rfl⟩
  have hYSpec19 : (IsExpBounded - blockSubmodule).Has2 y := hyDef2 ▸ (RationalPoint2.has_rep _).smul (inv_ne_zero hFrobLe)
  have hyo : y o = 1 := by simp [hyDef2, hFrobLe]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval y q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (RationalPoint2.specialises_iff_normalized_aeval hYSpec19 hFirst2 hyo hChart9.2.1).1 hDiffSpecialises2 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, hPolyEval5] at h
    exact (map_eq_zero_iff _ (algebraMap K algClosure).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval y q = 0 := by
    intro q hq
    obtain ⟨q', hq', hRealization⟩ := exists_homogeneous_chart_extension q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [hRealization K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (IsExpBounded - blockSubmodule) q' _ hq' h0
    rw [← hRealization M y hyo, hyDef2, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := exists_algHom_of_same_relations ζ hgen.2.1 y h1 h2
  have hyb : y b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 hZetaBaseNeZero
  have hyc : ∀ m, y m / y b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have hYProperty : (IsExpBounded - blockSubmodule).Has2 fun m => κ (ζ m / ζ b) := by
    have : (fun m => κ (ζ m / ζ b)) = (y b)⁻¹ • y := funext fun m => by
      rw [← hyc]
      simp [div_eq_inv_mul]
    rw [this]
    exact hYSpec19.smul (inv_ne_zero hyb)
  have hNormalizedChart2 : S.ω.InChart2 b fun m => κ (ζ m / ζ b) :=
    ⟨hb, show κ (ζ b / ζ b) = 1 by rw [div_self hZetaBaseNeZero, map_one], fun i => hYProperty.satisfies_equations S.homogeneous i⟩
  have hVal2 : ∀ a, S.ω.value2 a b (fun m => κ (ζ m / ζ b)) (auxHeight2.restrictScalars S.k) =
      i₁ (S.ω.value2 a b x D) := by
    intro a
    have e1 := S.G.sum_term_eq_triple_form S.homogeneous a (auxHeight2.restrictScalars S.k) hYProperty hNormalizedChart2
    have e2 := S.G.invariant_form_map S.homogeneous (i₁.restrictScalars S.k) a (D.restrictScalars S.k)
      (auxHeight2.restrictScalars S.k) (fun t => hIndexSpec5 t) poly_X2
    have e3 := S.G.invariant_form_map S.homogeneous (i₀.restrictScalars S.k) a 0 (auxHeight2.restrictScalars S.k)
      (fun t => by simpa using hNonneg5 t) Z
    have hEstimate12 : S.G.tripleForm S.homogeneous a (0 : Derivation S.k K₀ K₀) Z = 0 := by
      rw [S.G.sum_term_eq_triple_form S.homogeneous a _ hZAux8 hwc]
      simp [importedLogForms.value2]
    rw [hLiftEq] at e2
    rw [hCast2, hEstimate12, map_zero] at e3
    rw [← e1, map_sub, e2, e3, sub_zero, S.G.sum_term_eq_triple_form S.homogeneous a _ hxP hx]
    rfl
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
  obtain ⟨c, hc, huSpec⟩ := hxP.exists_finite_approx_smul hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (D (x t)) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  let v : Fin S.ω.g → L := fun a => S.ω.value2 a b x D
  let Q : MvPolynomial (Fin (S.r + 1)) L :=
    (J l * Λ b - Λ l * J b) * Λ b ^ N - Λ b ^ 2 * ∑ a, C (v a) * aeval Λ (homog a l)
  have hFun : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, map_aeval_of_map_algebra_map φ hφ, hFun]
  have key : ∀ (A : Type) [Field A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ Δ : Derivation S.k A A,
      (∀ t, Δ (φ (C t)) = φ (C (D t))) → (∀ s, Δ (φ (X s)) = 0) → φ (Λ b) ≠ 0 →
      φ Q = φ (Λ b) ^ (N + 2) * (Δ (φ (Λ l) / φ (Λ b)) -
        ∑ a, φ (C (v a)) * aeval (fun m => φ (Λ m) / φ (Λ b)) (d a l)) := by
    intro A _ _ φ hφ Δ hComplexDiscNe hDerivX3 hNonneg6
    have hIndexJ : ∀ m, φ (J m) = Δ (φ (Λ m)) := by
      intro m
      rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl,
        derivation_aeval_chain_rule4 φ hφ Δ D hComplexDiscNe hDerivX3 x]
      simp only [J, map_sum, map_mul]
    have hq := deriv_quotient_homogenized_identity Δ (fun m => φ (Λ m)) hNonneg6 N (fun a => d a l) (fun a => homog a l)
      (fun a => hHomogSpec2 a l) (fun a => φ (C (v a))) l
    beta_reduce at hq
    rw [← hq]
    simp only [Q, map_sub, map_mul, map_pow, map_sum, hIndexJ, map_aeval_of_map_algebra_map φ hφ]
  let evalHom8 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let inducedMap3 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have hEvalConst : ∀ c : S.k, evalHom8 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [evalHom8, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have hInjective5 : ∀ c : S.k, inducedMap3 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [inducedMap3]
  have hSL : ∀ P : MvPolynomial (Fin (S.r + 1)) L, evalHom8 P = 0 → inducedMap3 P = 0 := fun P hP =>
    eval_eq_zero_of_specialises3 i₁ i₀ hi w e hwe P hP
  have hLambdaCoords : ∀ m, inducedMap3 (Λ m) = c * x m := by
    intro m
    rw [hΛ L inducedMap3 hInjective5]
    have := congrFun huSpec m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    have heAux : (Sum.elim (fun t => inducedMap3 (C (x t))) fun s => inducedMap3 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [inducedMap3]
    rw [heAux]
  have hLambdaEval : ∀ m, evalHom8 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M evalHom8 hEvalConst]
    have heAux : (Sum.elim (fun t => evalHom8 (C (x t))) fun s => evalHom8 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [evalHom8]
    rw [heAux]
  have hcb : inducedMap3 (Λ b) = c := by rw [hLambdaCoords, hx.2.1, mul_one]
  have hMb : evalHom8 (Λ b) ≠ 0 := fun h0 => hc (hcb ▸ hSL _ h0)
  have hLambdaNeZero : evalHom8 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := hSL _ h0
    rw [hΛ L inducedMap3 hInjective5] at this
    rw [← this]
    have heAux : (Sum.elim (fun t => inducedMap3 (C (x t))) fun s => inducedMap3 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [inducedMap3]
    rw [heAux]
  have hDiffHas : (IsExpBounded - blockSubmodule).Has2 fun m => evalHom8 (Λ m) := by
    have h := S.G.sound M IsExpBounded blockSubmodule _ _ hX hW j l₀ (by rw [← hLambdaEval]; exact hLambdaNeZero)
    have e' : (fun m => evalHom8 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext hLambdaEval
    rw [e']
    exact h
  obtain ⟨c', hc', hUy⟩ := hYSpec19.exists_finite_approx_smul hDiffHas
  have hPlace : ∀ m, evalHom8 (Λ m) / evalHom8 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hyc, congrFun hUy m, congrFun hUy b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc']
  have hImage : evalHom8 Q = 0 := by
    rw [key M evalHom8 hEvalConst (auxHeight2.restrictScalars S.k) (fun t => by simpa [evalHom8] using hIndexSpec5 t)
      (fun s => by simpa [evalHom8] using hNonneg5 (w s)) hMb]
    simp only [hPlace]
    have hStd : ∀ a, evalHom8 (C (v a)) = S.ω.value2 a b (fun m => κ (ζ m / ζ b)) (auxHeight2.restrictScalars S.k) :=
      fun a => by rw [hVal2 a]; simp [evalHom8, v]
    simp only [hStd]
    rw [← derivation_chart_coord_eq_sum_of_algHom S.homogeneous Φ hb hZetaBaseNeZero d hd κ (auxHeight2.restrictScalars S.k) l, sub_self, mul_zero]
  have hQEq := hSL Q hImage
  rw [key L inducedMap3 hInjective5 (D.restrictScalars S.k) (fun t => by simp [inducedMap3]) (fun s => by simp [inducedMap3])
    (by rw [hcb]; exact hc)] at hQEq
  have hxq : ∀ m, inducedMap3 (Λ m) / inducedMap3 (Λ b) = x m := fun m => by
    rw [hLambdaCoords, hcb, mul_div_cancel_left₀ _ hc]
  simp only [hxq] at hQEq
  rcases mul_eq_zero.1 hQEq with h | h
  · exact absurd ((pow_eq_zero_iff (by omega)).1 h) (by rw [hcb]; exact hc)
  · rw [sub_eq_zero] at h
    simpa [inducedMap3, v] using h

end ArithmeticResults.LogCotangent2.DerivePolynomialDerivativeExpansion
