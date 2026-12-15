/- Reading edition
Finds rational specializations of chart points avoiding a hypersurface and builds a
degree-bounded test polynomial ensuring translates of a generic point by rational points
keep a bounded polynomial nonvanishing.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.G.GenericPointTranslationAndNonvanishing
public import P.Consequences.S.SpecialisationRelationLemmas

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.BoundedTranslatesFromSpecialisation
open MvPolynomial ArithmeticCore.V.Vojta

private theorem total_degree_aeval_le_mul2 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have hProdBound : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact hProdBound.trans (Nat.mul_le_mul_right D this)

private theorem aeval_aeval_specialize {k E T : Type} [Field k] [Field E] [Algebra k E] [CommRing T] [Algebra k T]
    [Algebra E T] [IsScalarTower k E T] {r : ℕ} (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => algebraMap E T (c m)) p := by
  have := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have hFun : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => algebraMap E T (c m) := by
    funext s
    cases s <;> simp
  rw [hFun, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem exists_rational_specialization (S : ProductCompatibility) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {b : Fin (S.r + 1)} {v : Fin (S.r + 1) → L} (hWitness : S.ω.InChart2 b v)
    (R : MvPolynomial (Fin (S.r + 1)) S.E) (hR : aeval v R ≠ 0) :
    ∃ c : Fin (S.r + 1) → S.E, S.ω.InChart2 b c ∧ aeval c R ≠ 0 ∧ SpecializesPolynomialRelations S.E v c := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let A := (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let vA : Fin (S.r + 1) → A := fun l => ⟨v l, X l, aeval_X v l⟩
  have hAevalCoe : ∀ p : MvPolynomial (Fin (S.r + 1)) S.E, ((aeval vA p : A) : L) = aeval v p := fun p =>
    (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 A.val vA p).symm
  haveI : Algebra.FiniteType S.E A := Algebra.FiniteType.of_surjective
    (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
  have hRA : aeval vA R ≠ 0 := fun h0 => hR (by rw [← hAevalCoe, h0]; rfl)
  obtain ⟨φ, hφ⟩ := GenericPointTranslateCover.exists_algHom_apply_ne_zero (E := S.E) hRA
  have homogeneous_eq_span_variable_pow : SpecializesPolynomialRelations S.E v fun l => φ (vA l) := by
    intro p hp
    have h1 : aeval vA p = 0 := Subtype.val_injective (by rw [hAevalCoe, hp]; rfl)
    rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 φ vA p, h1, map_zero]
  refine ⟨fun l => φ (vA l), ⟨hWitness.1, ?_, fun i => ?_⟩, by rwa [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4], homogeneous_eq_span_variable_pow⟩
  · have : vA b = 1 := Subtype.ext hWitness.2.1
    simp [this]
  · have h := homogeneous_eq_span_variable_pow (map (algebraMap S.k S.E) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact hWitness.2.2 i)
    rwa [aeval_map_algebraMap] at h

private theorem specialises_of_full_locus (S : ProductCompatibility) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.RationalPoint2 K₀} (hloc : S.specialisations Z = Set.univ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.RationalPoint2 L) : Z.Specialises2 S.E δ := by
  intro Q e hQ h0
  by_contra hNonzero
  obtain ⟨b, v, hWitness, hValOne⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous δ
  obtain ⟨c, hc, hLe, -⟩ := exists_rational_specialization S hWitness Q
    (GenericPointTranslateCover.homogeneous_ne_zero_of_same_point (importedLogForms.RationalPoint2.has_rep δ) hValOne hQ hNonzero)
  obtain ⟨p, hp⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hc.2.2
    ⟨b, hc.1, by rw [hc.2.1]; exact one_ne_zero⟩
  have hZPow : Z.Specialises2 S.E p := by
    have : p ∈ S.specialisations Z := hloc ▸ Set.mem_univ p
    exact this
  exact GenericPointTranslateCover.homogeneous_ne_zero_of_same_point hp (importedLogForms.RationalPoint2.has_rep p) hQ hLe (hZPow Q e hQ h0)

theorem exists_translate_test_polynomial (S : ProductCompatibility) {g : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ) {K₀ : Type} [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.RationalPoint2 K₀} {chartIndex4 : Fin (S.r + 1)}
    {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.InChart2 chartIndex4 ζ) (hProjAux2 : Z.Has2 ζ) (hloc : S.specialisations Z = Set.univ)
    {q : MvPolynomial (Fin (S.r + 1)) ℤ} (hq : Bounded2 g q) (hSupport25 : aeval ζ q ≠ 0) {M : Type} [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (Y : S.G.RationalPoint2 M) :
    ∃ P : MvPolynomial (Fin (S.r + 1)) S.E, P.totalDegree ≤ (g + 1) * (g + 1) ∧ aeval ζ P ≠ 0 ∧
      ∀ (s : S.G.RationalPoint2 S.E) (y : Fin (S.r + 1) → S.E), s.Has2 y → y chartIndex4 = 1 → aeval y P ≠ 0 →
        ∃ x, (Y - S.const M s).Has2 x ∧ x chartIndex4 = 1 ∧ aeval x q ≠ 0 := by
  classical
  obtain ⟨_, -, hGrowthAux3⟩ := hS
  set qLift : MvPolynomial (Fin (S.r + 1)) S.E := map (algebraMap ℤ S.E) q with hqAux6
  have hAevalLift : ∀ {R : Type} [CommRing R] [Algebra S.E R] (y : Fin (S.r + 1) → R), aeval y qLift = aeval y q :=
    fun y => aeval_map_algebraMap _ _ _
  have hqDeg : qLift.totalDegree ≤ g := (Finset.sup_mono (support_map_subset _ q)).trans hq.1
  obtain ⟨paired_bounds_of_height_and_growth, hSumLeHalf, hChartExt⟩ := exists_homogeneous_chart_extension qLift chartIndex4 qLift.totalDegree le_rfl
  set Q : MvPolynomial (Fin (S.r + 1)) S.E := X chartIndex4 * paired_bounds_of_height_and_growth with hQDef
  have hQ : Q.IsHomogeneous (1 + qLift.totalDegree) := (isHomogeneous_X S.E chartIndex4).mul hSumLeHalf
  have hQLower : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y chartIndex4 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [hQDef, map_mul, aeval_X, hy, one_mul, hChartExt R y hy, hAevalLift]
  have hQNonneg : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y chartIndex4 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [hQDef, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y chartIndex4 ≠ 0 →
      aeval y Q = y chartIndex4 ^ (1 + qLift.totalDegree) * aeval ((y chartIndex4)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← hQLower _ (by simp [hy]), SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  obtain ⟨o, x, hxc, hXAtx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous Y
  obtain ⟨x₀, hContCirc, -, hxx₀⟩ := exists_rational_specialization S hxc 1 (by simp)
  obtain ⟨X₀, hXZero2⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hContCirc.2.2
    ⟨o, hContCirc.1, by rw [hContCirc.2.1]; exact one_ne_zero⟩
  set W : S.G.RationalPoint2 K₀ := S.const K₀ X₀ - Z with hW
  have hZW : Z.Specialises2 S.E W := specialises_of_full_locus S hloc W
  obtain ⟨b, v, hvc, hWProduct⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous W
  have hZetaBaseNeZero : ζ b ≠ 0 := hZW.ne_zero_of_ne_zero hProjAux2 hWProduct (by rw [hvc.2.1]; exact one_ne_zero)
  have hNormalized4 : Z.Has2 ((ζ b)⁻¹ • ζ) := hProjAux2.smul (inv_ne_zero hZetaBaseNeZero)
  have hNormOne4 : ((ζ b)⁻¹ • ζ) b = 1 := by simp [hZetaBaseNeZero]
  have hsub : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) X₀ - W).Has2 ((ζ b)⁻¹ • ζ) := by
    change (S.const K₀ X₀ - (S.const K₀ X₀ - Z)).Has2 _
    rw [sub_sub_cancel]
    exact hNormalized4
  have hIndepXZ : W.Specialises2 S.E Z := hZW.reverse_of_trdeg_le hNormalized4 hWProduct hNormOne4 hvc.2.1
    (GenericPointTranslateCover.trdeg_sub_le_of_normalized S.G S.homogeneous hWProduct X₀ hsub hNormOne4)
  have hQMem2 : aeval Z.1.rep Q ≠ 0 := GenericPointTranslateCover.homogeneous_ne_zero_of_same_point hProjAux2 (importedLogForms.RationalPoint2.has_rep Z) hQ
    (by rw [hQLower ζ hζ.2.1]; exact hSupport25)
  have hQW : aeval W.1.rep Q ≠ 0 := fun h0 => hQMem2 (hIndepXZ Q _ hQ h0)
  have hConstPoint : (S.const K₀ X₀).Has2 fun l => algebraMap S.E K₀ (x₀ l) :=
    S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) hXZero2
  obtain ⟨j, relativeMass, hjl⟩ := S.G.complete K₀ (S.const K₀ X₀) Z _ _ hConstPoint hProjAux2
  have hs2 := S.G.sound K₀ (S.const K₀ X₀) Z _ _ hConstPoint hProjAux2 j relativeMass hjl
  have hT : aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E K₀ (x₀ m)) ζ) (S.G.law j l)) Q ≠ 0 :=
    GenericPointTranslateCover.homogeneous_ne_zero_of_same_point (importedLogForms.RationalPoint2.has_rep W) hs2 hQ hQW
  let baseMultiplicity : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim (fun m => C (x₀ m)) X) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have hTLeSq : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t baseMultiplicity = aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E R (x₀ m)) t) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [baseMultiplicity, aeval_bind₁, GenericPointTranslateCover.aeval_partial_left_tower]
  obtain ⟨y₀, hMapCoeffY, hy0Mem, hSpecialize2⟩ := exists_rational_specialization S hζ baseMultiplicity (by rw [hTLeSq]; exact hT)
  rw [hTLeSq] at hy0Mem
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hy0Mem
  let degree2 : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim X fun m => C (y₀ m)) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have hRadius : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t degree2 = aeval (fun l => aeval (Sum.elim t fun m => algebraMap S.E R (y₀ m)) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [degree2, aeval_bind₁, aeval_aeval_specialize]
  have hRadiusNeZero : aeval x degree2 ≠ 0 := by
    intro h0
    have h1 := hxx₀ degree2 h0
    rw [hRadius] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact hy0Mem h1
  let f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) M := fun l =>
    aeval (Sum.elim (fun m => C (x m)) X) (S.G.law j l)
  let F : MvPolynomial (Fin (S.r + 1)) M := aeval f Q
  have hF : ∀ t : Fin (S.r + 1) → M, aeval t F = aeval (fun l => aeval (Sum.elim x t) (S.G.law j l)) Q := by
    intro t
    have h1 := congrArg (fun φ => φ Q) (comp_aeval (R := S.E) (f := f)
      ((aeval t : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1
    rw [h1]
    congr 2
    funext l
    simp only [f, GenericPointTranslateCover.aeval_partial_left_tower, Algebra.algebraMap_self, RingHom.id_apply]
  have hEvalNeZero20 : aeval (fun l => algebraMap S.E M (y₀ l)) F ≠ 0 := by
    rw [hF]; rw [hRadius] at hRadiusNeZero; exact hRadiusNeZero
  obtain ⟨lam, hLamBound⟩ : ∃ lam : Module.Dual S.E M, lam (aeval (fun l => algebraMap S.E M (y₀ l)) F) ≠ 0 := by
    by_contra! h
    exact hEvalNeZero20 ((Module.forall_dual_apply_eq_zero_iff S.E _).1 h)
  let P : MvPolynomial (Fin (S.r + 1)) S.E := ∑ d ∈ F.support, monomial d (lam (F.coeff d))
  have hP : ∀ y : Fin (S.r + 1) → S.E, aeval y P = lam (aeval (fun l => algebraMap S.E M (y l)) F) := by
    intro y
    conv_rhs => rw [F.as_sum]
    simp only [P, map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hProdBound : (d.prod fun i k => algebraMap S.E M (y i) ^ k) = algebraMap S.E M (d.prod fun i k => y i ^ k) := by
      simp only [Finsupp.prod, map_prod, map_pow]
    rw [hProdBound, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hPdeg : P.totalDegree ≤ F.totalDegree := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
  have hLawDeg : ∀ l, (S.G.law j l).totalDegree ≤ g := by
    intro l
    obtain ⟨ql, hQ4, hqlEq⟩ := hGrowthAux3 j l
    rw [← hqlEq]
    refine (total_degree_aeval_le_mul2 (D := 1) _ (fun o => ?_) ql).trans (by simpa using hQ4.1)
    rcases o with _ | i
    · simp
    · simp [totalDegree_X]
  have hfDegree : ∀ l, (f l).totalDegree ≤ g := by
    intro l
    refine (total_degree_aeval_le_mul2 (D := 1) _ (fun i => ?_) _).trans (by simpa using hLawDeg l)
    rcases i with i | i
    · simp
    · simp [totalDegree_X]
  have hDegLt : F.totalDegree ≤ (g + 1) * (g + 1) := by
    refine (total_degree_aeval_le_mul2 f hfDegree Q).trans ?_
    have hQAux := hQ.totalDegree_le
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨P, hPdeg.trans hDegLt, fun h0 => hLamBound (by rw [← hP]; exact hSpecialize2 P h0), ?_⟩
  intro s y hs hy1 hPy
  rw [hP, hF] at hPy
  set lowerUnit : Fin (S.r + 1) → M := fun l => aeval (Sum.elim x fun m => algebraMap S.E M (y m)) (S.G.law j l) with hVEq
  have hQAux2 : aeval lowerUnit Q ≠ 0 := fun h0 => hPy (by rw [h0, map_zero])
  have hNz2 : lowerUnit chartIndex4 ≠ 0 := fun h0 => hQAux2 (hQNonneg lowerUnit h0)
  have hSqrtM : (S.const M s).Has2 fun l => algebraMap S.E M (y l) :=
    S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E M) hs
  have hXs : (Y - S.const M s).Has2 lowerUnit := S.G.sound M Y (S.const M s) _ _ hXAtx hSqrtM j chartIndex4 hNz2
  refine ⟨(lowerUnit chartIndex4)⁻¹ • lowerUnit, hXs.smul (inv_ne_zero hNz2), by simp [hNz2], ?_⟩
  rw [hQs lowerUnit hNz2] at hQAux2
  exact right_ne_zero_of_mul hQAux2

end ArithmeticResults.LogCotangent2.BoundedTranslatesFromSpecialisation
